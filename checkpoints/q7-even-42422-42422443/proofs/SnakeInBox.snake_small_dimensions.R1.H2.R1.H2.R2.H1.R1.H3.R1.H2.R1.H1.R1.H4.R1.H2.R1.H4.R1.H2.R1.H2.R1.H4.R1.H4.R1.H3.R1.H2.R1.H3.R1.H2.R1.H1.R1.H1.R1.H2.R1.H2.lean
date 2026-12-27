import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s22682 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 6715425576528734748700) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173319) (lf 138546787287116) (lf 127007486173319) (lf 127007486173319)) (node (lf 7718199347) (lf 666609714691473420) (lf 7718199347) (lf 7718199347))) (node (node (lf 900799099506311300) (lf 13087801408) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234469) (lf 117659824472116) (lf 11611234469) (lf 11611234469)) (node (lf 13893181585) (lf 105012756185100) (lf 13893181585) (lf 13893181585)) (node (lf 16846250203) (lf 8117333094534983532580) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224996691971784716) (lf 13087014988) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12416622741) (lf 14630649946) (lf 12416622741) (lf 12416622741)) (node (lf 8191345281055680184474) (lf 891817740720455718) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178761) (lf 118760409694268) (lf 3178761) (lf 3178761))) (node (node (lf 6107144219) (lf 810742494416699416) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977645) (lf 837769592691966006) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047274535) (lf 1004423676336767044) (lf 7047274535) (lf 7047274535)) (lf 3178821))) (node (node (node (lf 1597579) (lf 878301992559493136) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 900805693824106524) (lf 1368227) (lf 1368227)) (node (lf 128107668906183) (lf 1135043453861691476) (lf 128107668906183) (lf 128107668906183)) (node (lf 16913465524) (lf 972878683977482252) (lf 16913465524) (lf 16913465524))) (node (node (lf 13624369291) (lf 917571) (lf 13624369291) (lf 13624369291)) (node (lf 16040452263) (lf 109963645616186) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113218) (lf 990896930777956364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2072797) (lf 765703200144965670) (lf 2072797) (lf 2072797))) (node (node (lf 5570207763) (lf 119859854442586) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 7084387488397454164012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 1044957720505810986) (lf 53332555767837) (lf 53332555767837)) (node (lf 3277077) (lf 990910678431400004) (lf 3277077) (lf 3277077))) (node (node (lf 51129237020685) (lf 1116991671687872536) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 1116992771199991862) (lf 516143) (lf 516143)) (node (lf 13282160193960349040712) (lf 990902975072010314) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408207))) (node (node (node (lf 13221568645) (lf 13086851096) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199943) (lf 9298275991627431346204) (lf 30239724199943) (lf 30239724199943)) (node (lf 50032947060747) (lf 860285394489851912) (lf 50032947060747) (lf 50032947060747)) (node (lf 1693423836756623464) (lf 990910674673303564) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 86321394720907) (lf 98966986162228) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225878470707) (lf 136352327729216) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748119) (lf 891817739512496148) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056431) (lf 990910676686569514) (lf 2056431) (lf 2056431))) (node (node (lf 46732801187861) (lf 105562780467216) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184567) (lf 981879282807177260) (lf 136902151184567) (lf 136902151184567)) (node (lf 794719) (lf 891817741928415288) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 990879889489084556) (lf 138546787221528) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 680003) (lf 981890277923455040) (lf 680003) (lf 680003)) (node (lf 1925323) (lf 1044957723861254236) (lf 1925323) (lf 1925323)) (lf 3277149))) (node (node (node (lf 11208302727) (lf 89620667432988) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 100067235512366) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458688581) (lf 1044957718224109576) (lf 51132458688581) (lf 51132458688581)) (node (lf 141303956185305) (lf 909808493555843092) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3154239495) (lf 981891933633462330) (lf 3154239495) (lf 3154239495)) (node (lf 31339638579221) (lf 13825114190) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354006221000) (lf 882795693293994020) (lf 136354006221000) (lf 136354006221000)) (node (lf 8657969249) (lf 7453367412465659838520) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838921751) (lf 11543085080) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 7084369478396991160372) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 120959097602108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309875)) (node (node (lf 1319055) (lf 105563585773596) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 9298276011418640646208) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 7231952413996934955016) (lf 7584210991) (lf 7584210991)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 810733701276532764) (lf 4362346513) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 119854284357708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990835) (lf 7453223273088327909388) (lf 1990835) (lf 1990835))) (node (node (lf 1138699) (lf 1597516) (lf 1138699) (lf 1138699)) (node (lf 11611234445) (lf 138550545711156) (lf 11611234445) (lf 11611234445)) (node (lf 1687696) (lf 1004410478438940684) (lf 1687696) (lf 1687696)) (node (lf 2072701) (lf 8117396144929766834212) (lf 2072701) (lf 2072701))) (node (node (lf 9731956873) (lf 963883583041880142) (lf 9731956873) (lf 9731956873)) (node (lf 30239992635415) (lf 16912449632) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 990896932522786854) (lf 1810525) (lf 1810525)) (node (lf 3522827) (lf 118760812396604) (lf 3522827) (lf 3522827))) (node (node (lf 12550643867) (lf 94563100622872) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311917) (lf 7600923349557583544374) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257863) (lf 909835989198389318) (lf 15638257863) (lf 15638257863)) (lf 3162439))) (node (node (node (lf 1089541) (lf 107212048007184) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 85768350040092) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495625) (lf 105014367084580) (lf 13490495625) (lf 13490495625)) (node (lf 7986667575) (lf 909804095509331980) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559947) (lf 16644595832) (lf 15944059559947) (lf 15944059559947)) (node (lf 12953444497) (lf 12483035194) (lf 12953444497) (lf 12953444497)) (node (lf 8929206034056095482002) (lf 1044912086343999500) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1007735) (lf 972885282792177702) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 136352529055840) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 837764095133827116) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718556749) (lf 882803389875388466) (lf 68725718556749) (lf 68725718556749)) (node (lf 3490073) (lf 990910678565617734) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 963870381587218456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 864793390553235514) (lf 1564847) (lf 1564847)) (node (lf 16644907238) (lf 118761350226002) (lf 16644907238) (lf 16644907238)) (lf 3162451))) (node (node (node (lf 11074183301) (lf 10940022812) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 102266124582956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918146) (lf 882810539452432392) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712130793) (lf 972867689397911572) (lf 16712130793) (lf 16712130793))) (node (node (lf 702640716170477700) (lf 100066497495094) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 117661166649416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211661586583) (lf 118757188689940) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023647) (lf 118759201669170) (lf 2023647) (lf 2023647))) (node (node (lf 99516339626131) (lf 9664593936) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120780468) (lf 1135001672419639340) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827035) (lf 122610043519032) (lf 1827035) (lf 1827035)) (lf 3309863)) (node (node (lf 270359) (lf 6443139096) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 9298086860234290741312) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 8559919828922833928200) (lf 16846250155) (lf 16846250155)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 11208417415) (lf 11208417415)) (node (lf 129205167055019) (lf 113261375242286) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495245658989871116) (lf 860277698176778252) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 9445854497302006923448) (lf 972885281584218132) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 9731956871) (lf 107214866874426) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286629) (lf 138552290541646) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398212635) (lf 1004418176631062564) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050817) (lf 972886383511781432) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642887) (lf 12482723864) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078634) (lf 7379535397975390371892) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892515) (lf 127558314950716) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 1269903) (lf 117658213859356) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 927851480844189768) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943791) (lf 8560117987306438590472) (lf 16040943791) (lf 16040943791)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 10939367491) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 7084387479601361141788) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 981897974907617358) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980582643) (lf 747674507984289804) (lf 16980582643) (lf 16980582643))) (node (node (lf 2885902347) (lf 14362632278) (lf 2885902347) (lf 2885902347)) (node (lf 11611185293) (lf 12214435894) (lf 11611185293) (lf 11611185293)) (node (lf 50033618231379) (lf 909804096918732812) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020102025499227422780) (lf 1044925280483246116) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10805715085) (lf 117660831105108) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 7379481350381815316524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 105014769451050) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326221) (lf 120960775323708) (lf 3326221) (lf 3326221))) (node (node (lf 14698373275) (lf 864786790262095896) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 9150449851752004452406) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781959) (lf 1004423676470984774) (lf 16577781959) (lf 16577781959)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 107212048171024) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 981870486714220572) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564270217) (lf 860264503768612872) (lf 14564270217) (lf 14564270217)) (node (lf 16712130743) (lf 7305793435686459179020) (lf 16712130743) (lf 16712130743))) (node (node (lf 42333143965709) (lf 107214061273134) (lf 42333143965709) (lf 42333143965709)) (node (lf 11678351504) (lf 109964048269376) (lf 11678351504) (lf 11678351504)) (node (lf 51132995510293) (lf 860288693830090772) (lf 51132995510293) (lf 51132995510293)) (node (lf 909407) (lf 118758664798250) (lf 909407) (lf 909407))) (node (node (lf 14161207443) (lf 702640708586242064) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 864785692092792876) (lf 66524816023607) (lf 66524816023607)) (node (lf 105181121531399715726917660) (lf 118760075051058) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3359007) (lf 990910679370924114) (lf 3359007) (lf 3359007))) (node (node (lf 86322065875085) (lf 102261024309272) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601568) (lf 927843785336537146) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 1044950575089516626) (lf 1925227) (lf 1925227)) (lf 3359063))) (node (node (node (lf 1105927) (lf 878301993364799516) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 113261241024556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 909832137216704520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905775456441) (lf 765693304540315668) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 774704907479523460) (lf 981891933365026870) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 6863008549520194945170) (lf 138551887888456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 1044940126843371540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445859000902036996286) (lf 990910677223440434) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 98966516703378) (lf 981863890047156240) (lf 98966516703378) (lf 98966516703378)) (node (lf 1531963) (lf 7084387489496965791790) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348640) (lf 107764957872188) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3309867)) (node (node (lf 221199) (lf 136347495694360) (lf 221199) (lf 221199)) (node (lf 97926681079912863791333380) (lf 1135012667535818816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16913350828) (lf 8117233999950018412552) (lf 16913350828) (lf 16913350828)) (lf 3539297))) (node (node (node (lf 1122313) (lf 13087653934) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 136351119769646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920488879339945998) (lf 747674510333100044) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255266875) (lf 972892978165727252) (lf 8255266875) (lf 8255266875))) (node (node (lf 13892706443) (lf 105564055928896) (lf 13892706443) (lf 13892706443)) (node (lf 11363464596172608782356) (lf 917588) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 104576584825608357357895706) (lf 1044940127917113380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 8117477220718175928376) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 13825064984) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026797) (lf 98961684267060) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990851) (lf 909834883244310596) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 1564823) (lf 138548935098396) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 113255335444556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1076488969238724782) (lf 1044909887320457224) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 864776895999770652) (lf 319523) (lf 319523)) (node (lf 119310502125765) (lf 1135024762163740756) (lf 119310502125765) (lf 119310502125765)) (node (lf 16913465586) (lf 972870987395973132) (lf 16913465586) (lf 16913465586))) (node (node (lf 9597722763) (lf 1335392) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 12214730806) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 1004418175020449804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599005) (lf 972888581192892452) (lf 16980599005) (lf 16980599005))) (node (node (lf 1187977) (lf 13087146068) (lf 1187977) (lf 1187977)) (node (lf 135802102669479) (lf 810742498443296812) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 909820589593149482) (lf 68725718605901) (lf 68725718605901)) (node (lf 3490065) (lf 972888583340376132) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025421) (lf 98961147199512) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564735) (lf 9150485880549023481910) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 118760813355082) (lf 1908841) (lf 1908841)) (lf 3260747))) (node (node (node (lf 4630683653) (lf 1335320) (lf 4630683653) (lf 4630683653)) (node (lf 94569074278532) (lf 1134992876326518812) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 860277697908342792) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 8560172032700990390284) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000833945388945089052676) (lf 981891932828155950) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 122605479100436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105583) (lf 972885283060613162) (lf 2105583) (lf 2105583))) (node (node (lf 1220629) (lf 702640713149677584) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 900814489917128748) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832844956) (lf 1044957721042681906) (lf 14832844956) (lf 14832844956)) (lf 3522847)) (node (node (lf 121506572181645) (lf 105560632983576) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231119008) (lf 9298276008120105762874) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 127557845901416) (lf 7181262891) (lf 7181262891)) (lf 3359067))) (node (node (node (lf 4764917767) (lf 927848736091652124) (lf 4764917767) (lf 4764917767)) (node (lf 58827831894059) (lf 11543642156) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982089117834) (lf 990896930509520904) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17249018041) (lf 828743699323617300) (lf 17249018041) (lf 17249018041))) (node (node (lf 3154255887) (lf 107214598438966) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 786508) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354006221000) (lf 860285396368900132) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658067521) (lf 118759604322360) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237015) (lf 864776894657298456) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 9298023799943902789678) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 115461539381308) (lf 876645) (lf 876645)) (lf 3506479)) (node (node (lf 778255) (lf 95667980976156) (lf 778255) (lf 778255)) (node (lf 109964384813188) (lf 1116998268757999680) (lf 109964384813188) (lf 109964384813188)) (node (lf 1957999) (lf 7305676339897124077576) (lf 1957999) (lf 1957999)) (lf 3211625))) (node (node (node (lf 9740205138888510980100) (lf 13087719478) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 105565196386356) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 801717705861644300) (lf 16040714439) (lf 16040714439)) (node (lf 16980599003) (lf 747687702123823140) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187857) (lf 13086916684) (lf 1187857) (lf 1187857)) (node (lf 12148170917) (lf 14362083414) (lf 12148170917) (lf 12148170917)) (node (lf 121510733373595) (lf 860288695038050342) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 1044953873154637880) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 786456) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 98962489638964) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258149) (lf 118760410701892) (lf 7047258149) (lf 7047258149)) (lf 3473729)) (node (node (lf 1318945) (lf 774704904257503260) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 113257214492748) (lf 127008023060679) (lf 127008023060679)) (node (lf 1657395039200723048) (lf 972886380290555912) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 7084360458003596869660) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489772093634) (lf 117654187327564) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2023667) (lf 7231790286609372577804) (lf 2023667) (lf 2023667))) (node (node (lf 109960357789828) (lf 13422362691) (lf 109960357789828) (lf 109960357789828)) (node (lf 11611234445) (lf 12080382004) (lf 11611234445) (lf 11611234445)) (node (lf 1687752) (lf 122604942229516) (lf 1687752) (lf 1687752)) (node (lf 16846250171) (lf 972875387053162532) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784712) (lf 13087146060) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12148056213) (lf 136354072559706) (lf 12148056213) (lf 12148056213)) (node (lf 9224371956933029675162) (lf 909832139229970470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 990899676335603772) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 819749693805658136) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 9150422830154240180278) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 1044942878508122180) (lf 6912794663) (lf 6912794663)) (lf 3195205))) (node (node (node (lf 1335443) (lf 837759150552727568) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 85767544733724) (lf 1400995) (lf 1400995)) (node (lf 119310502125705) (lf 119854284406874) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023543) (lf 8117396131735627300876) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 1597552) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 12482871354) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 990868890211549196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056891) (lf 801731997163995174) (lf 1056891) (lf 1056891))) (node (node (lf 5570256915) (lf 119859854573658) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651826838) (lf 837764093791649836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057741) (lf 860288695843356722) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293461) (lf 1044953873959944260) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569877) (lf 837769590141796376) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 864793388674187322) (lf 1581247) (lf 1581247)) (node (lf 13282196222757368004680) (lf 1004423676739420234) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 13087014936) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 95669054717996) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 860288693024784392) (lf 58829979639883) (lf 58829979639883)) (node (lf 1693423836756623416) (lf 1044953870201847820) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 95118293049483) (lf 837769597188259894) (lf 95118293049483) (lf 95118293049483)) (node (lf 92484965266054652776169490) (lf 138551351017536) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804250415303) (lf 1004413777510744084) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056415) (lf 1044953872215113770) (lf 2056415) (lf 2056415))) (node (node (lf 83417800140907063963435012) (lf 9664299024) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136902151184565) (lf 94564443062316) (lf 136902151184565) (lf 136902151184565)) (node (lf 778331) (lf 945860937456959544) (lf 778331) (lf 778331)) (lf 3309861)) (node (node (lf 990878240020267148) (lf 113256140750872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 105559559340096) (lf 1614019) (lf 1614019)) (node (lf 1925291) (lf 7231754255613330292744) (lf 1925291) (lf 1925291)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 107212853477404) (lf 13355786375) (lf 13355786375)) (node (lf 102816082665643) (lf 105564793733166) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 860268902083624972) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303956185273) (lf 118757188403220) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5301723143) (lf 102265520914490) (lf 5301723143) (lf 5301723143)) (node (lf 33538661834789) (lf 117661569302606) (lf 33538661834789) (lf 33538661834789)) (node (lf 16644776136) (lf 1004410480049553444) (lf 16644776136) (lf 16644776136)) (node (lf 8657969217) (lf 972885284000137272) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159251) (lf 11677319192) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 819754093865517108) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 120952655151164) (lf 1925351) (lf 1925351)) (lf 3326259)) (node (node (lf 1564833) (lf 109961632350236) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 109956800544840) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960527) (lf 7305739390291907379208) (lf 7449960527) (lf 7449960527)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 810733702350274588) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 138546787385420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880243) (lf 972867688861040652) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812045835) (lf 13826023502) (lf 1812045835) (lf 1812045835)) (node (lf 11611185293) (lf 102266795671606) (lf 11611185293) (lf 11611185293)) (node (lf 13826064528) (lf 891817738975625228) (lf 13826064528) (lf 13826064528)) (node (lf 1711438235534573660) (lf 882795691481989156) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1187983) (lf 981897981551394894) (lf 1187983) (lf 1187983)) (node (lf 65424633258023) (lf 16643981424) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 1004423674323501094) (lf 53332555817045) (lf 53332555817045)) (node (lf 3178765) (lf 990902974870536252) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 94565516541976) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 864791189650931766) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 945864786217418822) (lf 15638257831) (lf 15638257831)) (lf 3211591))) (node (node (node (lf 872488965) (lf 107212048072720) (lf 872488965) (lf 872488965)) (node (lf 10773132750418740527108) (lf 1134992876326453276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107668906181) (lf 105014501302310) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712130803) (lf 945832893065166860) (lf 16712130803) (lf 16712130803))) (node (node (lf 42332338626571) (lf 16913031292) (lf 42332338626571) (lf 42332338626571)) (node (lf 12953428113) (lf 12483166266) (lf 12953428113) (lf 12953428113)) (node (lf 51132995625029) (lf 1044957718492545036) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007727) (lf 801734196187250730) (lf 1007727) (lf 1007727))) (node (node (lf 12013707411) (lf 138551552344160) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 837764096207568940) (lf 31339772813337) (lf 31339772813337)) (node (lf 51132995575837) (lf 891817741525762098) (lf 51132995575837) (lf 51132995575837)) (node (lf 3391773) (lf 1044953874094161990) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280076) (lf 100062001020952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 9150449853951027707962) (lf 1581121) (lf 1581121)) (node (lf 15638249672) (lf 122610043732050) (lf 15638249672) (lf 15638249672)) (lf 3227987))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652258) (lf 105564659515436) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 882780300131205128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130777) (lf 8117306064141126238228) (lf 16712130777) (lf 16712130777))) (node (node (lf 774698310208405636) (lf 107214598144054) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619602099) (lf 13422559304) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116066455) (lf 122610043224084) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023615) (lf 972885283597484082) (lf 2023615) (lf 2023615))) (node (node (lf 99516339626117) (lf 136349106503696) (lf 99516339626117) (lf 99516339626117)) (node (lf 136351858475188) (lf 810743596075876398) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827031) (lf 990896933730746424) (lf 1827031) (lf 1827031)) (lf 3162411)) (node (node (lf 270351) (lf 138546787287064) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 981890277923520576) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 666607515668217864) (lf 15772246187) (lf 15772246187)) (lf 3473761))) (node (node (node (lf 13355901063) (lf 11543273516) (lf 13355901063) (lf 13355901063)) (node (lf 6862972516324592599178) (lf 117659421818926) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495245658989821964) (lf 738667311078342668) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 2056315) (lf 8117450179329202356244) (lf 2056315) (lf 2056315))) (node (node (lf 11745239183) (lf 105564055633984) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286613) (lf 14362001492) (lf 33538930286613) (lf 33538930286613)) (node (lf 67626072694859) (lf 118760074936356) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018049) (lf 8117459206319666413624) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429905047) (lf 12885426200) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078618) (lf 837768492375031860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990891) (lf 891820491177246788) (lf 1990891) (lf 1990891)) (lf 3506487)) (node (node (lf 1564827) (lf 10469769244) (lf 1564827) (lf 1564827)) (node (lf 98530627489893313900199942) (lf 109957605916744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911055) (lf 882780298319200264) (lf 16040911055) (lf 16040911055)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 107212047581200) (lf 1335429) (lf 1335429)) (node (lf 12953329809) (lf 837755298235498524) (lf 12953329809) (lf 12953329809)) (node (lf 57729259986953) (lf 1135020364117442638) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712097973) (lf 765688906493804556) (lf 16712097973) (lf 16712097973))) (node (node (lf 5033385995) (lf 14362894422) (lf 5033385995) (lf 5033385995)) (node (lf 1433647) (lf 12214501430) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 1004413776973873164) (lf 63228026216531) (lf 63228026216531)) (node (lf 1711438235534327868) (lf 7453367401470543560740) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 10805715085) (lf 119852807913507) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 7600842279266732589100) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294605) (lf 882810541734133802) (lf 51133398294605) (lf 51133398294605)) (node (lf 3375377) (lf 127557845188668) (lf 3375377) (lf 3375377))) (node (node (lf 8043618171440365453450) (lf 819754091852234776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 9298023804341949300790) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781927) (lf 1044943978019749958) (lf 16577781927) (lf 16577781927)) (lf 3162443))) (node (node (node (lf 2483134469) (lf 89619862257680) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 85768350105628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638012041) (lf 630578720997998600) (lf 15638012041) (lf 15638012041)) (node (lf 16577880279) (lf 7453367388276404027404) (lf 16577880279) (lf 16577880279))) (node (node (lf 42334217707533) (lf 927848737299611694) (lf 42334217707533) (lf 42334217707533)) (node (lf 105564794618000) (lf 12885524544) (lf 105564794618000) (lf 105564794618000)) (node (lf 1531274456545771540) (lf 81368088805396) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 115457138689183988937637950) (lf 990885382684377130) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013756563) (lf 9663873040) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 8043645201829859950636) (lf 66524279136281) (lf 66524279136281)) (node (lf 105181121517887267174711324) (lf 990896933328093234) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3408159) (lf 8560280157574954451026) (lf 3408159) (lf 3408159))) (node (node (lf 121506572230805) (lf 105558217064472) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 1135009369000935482) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960491) (lf 1044957723190165586) (lf 7449960491) (lf 7449960491)) (lf 3408215))) (node (node (node (lf 1006706695) (lf 864780749122306076) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 11543412780) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 945860934235734024) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905775325369) (lf 972870987932844052) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1171471) (lf 100066497658934) (lf 1171471) (lf 1171471)) (node (lf 8929061901273753084066) (lf 688204) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061472918) (lf 1044957719029415956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658067577) (lf 882806686598266936) (lf 8658067577) (lf 8658067577))) (node (node (lf 98966046916740) (lf 10469212184) (lf 98966046916740) (lf 98966046916740)) (node (lf 33539064487979) (lf 837765195719196718) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 107758515421244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391789)) (node (node (lf 778267) (lf 138546787385368) (lf 778267) (lf 778267)) (node (lf 97926681115941660810297348) (lf 981890278326222912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1917100) (lf 972867688592605192) (lf 1917100) (lf 1917100)) (lf 3162467))) (node (node (node (lf 13745036271623) (lf 12080930868) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 138550143057966) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339913230) (lf 1004393985764278284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255135803) (lf 990910675210174484) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 109962102308936) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740181) (lf 16643981396) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439179) (lf 1044957720103157796) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 8560199078488010473528) (lf 3219847) (lf 3219847))) (node (node (lf 10330320810210796666888) (lf 688152) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026781) (lf 981883680853688372) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 1004413780731969604) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 1826967) (lf 6715389547731715719196) (lf 1826967) (lf 1826967)) (node (lf 118211393167559) (lf 963883575726948428) (lf 118211393167559) (lf 118211393167559)) (node (lf 1657395039200723048) (lf 7748515291257270468616) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 864776896805077020) (lf 352291) (lf 352291)) (node (lf 14564270279) (lf 119853210615892) (lf 14564270279) (lf 14564270279)) (node (lf 138555110080692) (lf 8117333081340843999244) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 10403029131) (lf 1597536) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 136351656640566) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 118760074739724) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105597) (lf 8117477209723059650596) (lf 2105597) (lf 2105597))) (node (node (lf 1319057) (lf 138551552344148) (lf 1319057) (lf 1319057)) (node (lf 135801968320663) (lf 6863008545114027376684) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398229021) (lf 118760074985514) (lf 51133398229021) (lf 51133398229021)) (node (lf 3522833) (lf 8117477227315245695044) (lf 3522833) (lf 3522833))) (node (node (lf 33537319477269) (lf 98961684070424) (lf 33537319477269) (lf 33537319477269)) (node (lf 532543) (lf 9150512902146787754038) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 118760812568650) (lf 66528037642343) (lf 66528037642343)) (lf 3342667))) (node (node (node (lf 4630814725) (lf 1597464) (lf 4630814725) (lf 4630814725)) (node (lf 98967120789636) (lf 1116978477548699676) (lf 98967120789636) (lf 98967120789636)) (node (lf 50033081294923) (lf 738665112055087112) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577650871) (lf 8560181039900245147660) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000834017446539126980612) (lf 107214061436974) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284441139) (lf 119859653066816) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248573974) (lf 882810540257738772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105567) (lf 8117450191423830261802) (lf 2105567) (lf 2105567))) (node (node (lf 29139004497941) (lf 94567664025616) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023577) (lf 900814490990870572) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944732) (lf 105015708975160) (lf 138553297944732) (lf 138553297944732)) (lf 3178789)) (node (node (lf 720662262378037388) (lf 1116998268757737496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 565315) (lf 900825485033406528) (lf 565315) (lf 565315)) (node (lf 13355992209000575352874) (lf 127557845188703) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 107212853379100) (lf 4765048839) (lf 4765048839)) (node (lf 58827831861259) (lf 136350985551916) (lf 58827831861259) (lf 58827831861259)) (node (lf 1053955576127045770) (lf 1004423672310235144) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712016089) (lf 972878684514353172) (lf 16712016089) (lf 16712016089))) (node (node (lf 5301739535) (lf 107214866579514) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 917580) (lf 1482805) (lf 1482805)) (node (lf 14564376776) (lf 860288694903832612) (lf 14564376776) (lf 14564376776)) (node (lf 8658034801) (lf 990893079265771576) (lf 8658034801) (lf 8658034801))) (node (node (lf 3691192343) (lf 85767007469592) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 95665028431918) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 122609640030268) (lf 942181) (lf 942181)) (lf 3162419)) (node (node (lf 86441664369572614215221262) (lf 98966515908636) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 109964384813188) (lf 1135012667535917120) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584211051) (lf 972870987127537672) (lf 7584211051) (lf 7584211051)) (lf 3309929))) (node (node (node (lf 9740205143286557491204) (lf 12483584058) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538124898317) (lf 109963242962996) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893165199) (lf 1004400582834143244) (lf 13893165199) (lf 13893165199)) (node (lf 16980598971) (lf 765702100633337892) (lf 16980598971) (lf 16980598971))) (node (node (lf 9346855575561) (lf 117660831105100) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170901) (lf 14362214486) (lf 12148170901) (lf 12148170901)) (node (lf 138003407855819) (lf 105014501015590) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 8560280143281303289912) (lf 3318163) (lf 3318163))) (node (node (lf 1946378259) (lf 917528) (lf 1946378259) (lf 1946378259)) (node (lf 33539064438813) (lf 98963563380788) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 118760409915460) (lf 6778560549) (lf 6778560549)) (lf 3506497)) (node (node (lf 2214830105) (lf 9150359765465805717532) (lf 2214830105) (lf 2214830105)) (node (lf 118210990497927) (lf 117653516222540) (lf 118210990497927) (lf 118210990497927)) (node (lf 202318730371176) (lf 8117513223126915891208) (lf 202318730371176) (lf 202318730371176)) (lf 3539321))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 4362346521) (lf 810733699934355484) (lf 4362346521) (lf 4362346521)) (node (lf 7896134315035445444742) (lf 117655261069388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056435) (lf 972858892767887372) (lf 2056435) (lf 2056435))) (node (node (lf 109960827576454) (lf 13423370312) (lf 109960827576454) (lf 109960827576454)) (node (lf 1417387) (lf 12080513076) (lf 1417387) (lf 1417387)) (node (lf 13826064528) (lf 882810539720867852) (lf 13826064528) (lf 13826064528)) (node (lf 16846119099) (lf 828752495416639524) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971768328) (lf 138551552344140) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 828761849185206420) (lf 917600) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029609626) (lf 945860936248999974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 1044942872669356092) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 864785690750451736) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311925) (lf 9297996782744185028662) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040927463) (lf 1044942872669577284) (lf 16040927463) (lf 16040927463)) (lf 3293509))) (node (node (node (lf 1597587) (lf 864780748316999696) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 963856087936237596) (lf 1466531) (lf 1466531)) (node (lf 14564270277) (lf 136347495825504) (lf 14564270277) (lf 14564270277)) (node (lf 8121147479) (lf 8560117989505461846028) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 16643981347) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953444525) (lf 12482936890) (lf 12953444525) (lf 12953444525)) (node (lf 1089988771729391762) (lf 1004423672578670604) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1056879) (lf 972878685722312742) (lf 1056879) (lf 1056879))) (node (node (lf 5570453523) (lf 10939662432) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 837764094328520748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555702301) (lf 105015306321970) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326229) (lf 8560280149878373056580) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569869) (lf 864791188308672536) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 8043645209526441345082) (lf 1564859) (lf 1564859)) (node (lf 136904835915977) (lf 1044946177043005514) (lf 136904835915977) (lf 136904835915977)) (lf 3490127))) (node (node (node (lf 11074117765) (lf 10939662360) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 98967589650476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081278475) (lf 105012487749640) (lf 50033081278475) (lf 50033081278475)) (node (lf 13872528070710259417144) (lf 738671706776043540) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86321394720901) (lf 878304194132918326) (lf 86321394720901) (lf 86321394720901)) (node (lf 92487031319406406334308386) (lf 13422395464) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 119311441649815) (lf 1004418175557320724) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056383) (lf 828760191998033970) (lf 2056383) (lf 2056383))) (node (node (lf 83418980840614172431630340) (lf 117657408552976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532897460) (lf 94565516804140) (lf 105565532897460) (lf 105565532897460)) (node (lf 778327) (lf 118759604346936) (lf 778327) (lf 778327)) (lf 3326245)) (node (node (lf 990879889489035404) (lf 1117005965339246616) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630403) (lf 105560633081920) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 7305541231908302716936) (lf 16040943819) (lf 16040943819)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 89620667564060) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 109962840309806) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132458688525) (lf 666609717040283660) (lf 51132458688525) (lf 51132458688525)) (node (lf 141303956054201) (lf 990873288056471572) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5301985295) (lf 107214866743354) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834773) (lf 13825212494) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 891817740586237988) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657838145) (lf 8117450199120411656248) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429642899) (lf 12080021528) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 9150404814656219037748) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 122610311200828) (lf 1990887) (lf 1990887)) (lf 3424565)) (node (node (lf 1826977) (lf 10469605404) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 109957605851208) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 972878683709046792) (lf 7449731119) (lf 7449731119)) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 6510092321) (lf 7084369465202851627036) (lf 6510092321) (lf 6510092321)) (node (lf 1646665) (lf 981897974504915022) (lf 1646665) (lf 1646665)) (node (lf 16846315699) (lf 8117306059743079727116) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 1597524) (lf 2885787659) (lf 2885787659)) (node (lf 1417381) (lf 105565330604086) (lf 1417381) (lf 1417381)) (node (lf 1638544) (lf 891789698409218060) (lf 1638544) (lf 1638544)) (node (lf 1711438235534573628) (lf 118758262145060) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 9731940489) (lf 113262784675918) (lf 9731940489) (lf 9731940489)) (node (lf 65424633258007) (lf 16912449648) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555817037) (lf 1044940128051331110) (lf 53332555817037) (lf 53332555817037)) (node (lf 3244301) (lf 118761349333052) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 1116987273641295896) (lf 14698111123) (lf 14698111123)) (node (lf 33538661785629) (lf 864791190456238134) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911047) (lf 118760544133190) (lf 16040911047) (lf 16040911047)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 963877532305375248) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370608674) (lf 927827291588378652) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 119310502109321) (lf 107764958093380) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712130791) (lf 118756651532300) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559941) (lf 878301994572759086) (lf 15944059559941) (lf 15944059559941)) (node (lf 105564794618000) (lf 136351925076026) (lf 105564794618000) (lf 105564794618000)) (node (lf 51132995624981) (lf 860277698713649172) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007711) (lf 972878685990748202) (lf 1007711) (lf 1007711))) (node (node (lf 14161191059) (lf 136350381572208) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 9150422824656682041388) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 909824987639660594) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490077) (lf 8117513259410799607882) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663780156267462668) (lf 100063074762776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601592) (lf 102261024456762) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136355080093896) (lf 990907379560972370) (lf 136355080093896) (lf 136355080093896)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 878297595318222876) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 109962706092076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 891817738707189768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130745) (lf 747678906030800916) (lf 16712130745) (lf 16712130745))) (node (node (lf 774704907479523466) (lf 927848737836482614) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 100617462112403) (lf 13422690376) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571270) (lf 990873288258060308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1958111) (lf 8117450195821876772914) (lf 1958111) (lf 1958111))) (node (node (lf 810733704834072708) (lf 774698307187736592) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136352328261814) (lf 6863008546213539004462) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827023) (lf 1044940129259290680) (lf 1827023) (lf 1827023)) (lf 3244331)) (node (node (lf 778273) (lf 119853210615832) (lf 778273) (lf 778273)) (node (lf 46734412161093) (lf 105559559405632) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980467885) (lf 7231790284410349322248) (lf 16980467885) (lf 16980467885)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 13087637548) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 11677728814) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1695823) (lf 1004392886252634124) (lf 1695823) (lf 1695823)) (node (lf 8389615707) (lf 8117459186528457113620) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892722831) (lf 105558753960000) (lf 13892722831) (lf 13892722831)) (node (lf 31339638464533) (lf 14630469716) (lf 31339638464533) (lf 31339638464533)) (node (lf 50033349713947) (lf 118758262431780) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304157634752) (lf 8560181064089500958776) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 31337759301653) (lf 13422362648) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126004372998013082) (lf 9150449850652492824628) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925315) (lf 891820484734795844) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 1826971) (lf 10469900316) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 963880277863219272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 891787497708158984) (lf 16040911023) (lf 16040911023)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 734172510832263184) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 837755300114546716) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 981902372551442516) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980533429) (lf 7231889365801174908940) (lf 16980533429) (lf 16980533429))) (node (node (lf 5033517067) (lf 14631067738) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 117659958689846) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 945860934504169484) (lf 50033618214931) (lf 50033618214931)) (node (lf 2072827) (lf 972885282657959972) (lf 2072827) (lf 2072827))) (node (node (lf 1187981) (lf 119859854393428) (lf 1187981) (lf 1187981)) (node (lf 101717107957911) (lf 6715425585324827770924) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 882798991828877354) (lf 68725718605909) (lf 68725718605909)) (node (lf 3440913) (lf 972886384317087812) (lf 3440913) (lf 3440913))) (node (node (lf 1286173) (lf 837768490630152216) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 7896107283534492270646) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15503777959) (lf 1044957722384859206) (lf 15503777959) (lf 15503777959)) (lf 3195211))) (node (node (node (lf 4630618117) (lf 107212048302096) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 85769423847452) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906121) (lf 1004379691844468744) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577880247) (lf 972885281047347212) (lf 16577880247) (lf 16577880247))) (node (node (lf 42334217805837) (lf 107214061338670) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886327440) (lf 113262583201856) (lf 12886327440) (lf 12886327440)) (node (lf 1531274456545656852) (lf 105013293056020) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2105595) (lf 1044928579018129450) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 79171279847440) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 864785692898099244) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053766813) (lf 1004423675128807474) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440927) (lf 1044956074325377116) (lf 3440927) (lf 3440927))) (node (node (lf 88521223348365) (lf 927847081589604376) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526433) (lf 1116994970223116346) (lf 12953526433) (lf 12953526433)) (node (lf 8255266891) (lf 120960776134748) (lf 8255266891) (lf 8255266891)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 900827138327379996) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 117659287601196) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439435) (lf 1004418174752014344) (lf 120410416439435) (lf 120410416439435)) (node (lf 17249018089) (lf 972875385979420692) (lf 17249018089) (lf 17249018089))) (node (node (lf 1140973579) (lf 107214598307894) (lf 1140973579) (lf 1140973579)) (node (lf 8929043885775664726162) (lf 14362001484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 860278799299035172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067569) (lf 909828284765143096) (lf 8658067569) (lf 8658067569))) (node (node (lf 810733704834072708) (lf 810733698323546136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064487963) (lf 9150422825756193669166) (lf 33539064487963) (lf 33539064487963)) (node (lf 12987084341976450695200) (lf 108864469516348) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359023)) (node (node (lf 188431) (lf 136347495825432) (lf 188431) (lf 188431)) (node (lf 97926681115943859833552900) (lf 981890279399964736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16913350828) (lf 765686707470549000) (lf 16913350828) (lf 16913350828)) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 860280996711710732) (lf 13893198023) (lf 13893198023)) (node (lf 16980599027) (lf 1044953870738718740) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 113262784528460) (lf 13892706439) (lf 13892706439)) (node (lf 12416622771) (lf 16912449620) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139091) (lf 860280998456541222) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 972892980581646392) (lf 3227907) (lf 3227907))) (node (node (lf 10330428900450345598996) (lf 14362001432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311931) (lf 98962489573428) (lf 68723839311931) (lf 68723839311931)) (node (lf 1089999768120737954) (lf 945863686705791044) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3408193)) (node (node (lf 1564815) (lf 6862963500321660567580) (lf 1564815) (lf 1564815)) (node (lf 127007486189767) (lf 981897974504865868) (lf 127007486189767) (lf 127007486189767)) (node (lf 202317723713640) (lf 972885280778911752) (lf 202317723713640) (lf 202317723713640)) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 878297594512916496) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 864776897878818844) (lf 417827) (lf 417827)) (node (lf 15638012103) (lf 136347495694420) (lf 15638012103) (lf 15638012103)) (node (lf 16644980916) (lf 7231952416195958210572) (lf 16644980916) (lf 16644980916))) (node (node (lf 11476770955) (lf 917539) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 138550679928886) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 118756651819020) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17249050845) (lf 972892979239469092) (lf 17249050845) (lf 17249050845))) (node (node (lf 1204243) (lf 117660831187030) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 7084369473998944649260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767885) (lf 1004423674591936554) (lf 53332555767885) (lf 53332555767885)) (node (lf 3178773) (lf 972892981386952772) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521677) (lf 981883680853491736) (lf 51129505521677) (lf 51129505521677)) (node (lf 516155) (lf 963870381587464246) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 122610043666506) (lf 66528037642341) (lf 66528037642341)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 107214061027352) (lf 10000343173) (lf 10000343173)) (node (lf 810742502000967812) (lf 1134992876326617116) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829174317131) (lf 860278797419986952) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150697582724241866934) (lf 972888579582279692) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000834017453136196747268) (lf 107214061568046) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 63225610018867) (lf 12885688384) (lf 63225610018867) (lf 63225610018867)) (node (lf 119311441748167) (lf 882786897200971796) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105535) (lf 8560172049193664806954) (lf 2105535) (lf 2105535))) (node (node (lf 46731190542357) (lf 98965710602256) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719541) (lf 94563637755948) (lf 106115288719541) (lf 106115288719541)) (node (lf 16913244316) (lf 882810542673657912) (lf 16913244316) (lf 16913244316)) (lf 3195173)) (node (node (lf 8117288054694580748428) (lf 109957605818392) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 9150485886046581620800) (lf 581699) (lf 581699)) (node (lf 1958123) (lf 127558315868264) (lf 1958123) (lf 1958123)) (lf 3473755))) (node (node (node (lf 9597689991) (lf 963877533110681628) (lf 9597689991) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 138550008840236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173196812426) (lf 1044940126038065160) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712016057) (lf 882786895388966932) (lf 16712016057) (lf 16712016057))) (node (node (lf 3154239499) (lf 927848738104918074) (lf 3154239499) (lf 3154239499)) (node (lf 33538930286643) (lf 16643981388) (lf 33538930286643) (lf 33538930286643)) (node (lf 16644776150) (lf 105014366797860) (lf 16644776150) (lf 16644776150)) (node (lf 8658034785) (lf 1044936275599523896) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838675991) (lf 981870486713761816) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 1135002771931398190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 14497079356) (lf 942183) (lf 942183)) (lf 3227955)) (node (node (lf 1319067) (lf 100066027552796) (lf 1319067) (lf 1319067)) (node (lf 109964384813188) (lf 1116998268758130752) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584211047) (lf 8560054936911655288840) (lf 7584211047) (lf 7584211047)) (lf 3342697))) (node (node (node (lf 79174032212100) (lf 13087752250) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538124849165) (lf 12080218164) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714383) (lf 860288693293219852) (lf 16040714383) (lf 16040714383)) (node (lf 16846315739) (lf 7231889378995314442276) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143082815497) (lf 119859854393420) (lf 18143082815497) (lf 18143082815497)) (node (lf 101716973625493) (lf 136353804124246) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410684874907) (lf 882810541465698342) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 891820483057057852) (lf 3326211) (lf 3326211))) (node (node (lf 1946378251) (lf 16643981336) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860077) (lf 981883681256456244) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 990899682979577924) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 2214830097) (lf 9297933718055750565916) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 119852807913548) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990771) (lf 990910674404868104) (lf 1990771) (lf 1990771)) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 6509830169) (lf 810733700471226396) (lf 6509830169) (lf 6509830169)) (node (lf 8486430125394151096454) (lf 119853210615884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990867) (lf 7231862344203410636812) (lf 1990867) (lf 1990867))) (node (node (lf 109960827576452) (lf 1335372) (lf 109960827576452) (lf 109960827576452)) (node (lf 11611234469) (lf 136351522422836) (lf 11611234469) (lf 11611234469)) (node (lf 13826064528) (lf 882782499154460684) (lf 13826064528) (lf 13826064528)) (node (lf 9298289549712696230074) (lf 972878685588095012) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956877) (lf 113262784577614) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 16643981408) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 118760074952742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 1044943972181000252) (lf 3326217) (lf 3326217))) (node (node (lf 10537361547) (lf 900814488306286616) (lf 10537361547) (lf 10537361547)) (node (lf 35738221912093) (lf 7379562420672666271798) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577798375) (lf 1044957722250641476) (lf 16577798375) (lf 16577798375)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 89619861962768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 981870486714155036) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 1135043453861691488) (lf 15638012101) (lf 15638012101)) (node (lf 8121147447) (lf 882782497342455820) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 16644333688) (lf 1155085) (lf 1155085)) (node (lf 11745468561) (lf 117660227125306) (lf 11745468561) (lf 11745468561)) (node (lf 1089990970752647314) (lf 1044940126306500620) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056863) (lf 8117396146029278461990) (lf 1056863) (lf 1056863))) (node (node (lf 10134659219) (lf 13087146080) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8043618180232095678508) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 882810542271004722) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424537) (lf 8117513257211776352326) (lf 3424537) (lf 3424537))) (node (node (lf 85837127537679366701088780) (lf 927841584031383576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 864793389479493690) (lf 1564855) (lf 1564855)) (node (lf 136355080093896) (lf 1044957722653294666) (lf 136355080093896) (lf 136355080093896)) (lf 3539279))) (node (node (node (lf 13221601413) (lf 13087146008) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 100067101294636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829174300683) (lf 74773166522376) (lf 58829174300683) (lf 58829174300683)) (node (lf 1693423836756508728) (lf 7231862348601457147924) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 95118293082253) (lf 864791194952532022) (lf 95118293082253) (lf 95118293082253)) (node (lf 92487031301390908245950482) (lf 13422461000) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 118760074805268) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023663) (lf 972878686527619122) (lf 2023663) (lf 2023663))) (node (node (lf 83418980840616371454885892) (lf 9664462864) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1116998273120780468) (lf 1116987273641558060) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778319) (lf 118760075100216) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 270363) (lf 1135020364117164056) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 9150512907644345892928) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 972854494452875272) (lf 16040943787) (lf 16040943787)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 1135014318951071772) (lf 13355835527) (lf 13355835527)) (node (lf 129204227498123) (lf 11677564974) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132458639373) (lf 1004384090159480844) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835801273) (lf 1044916484390223892) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9731956875) (lf 102265521045562) (lf 9731956875) (lf 9731956875)) (node (lf 29140480991253) (lf 13825343566) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626206978123) (lf 945860936114782244) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050873) (lf 8560172056890246201400) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159239) (lf 12214255640) (lf 12282159239) (lf 12282159239)) (node (lf 855786745484361882) (lf 7084387492795500675124) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892547) (lf 127556167467068) (lf 1892547) (lf 1892547)) (lf 3359031)) (node (node (lf 1269911) (lf 10469670940) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 927851480038883400) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943823) (lf 8117396129536604045320) (lf 16040943823) (lf 16040943823)) (lf 3441009)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 819740899725983772) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 113256140800078) (lf 57729259987013) (lf 57729259987013)) (node (lf 16309182643) (lf 8560027917512914272268) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 14362001443) (lf 5033271307) (lf 5033271307)) (node (lf 1417357) (lf 109963377180726) (lf 1417357) (lf 1417357)) (node (lf 1728595) (lf 1004411577950584844) (lf 1728595) (lf 1728595)) (node (lf 14020102025499227422780) (lf 990882084149493796) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 9731940489) (lf 113262784806990) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 138555109113976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 860285396771553322) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293453) (lf 990907372917112892) (lf 3293453) (lf 3293453))) (node (node (lf 14698111115) (lf 819750793317302296) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 864791191529979958) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911015) (lf 990900782491205702) (lf 16040911015) (lf 16040911015)) (lf 3293511))) (node (node (node (lf 2483101701) (lf 981891930814890000) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 963856087936303132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638143177) (lf 127558314950719) (lf 15638143177) (lf 15638143177)) (node (lf 16712130775) (lf 990868890009960460) (lf 16712130775) (lf 16712130775))) (node (node (lf 24740957921293) (lf 878304193596047406) (lf 24740957921293) (lf 24740957921293)) (node (lf 12886327468) (lf 138550948364346) (lf 12886327468) (lf 12886327468)) (node (lf 46734814781461) (lf 860278798225293332) (lf 46734814781461) (lf 46734814781461)) (node (lf 974959) (lf 8560118005998136262698) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 136352529055856) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 864785691555921964) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718491165) (lf 945860937054306354) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522845) (lf 990910678834053194) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736230924) (lf 1116992771199516696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 927843784262795322) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16644907208) (lf 1004423677276291154) (lf 16644907208) (lf 16644907208)) (lf 3424597))) (node (node (node (lf 7231862348606289805445) (lf 819744752848519196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 11543347244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233316286277107722) (lf 891787499385962504) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905775456473) (lf 8117315071340380995604) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 774704907278172292) (lf 107214598209590) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133603213615283) (lf 136352864600136) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191327264458147414166) (lf 1004423673115541524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1958079) (lf 8117477217419641045042) (lf 1958079) (lf 1958079))) (node (node (lf 85771907383428) (lf 79171280273424) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261812) (lf 7084369475098456277038) (lf 136352328261812) (lf 136352328261812)) (node (lf 1585337444088922204) (lf 1044957721445335096) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3260715)) (node (node (lf 221207) (lf 1135026961187029016) (lf 221207) (lf 221207)) (node (lf 55531042086981) (lf 1116998268757901376) (lf 55531042086981) (lf 55531042086981)) (node (lf 2064618) (lf 7748299118475156291592) (lf 2064618) (lf 2064618)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 11678277678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 11677859886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 43435743043599) (lf 860278797688422412) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389615675) (lf 972888580119150612) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 105564055797824) (lf 11745222795) (lf 11745222795)) (node (lf 33538661720085) (lf 786516) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 1004423674189283364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 972888582535069752) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301641) (lf 622616) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738222026805) (lf 900818887963639860) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925283) (lf 909834889686761540) (lf 1925283) (lf 1925283)) (lf 3277117)) (node (node (lf 1237135) (lf 136349911810076) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 981894676372734024) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040714415) (lf 118756383096840) (lf 16040714415) (lf 16040714415)) (lf 3539313)))) (node (node (node (node (lf 1138823) (lf 878287698908119056) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 9150422815860589019164) (lf 303139) (lf 303139)) (node (lf 13490512069) (lf 117654187327572) (lf 13490512069) (lf 13490512069)) (node (lf 16980582581) (lf 7453250294686092181516) (lf 16980582581) (lf 16980582581))) (node (node (lf 80396297311661228071944203) (lf 14631329882) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026049810471) (lf 12214599734) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026183699) (lf 945832893937762316) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599005) (lf 8117450188125295378468) (lf 16980599005) (lf 16980599005))) (node (node (lf 10805715081) (lf 13087014996) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669491) (lf 810742496027377708) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 891817740988891178) (lf 51133398294557) (lf 51133398294557)) (node (lf 3457297) (lf 8117459212916736180292) (lf 3457297) (lf 3457297))) (node (node (lf 33537051025429) (lf 864790088797028376) (lf 33537051025429) (lf 33537051025429)) (node (lf 95509714830349899516968988) (lf 900819987475267638) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076870068535266164902) (lf 1004418179181199434) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244363))) (node (node (node (lf 2483200005) (lf 107212852920344) (lf 2483200005) (lf 2483200005)) (node (lf 98967590576290) (lf 1116978477548601372) (lf 98967590576290) (lf 98967590576290)) (node (lf 8560262138234951729288) (lf 860268901815189512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781975) (lf 8117450174931155845132) (lf 16577781975) (lf 16577781975))) (node (node (lf 80999653353768227677749252) (lf 963877534318641198) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886311056) (lf 12885590080) (lf 12886311056) (lf 12886311056)) (node (lf 1761367) (lf 81370236289044) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 7305793452179133595690) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 85771570872336) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 9150449846254446313516) (lf 66524816023605) (lf 66524816023605)) (node (lf 16913244378) (lf 1044940128856637490) (lf 16913244378) (lf 16913244378)) (lf 3490079)) (node (node (lf 121506840682645) (lf 105559559241752) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559289) (lf 1135009369001164858) (lf 17248559289) (lf 17248559289)) (node (lf 8255266859) (lf 122610312216668) (lf 8255266859) (lf 8255266859)) (lf 3490135))) (node (node (node (lf 4764803079) (lf 89620667269148) (lf 4764803079) (lf 4764803079)) (node (lf 32438747488267) (lf 11543511084) (lf 32438747488267) (lf 32438747488267)) (node (lf 1053962173398212802) (lf 118760074706952) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17249018073) (lf 8117369114535909539860) (lf 17249018073) (lf 17249018073))) (node (node (lf 1140973575) (lf 100066497790006) (lf 1140973575) (lf 1140973575)) (node (lf 8929061900174174208146) (lf 14630469708) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 136903762043081) (lf 860280998322323492) (lf 136903762043081) (lf 136903762043081)) (node (lf 8658067553) (lf 945857082320977976) (lf 8658067553) (lf 8658067553))) (node (node (lf 98966516703364) (lf 819740897712504856) (lf 98966516703364) (lf 98966516703364)) (node (lf 33539064422427) (lf 864786791604420654) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585337444088922144) (lf 111057050353724) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3457327)) (node (node (lf 778263) (lf 94568469331996) (lf 778263) (lf 778263)) (node (lf 13423386818) (lf 105560633245760) (lf 13423386818) (lf 13423386818)) (node (lf 2064556) (lf 7231889363602151653384) (lf 2064556) (lf 2064556)) (lf 3178857))) (node (node (node (lf 9739988966106397196292) (lf 12215148598) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898341) (lf 102266661453876) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714443) (lf 860285394758287372) (lf 16040714443) (lf 16040714443)) (node (lf 16980599019) (lf 8560280123490093989908) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 5637767203) (lf 13892968591) (lf 13892968591)) (node (lf 99517816152213) (lf 119861129461846) (lf 99517816152213) (lf 99517816152213)) (node (lf 138003542139083) (lf 860285396503117862) (lf 138003542139083) (lf 138003542139083)) (node (lf 3285391) (lf 990910677626093624) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345598984) (lf 14630469656) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064504365) (lf 981883680853753908) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258181) (lf 1004418178778546244) (lf 7047258181) (lf 7047258181)) (lf 3440961)) (node (node (lf 8191210140627507527822) (lf 7084324429206577840156) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 113256140750924) (lf 113812943986823) (lf 113812943986823)) (node (lf 202318730371182) (lf 8117450172732132589576) (lf 202318730371182) (lf 202318730371182)) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 819744752043212816) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 9150449837458353291292) (lf 1351843) (lf 1351843)) (node (lf 13490512009) (lf 138546787385428) (lf 13490512009) (lf 13490512009)) (node (lf 16913416372) (lf 7453313345080875483148) (lf 16913416372) (lf 16913416372))) (node (node (lf 13624254603) (lf 1335408) (lf 13624254603) (lf 13624254603)) (node (lf 16040452267) (lf 105565599039546) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020455122562727954) (lf 122610043158540) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17249050845) (lf 990910676283916324) (lf 17249050845) (lf 17249050845))) (node (node (lf 3422724115) (lf 117660831318102) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 9150404810258172526636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057749) (lf 1044940128319766570) (lf 68725987057749) (lf 68725987057749)) (node (lf 3227925) (lf 8117513256112264724548) (lf 3227925) (lf 3227925))) (node (node (lf 33537050976269) (lf 98962489376792) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 1116992771199860790) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 990902981514461258) (lf 66528037642313) (lf 66528037642313)) (lf 3359055))) (node (node (node (lf 11074084997) (lf 10939367448) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 1134992876326748188) (lf 1368103) (lf 1368103)) (node (lf 43435877294091) (lf 860280996443275272) (lf 43435877294091) (lf 43435877294091)) (node (lf 2039929) (lf 8117513225325939146764) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017453136398098436) (lf 98966986031156) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 32439284424723) (lf 12885819456) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804250415315) (lf 1004410478975811604) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056439) (lf 8560181056392919564330) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297269) (lf 963864884029259820) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 882806688410271800) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 990879889489084564) (lf 6443073560) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 614467) (lf 105558754033728) (lf 614467) (lf 614467)) (node (lf 2056427) (lf 1044956072647655516) (lf 2056427) (lf 2056427)) (lf 3244381))) (node (node (node (lf 10134560903) (lf 981891931620196380) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 98967723868206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 1044909887320743944) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16711884985) (lf 891794094777925652) (lf 16711884985) (lf 16711884985))) (node (node (lf 5301723147) (lf 963877535123947578) (lf 5301723147) (lf 5301723147)) (node (lf 31339638579237) (lf 16912449612) (lf 31339638579237) (lf 31339638579237)) (node (lf 136354006221000) (lf 882810541331480612) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658034753) (lf 7305793459875714990136) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838659603) (lf 85768349646872) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 6863008549512073887796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 14496292924) (lf 942187) (lf 942187)) (lf 3277107)) (node (node (lf 1319063) (lf 102265050841116) (lf 1319063) (lf 1319063)) (node (lf 13222035588) (lf 1135012667536048192) (lf 13222035588) (lf 13222035588)) (node (lf 7584211023) (lf 972875385174114312) (lf 7584211023) (lf 7584211023)) (lf 3539307))) (node (node (node (lf 900799099506311300) (lf 12886237248) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351112876580225036) (lf 12080283700) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8781650092016033906830) (lf 828739303625916428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315707) (lf 972870989006585892) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224988445433233416) (lf 10939531340) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12416622757) (lf 14630518874) (lf 12416622757) (lf 12416622757)) (node (lf 9224371956933029675210) (lf 882796792805621798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 909834881834975292) (lf 3482023) (lf 3482023))) (node (node (lf 3959660571) (lf 16912449560) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 7084387493895012302902) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 4362346525) (lf 783712102706954268) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 6443139148) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255332435) (lf 1044953869933412360) (lf 8255332435) (lf 8255332435)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p22682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152c26a44d38a96134a268c54b09a10c761d3831c86430e9c19042d9844a0b62169c22505a50b5e11282d684e7088c139440b878a102a203c3c5080d100e1e28402880b0f14202445b878e116a22ec3c708b9129e1e484a6899b152c26644cf8a96133a283c5490a0d140e2a485028a03152428045058a92141279ec3c71e7903ce1e280f29f6b0f247da4f9f84463e7a391c21f0e453d462a58f509eab0e9c7aa500380963d0a800c1751fff1f24393c7f70e4d3ff6594824f0b1610da399c73303b53fee28f8fdc9ff300e41e94ff78aca186a3dbc7cf0f6d1da63fb87689feb098c1b34ff3831206ea7f8c18f02a13fbe030806d086d03ce0368595081503be07980ef004d0f4e1dd83d29fdb159c00d824c9fd7150437285529fc71b94290813d1fae19dc7f14fe9956225b41978a8e894b0f242524fe7870e3f962908fdc9fc707fc1b9817f03511ece36e85451fb612443dc87bb1012200c3e287b30aa6072425c4fe18dba14847eb8fdf84021f440d4872f8efe1cba7eec20d1f613f6e0c18673092213ba791c67b06d1155e2a0855687bb01041ee4e759e4639d42588f349fb31f243fac7f70fe93f5e2a082010a42154a7eacfd512d60cc44b34fd586760ccc5464fd390760cec4404fd1818e070a7e5c84b1102226c7e5887c9f9f2adc55c849115753f360ff8aa515de3f2e1b98fb09f93162c2d44fc780c200f403e4fc3851a1d72252c60f09492cb67e1897c93f72cb450f8a1706e227ea7e2c54b0c6e0fe426944a5826e1292715ce2b1c0212bc7134fb18a821b942a98f6f13752cb67d88b3706e62cb21b5c3a506d53f0e560832f15350f7e02683de9f8304b42534fbf802a006c03e4fbd807a053c7ddc01900f93ee62a584dc9f6f01841274fb58a92152c2504fb38b26163c36842c7843a0b1a7d8c37b070e2eaa7d7c3c9025a12927d6c67b06d50ee637483b89f570f242524fa98afe015c2d1807b1f4f1f6c382c7c30e0910861e284210b12101a7a5c2210b16092a3aacf4b0ea93e9606c829a86db0e941b64fa3874a19ec1b64fa1831207027cfc5cb014609c27cec6d30d1d3cae2bb85a296db17b42f4857496cb086c0468260934b269479184131e29269620a84111e55268671081711c09265e20a857707a5264e4d28993132e2d8419d8b64932f0cbc1998b6c932726944d089930662265a0a6c04902993e6e35f86b50cd13e661d286050c120da27cbc21b012a09823c2c7c30f091c8e026823a847b1f0c3914045808a08f2392c7710e493e56026875c965316545944f938a1e25da7c8c6e11f1f178437f4f8d8bc20e8406c82988fcb200440187e487631b5c1cd820d07120ec27c5c5e10bed15562a086e10aa93e1e10f83031f0d3e2606886e70da1198e1e2854d0a96102a328c6510cc61b4212fc09504bd1d6e3fe875a9f0f012411d4f858aea18442e744a9826e12a2187c39f061d1c0e38187829ed70e6c7b54f8380620f427c0c18b030e11627bfc54b1722009c0c281f68ee71dcc395c8090ea919de3e3867590061caa068c6770cea15d2066c0cd001e0342126c22104993df604f845a965308845944f7b87460ee27bcc65d0b513dde0c084f09eeb17842fc4f738b82174a7b8c541041a3dac2aa8f6f8ef61f363e787cc9edb0a2c022875c9ed708341d94f698ce6060c1ae43db80960f6a0e2c6030aea18b430e41c3838607740e24f678af208c27b2c58300b60fba7b1c22f1ec301e43ffc73d0e071ffc3814f5f88c60a3c7104f5d8de21e027adc27d1db13d6672d8f5785de3b6237dc7850df61d0c1174f558c7605ac1904081823202027a9c1b9029d3d4631d816b09a13d3610081db0aa61cc440487c49c8f051c390c7410fc21c823c9c4f103b61eec40187328e171e4c3fe870a99c7192432a86d08cc3011c1ed41578e521f3c3fc41518cf2140a043c15700220542042c087001a0212327c64f0cc21b4218dc3c70b96028c22d42398d060da2016c129024e07da014c0d301f200b41e1802907bd00b67a68239006200bc016802919c6337c723828f01a2032c2eb81b1036a005c00f809d03ee174c2b185bf0b7a1a6c3688f510636093a7a8c031005e337c15182b084730a2c10f802904713d36018802f005600a47a88f4d1c0d3d4610f8029051a08e27a7c54d0bde11fa79fc22505f63cfa3c7c7c30f1d3d3670583d987860f627a5c8090fc51e263fe87928de31bc43c447d98256054a3a5c7fd0e950f6621283d88de71bcc3ec4f49825a053a3afc01d029d1bde37b875e8f171bcc3c54f4787860f72707c031005e00ac0148e071c1e3d161e1842707b53d0e1e183de8ebb087c11c47478ffa1d1a3a6c75d0fe21d327a0c21f04792e9e0828ba58f961c5e3f58716972305940b480269667059c0b18026966319e40c58502965301b412749bb87360ec24d7c5e10dc2150c10585550dff1f2c37f87e90bed26964d789bb06720cb44d249bb935e2e4419589ba935f0cdc1948335135d2c9e598838106de2c9c594850b16492cc65988ba506ee2ccc2858b34974b2e9c2858ba496632cc41bb8ba29deb3b8c2558ef49e7f04ac30482d49de3077c0f381c09dc33b8477284631de13b8623284671dc13cf60c3818b08b93cee0f081e9038137e620784151bf108be10b822e9e73011c1ef41558086055279bc20d075d) (q (ReplayFast.packedGroup 6 0x19bc34850a5806e08aa851c6250c8142862e185cea13f01ec3ff823081d3081c0ba87270f92155a073c0e701d2009a1aec66f06b9417e105905ea13b082c2ab43118c520584188509b82ba189425c50998262009a84bc5df0bed06161998184a12b0ccc0ad8627062138160d181a51c09424e0b584d4a12319b483644298c4a190a0c2c15b02ed04d60c281ba826304d409881f6808310a40208082a11f10a41ee508d8a46149428e8a3882ef1b741038176875f08141c286d9066a0eba845c3a5031207da844c18906d9421e04e90858b8609ba806c20d2019420e0c48faca103182430e507f8162410283ec737209d265e05881fd132e2e965d281009eff06247bf507b84c60db283cc40908fd2e9e2a0815d174e155a83bc055048d41d61008996a0e71e8c3e54f6985763da27d2c51f040e3e92838c12b05a141be0b584d2a0b7080c82d506d8dae3e92835c3c9078e1402389c71302051a0e05d87110f0d0996379878280fb1a0c132836c80bb00f402e807ca0d33ddc80350678ad61872832c7b50f91418e09e81a6a0c31eec3e3472d8e5a1dea82fc0db0201417681983d2a0b7177c06d871a8f631ec482cc7c50aad3dfe1318fa2818b03147bf5057830a061c0135055837e414e3038faea0a308fc19147a18f761e82827c7e30bed41360c48fa28c6718cc368504b88761794238460b8c161b42824c5e50531411e0248f40a08b168c821c6f30e79410606c85e10e3540761c5901ca07f0364080503d8dae401a81dc5c304d91dd636c89bb0d221f543ba435f84aa0d7a81cc075020540de7fa85f6a06b082c03a81778aae3ffc0bb50218dc6408238ac7270e2940ce3a28786a06301d40828ba50aad40be339843b09e140b65998322a05707fc2938fb0a0531a1428350278a7a1412812c3e30c52058425d471993761c6408050238bc2408680b88059ffa17da399c6750e651cbe3978804a03f0184126501d8db226ea80dc18b0a093f6e33788030bc209543f1872b0eda3f6c14c501983221a1428245fb827a06a22fac5fb0d4a17d280bc1ff202b1b8c4dd47198e321dea809c20d20231b944dd900f8ef61f342ab500d8dca26ea805cff50bf106ae0d58677200d402633c85049ffb1df43f74ff59fa6155a7edc1d106bd3f4e3e687ec8e271e7c3894fa9823202127d2d0071f071a447bbc7d50f8d3dc60088faa9ecf012411d4ba78dfa1f1202fc20b01662e9c803405d80ba017c0fb4f6383aa040a7a6cba720093cde0ed87388e3704042fb871b0fdd2cb600b807c935f0fcc26947c38cda1f0a4cbc6d70a4e401a407c5411e99203628689ae901708847fe47b38c4a1eca404c4131f51201e0178f628aa71b742a948038daa3e2a400c39b1ee11ff61d28ff48fef150c7ed47f18062265a3f5cfd311511fa61d08fa48fc33f5459647cf87763e0a12fc5b904bd1f0e2a18f768f4b085c7b342c3843a0b0a115c21704550ece1cd83b285330e8414c426184360982228c3bf08a10fa61de83e887df0ef41f74311873e0c42123c219048d091610c824485370e8414d444d877e1132118c217046108b610b822c84bb086c12e4233842e08ca164c21d05910b1610e82c48eff0e6c79b43af87360eba1d6c39b07590f461dd83d087ab0eec1ea449d878212721f5c3bd07d50fb61de83ec87e30ef41f844998782126224dc3c1093513c62a184f088e3151c23847318efe1cc204bc77f012d1df63bf877c8e371dfc38d41db8f9e076a396c7cf0e591dc63e787a48e331f3c38c47298f9e1ca2005c77100151d163b887448e231dc438847078ee21c1a3b1c7710ec51be63e186f88e1f1f0c38747df8fd61fa23d1c7eb0f451d5e3f587568f5f1fdc3d747658fee1d923dac7f70f691f5640188008f77200c3dd47ad90061eb23cec8030f391d4e40187528e6f202439b46fd90121bf23dcc8090f711ec640487b08f3f20243cf476d90121db23b3c8090ecd1f063f087c08edf1f843b747bf8fe21efa3cbc7f10f2d1c363f8870c8ac31ff42b046ef8ffa1bba3d4c7fd0f511ace40686b28fa7202c3594739901e1aca39bc8070d6516ee3ef85ba8ac31f4c2b047358faa15820edc73703b51cc639c81da8e131cd40ed46fd8e62076a04bc709012d002e37e800a8df31be400546f58dea002a377c6ef00150d761ce835c86bf0e741af44ef8a8613ba25cc545097112ee2a284ba88e7151c239444b877e112a227c3bf089d11261df8448893f0f0424f50078a82154a2a7c5410a9d15462a085509fe315247f84feb841a3faa791c3a51e450f761e183dc82a315240a843b987460ee27dbc2211f6d3ce61e18f3887bf0f0c1ef4fad874a3eb27e0c3c91f81011610f8044a00b082c2aa4f6b8dca3daa7cbc5b91f2d3e061e38f808953183c2544f69873a3da27bec3c71ef93d961de8f6487b70f0c1ed46618786198211cc3a504712cc629a8b3087b3012c1ec42a387520a8a11dc21f047508de10f823688ff153423f426b844609aa137c22304dd09b6111826c89ff152427f43d787860f5a22fc3c708bd11661e3845888af0f1c22b431f874e0c7a191c3a706450c961d3832489430f242504369874a0da21b3c3a506cd093e110824e84970884125425184420942138c22304e10b4611282d085ab089416a44a38792128a124c221049110261e2840889ab) (ReplayFast.packedGroup 6 0x33de2b2824a99eb0e941d383a905a60b442b2801904a133561d283a7215a349a657c3a5074e42b46954c6f98de35ac2098c2a98df08ec2078415179d027604e8272987b023405d4c2ba15631225eec23b074e0ea42be857f04a201846264bcfa15631325d9d0ab18712e2e2b1825093ef0b8c6a842b3805e104c02b83a907461e1c383874500f208bc07c8275056527ce1d283a90b96028c13948ed847a051a400c3a707461f82226c5b908991ffe2b1845a885710ac05f44d98af241143d244878dca143440044858ffe08ba22cc46d01f2121a215c3a707523d0c006824887b31be43a1423b874e0ea42ca806d04a1050e1d383a91e9502fe0a18caf017e33f41ec8d06817f02fc684823b08ce31bc210c3a907460a3c866423b93e6335401d857b017e34240a18caf04760b6c21084ab1a0e34143038cfb05c2430468082330e861e141e88411217510864f98cd5007615ec11d82db07aa1e1c3a289f681bb0a3c06740bf81ba34342108d07085e11640a18caf01ba34348018cfd08422e2c4f98cd504760b6c01d857b04661d0c3c28d07085e10ac0968d010e1e1b3c0fa84d91f820f44279841108fe30f4242803d01f2043c0a78c6f032a02fa215c1f10d9610aa26cc143195e04b47e088ed09e6340a22cc1f10d96181c215c65b09aa1362210cd0708420374686841d1765108606e8d0d0d8a07ac6838459084211d468185070855116606e8d0d083a341c36281eb002e11642838a1188ea120a22cc42b1a0611d422c442b9716050c65789f319aa08ec16d83d90a7233f40ca81b90af600ec637823308c60c6e04787430e1e02f206ecb8b028632bc06e89f319aa08ec16d86c503d615e42158d051a0e0f6467e803b04661cec39e875b0de60c0417d8cf919f633dc092860105920b1c1a9833119ea0f74680841b0636141c29b84a38c2e138a18dc475063510ae6838b8b13e6335411d82db0af2050c657900319fa00ec11987430f0a1cec378812d08560f444768d0309e63f04251856b096e12f422b8d0108da0fa62bf83e88857050c657840f082a340461e82e10aca10aa476c143195e118c63780431ea50a0621283d682872f7486989f319aa00dc06e823b05b6284439d87430eb608f40a18d0705020bd432f8cfb19ee0dcc16485fd11da1862215c40d081e340425e806308110a06215813913e608ec5e78d0714221d0c3828bdd13e6335401b8281187a42c41eb4bdd9a0e2f741d383a30cbe0d325eec42b027227cc11d8cf902e230f46838281179f33f42578d0521a20c125d9c4bd09b510ae4f98cd5006e434c11d82db085634245088743047a051c06e83a50d4233ec5a7c37307162eca215d0d313e6335401b823b05b628442158742942327cc66a823b05b62e2c85249fb8cba0d324fbcb8b046510ae11e8bcf028d037667d8b8b17ba04e41d281e303d60e8c06e8cf7085631bc0dd819f13ee28441a98c2a8857037467b8b8b13f503768688d0508560374857442b97ba04e40f181eb074631bc0dd819f13c103764f98cd5085634342bc823b05b62e2c5ee803704661d0c11e90d301ba2d3c0a340dd93e633542158d0d0af208ec16d8b8b17ba00dc119874306fe03745a7c4af1e7233f24c8c3a707520e8c5a78333132130ae1428cf49717430467d442b87520e8c2158275055d10ae5c5842a979f068c67d4b8b93e633542bd8cfd16af109c1eb442b93e633545ee803704760b6c11987430e821dbc86a80dd085623b41cb8cfa91db33ec0d186a11a11037611e90d313e6335401b821704760b6c61583a507320e9c1d483a3028a051c0fd8bd117462d5c5c588ed0c2e05fc0ad8bcf212a1dac0ed80e101ba1be286ac68921aa10ae6838bdd21b210ac67e50d9895e341c682865b21af181c30c442b88560f5a86ac9f319aa08ec16d8bdd006e08cc3a1823d21a6051c1d283a317460dfc67d50d38242047c6828cf721a30e941d390cf826e183c16c50cb8b82173a5eeccaf04762f7417d8cf68003000400182610e9a0b22860c9f319aa09d413b90d093f70a3c4fd4bdd97ba42be1d283a3153d2f7667d835319ea2e3e142903a966f0ea4590c3a3056927f65ee8333171d27ee1d283a3164227d486049f3a19e27ca4fac3a5075242ba4f9cc6f21a633e4865823b074a078c0f583a7074633ec59b8303195e06ec0cf89f313ea27dc198837513f6185c4fe4b3784f6434258fcb37065e2c7a869c2ff0475434681d8cf4a19f432c1d483a3219b0454156503b874a0ea481d50cb847608d47e142918522011239fc70d0e7d43261d383a3218f197c1a450c58d421882861c60721671a8430f50b1881a01ec02b84171a0142be04e826a8e43104c2bf805707dd10b601b81450e4208c21eec40f0afe3caa170c4bd1f5d0a0621683dc847708ec8578cf6847708ec66a83a7074642c485983a714e908ee85983a5074e08ec67b82e1046e2d7c1408cfb21830d4c67a423b874a0e9c1688011047542fe1468236a17b15942d650b3874e0e8c1a290b3074642d467c50bb987a42e61d483a302320ad285bc6071f8142d64b2832f14f142c616f90b0a16742bc67b82e119aa0b8c67d42e1a15e33dc1d383a31f0e32bc17090b1868a33e2857c3a5074e42b630482d2a1570e9c1d490a980c20922853c39d0cde1cda38cc2090e31182e306860a8d23))) (q (ReplayFast.packedGroup 6 0x18623d2c3a5074e182417a82d28e13043c6428cbb0e1203e415c87a5006e025c66a82f51a7a08c43a1870500ee0434624407780aa05c403b47a585b6335212cc24304b21582384c28f056510f63a28230821f0e9c79f40dd874e3cfc5b4803b074a0e9c06e8c63198e182416982db05ea1e94658873d0de610f40878c36887b025c2c083a70746105438440dd96d22e1c01d87a50e861e141dd90d1074a0e9c06e8c95095e18243f883d305b230c420680110032020206ec03b012e1e9486883a5074e037430482d305ea350c6d4810f18a6015420a843c821f043c218848c81bb1d0c11e83a5074e04842578147032a182416c8011003a03725c3c3a5074e0b6c8564b698842321204ec3a50752170c04e4b1d882626520a1c353000102fe2bf85a0812f02fc0a1809693ff2e1c1998bbc93230e941d3898f8c120b6216fc08d011e344c4f98d6e812f02fc16f80968e133f5479545e386660cec58e45bb86063d0216fc28d05bd10ae2b185d485bf0e9c1d48249001a1d7211dc2872075025e2158097015702ac2bc857719bd02ae6c1857b19e1025e21580bf05be025c05590ab04750d263b4870885670ea41d182ac847708ec6c98d8318ba104402b803b074e0ea41d18249049633e400b85630afa34dc15783a5075209cc68f82750466359c39d83530e961bc47cb83ed1b4a11b422d40ab817e10ac04b82b305be02ac1a443bd8ac6173a055c0bf0c7e08ec1d383a92156092c2be83bd017e42ac215823b1ad6312430b841301550ef601d823116ce1cf462686f3082a3caa1a4c0bf085608ec6378348815702fc11d842b1ad615fc10b83a707520ef439d87430e7a1d2c38286f30b46168436d85cf0bae158c2e085c304ea09446b78d1300a2018412f8c490bc200bc0558078877b0e9c1d48231045a00bc13a8c490baa01845c54349817e10ac04b82df06921f743a28231045a00ec13a903b1a2609dc6a84349817e10ac04b823b069235ac2bf85a30b4216ec624802f077916ee85580be877b02fc215809705be0acc3fc86150d4235441de85d304ea08b43a187050e761bc436d823b1ad615fc02b807907da177c05585e3027216ea2f1c7f90d4235f46a881e303d60ea465d81bf0346178c4ff43bd847635ac1de82170d8a0e940f583a70752158c2e085c304a235bc2828d1300a20064030809504ee129c16c8c49045a35d4693802f0e76049437747f98c321d562b585ce8bc704e41d383a3095a35d4868834d060916ee21580bf012e0b7c2dd802f185516ee21580bf047635ac2bf82310e761d0c37887050b7630aa1a4c0bf0856025c15982df047600ec11887430e821e143b783d307a2178c5e78d170eaa330417d83491a5635546c7835304ee14ac29483948eab12bc2588d8b1b1e181c12d45e3817e10ac04b803b05be08c43a1878507a20f4c39d86f10776085c1d383a90afe2d9c2d085e3027212bc2588755064e42ac3fc805100ae094462c856310131a842e747f98db60fb41f785df0c4a10a43fc87b70ee212e40ea815f08e210fc37c47558db602fc21582b3074e0ea43aa825100a20fb41f785df0c4a17dc3f387e30f6a1cac25c909b03aa058414d898e8eab158c2e783050d4243446d645e3817e10ac16f809716ce15fc01d82310e861e141e887050e761bc42dd90ab0bc519c61d283a702560b622f1c34918b2119c2108c308b771b6c02b899500f20fb41f782030bbe02ac223833b1321111e0ae842902af055c0ba40ab9f161d543f440978566337c16f809701550d562e08f7c86930e9c1d486a119ee186212dc6a10c3102ae1d383a30fc20d3466d4097869218fc11d8ce519e2336c3098bb3081e15fc1dd803100ae20241ee81710fae1f6c65686f10eb61c143c282fb07da0fbc03c83d119b2337406d84b7043a3ebc6738601024a158416486ef0bc6096c223867106aa02ac04b85ba8693197c67542b385660d2431f823b2156339466f8cf1081e15fc61c803100ae0f743eb87db0de21c141f6807908da03e42444993a16a29d21a4c3a70746264c1a48cda96cf00ec67d8230932b015c03d443d806e05c484f42b385be3404657843d16ce0acc6dc90c91a9a26545c78d1e932b26546b342b380760eec1d383a319ea08c415986a10e7a1fc437983dd0c7e0d2430e89930c0e352c2558d4296cf01c4657803b05be08ec1d28d93082a08c43a1878507a22f3c68b8b67064e432467e843716d12d9e11d8d411aaa26561d283a707460d4c5b38b5f065e26525e7d03b051227cc64584631b1110f611d8bdd087a2f3a5eed0ab18b910f621e8d0096d30d4c5b4443d881e2f7401d83bb042e1b140f583a7075208c439d87430e7a1bc43c286f307a20f7431f86210c3a1a842b285fd0ad6181c12885610a06014400b806107da117421e8c509a0308ec6b58d83185615fc1d383a3005e104c118873d0de6168c31f8993069234f267ac57f082608c439e86f30b4618fc2e789f78ad6186a16fc2db19ea0b7c66f89f71a4d0b7e16f82db19ea33646808d0399b643246754d0185ba337216fc2db195e0b8c16f8cfd9a7643246ae4caf99ea08ec6578d371a0200ec67e822e9a0309d481d8d0f04ee349267ec40f0e861cf43c286f307a60f7431f861d0c42181c3508d2f095634ca67dc73d0de60f7267cc3a5074e0ea4124801905b2) (q (ReplayFast.packedGroup 6 0xf04617853f1b4e028c690821b01be022424e855d0bfa18041f78d390e4a17fc02c87928e4b152c284850f0a2230645178617209a0b5c095872481130f04249808888bf267c6d344458a9a2b821f6c05b0b060fb21f2c41b138d02262a4854d07ce0f943778561011211142d8845f1b4d271e2a589c69393152c20689c789b636f24e0c54b084a136a4cfc0a31a4119167ec8644933b2dac6d3499ba002401a071c6a101c5265623183d48b970f548198258814715242a680a30b96117a4aec60905ad1f664ae86890fb2038e2a4853681bf037c07186ee92bb15242a68b6b1b4e25744e789c7087627024aec6a10fb31f646e085491f2637042a4899d13991f666e085490fb2273c4cd89d28953152c2a484a892b7119c1ea47d9933e07940f68d69132a256c4ae81c100860a4467982e30fb234e24aec95b133e021a4adcd691b8207940f6854919a606fc0d1895f12ba14344ad499f8a96185c26e8dbc933b14544e4499b8a16272a4cacdc10a92267c4ce850b13351f761748d6885d70b6c17582dd05d2334c69c814d19e51c960f281ed037d16ee07290488b4301242dd443d81761c3437a43dd87ba327a202c7870e0e16844ca43dd995610142bb8c83087a1f746338039170a0f4c3c186f307ba18fc01c8b8507a61e1c39286210c3a1a843038609194a326463d81a302420b940a347dd887a07940f68549010e07043508536829b04ac0a6443d887a00ec01c8c6d0606319a21eccab080a15dc21e83d30f061bcc1ee863f1f7110f616d8cab0aee2e146338fb90c7e0f7418187dd087a31b25c2c4af19322e0e3038fb489530f242544b7f807e3f0a2d0c7830de61e1c38387810de215fc2ad80570b42416c03c4b6b8a9215345b1c5c108ad10162a5854d081a10542078c35191e018c20243dd8aee152c2a683dd191e03cc63985810b46103420a840500c630d25b0c6d70d252d7e342819106d92d662a0851f0aa62d567ec864296a309942d04b4d82623eaa4fac27d13e92c96247850916492d2e33c84fe964b13fc272846517f92c562e185d293eb0bbc0cf8e470465268e2e0845a8247410c117408b8782048c04586ee91db14dc0c5853c8ec314dc29e874f8316141a39ac4e30c5e136a37bc58100aa09122adc57f0826015c1f6449f8b0241da211c57f0826168a184c63b2125096601d82328013049417182c904b208ca000c0010ab608b439d874b0eb60022000c2c500021bdc3a0822a858300dc1a9811f04c21d3c3a586f70e760b242ad823285070bec8404273803a033a12dcc7704b60b8c640425b9902096c184803b0af608cc39d874b0eb609cc63a89f30e8e025c36281eb18fa0c1c14182c70bfa180464a8fc10a0a170c40442838446025c0038125048e32542be83c90c0e170c2ba4273812e0d4c004830718fa096e180876080130b14161855f00120982065c01d019509663ad873a8487108c03f40cd822a033211ec1250c02127a04ec19700ee08f46a88c81007615ec6928cb505ce08c439d83bb013a34441218259095e12c46ac90c31ac1096604b8219074a0e9c1d48b6316d62d2c160825884870e9c1d18305069a197c6ae423d832e01dc0f181eb0842321463b8c63037600ec2bd82e3023e0c24119873b0e861d043a2875b047a1dbc139830504860b242fe825b0cbe326a12dc25b0c32328434481a30729090e08f8243028e12bc2588c9519420a0c64d424386a631d408f83bb074e0ea41d181a306fe0dcc65086a117262d64160809704320e941d4824284e7025c5c583070ec231f2121c24304821cd437785b1011209ca3b0c3a70746431c64d430984ea09dc81d8c748507181c350865f0c31066e32f8620832f01dc66f8c690506340c0cb8cad0602336a0cbc2db19ba336c66c81e303d604e40cb8195037e33ac32f86a10072047c04e8cd70c320d4c2fe86070592339c3b084af11d9065e66e8cdb13ea33ac32f8bbd074a0d4c4ef8353012e0e941d383a9074604f40cd819706122d345a88b5506161b7c32187fb8ff61df41d943099852025c1d283a7052a268c04b83990612076c3bd83a507462a7c55686df076527d666e83a507460a3c4fa8cd706a62c54509838717452c561d28b24850731a41418cd9012e0c1c1d283a70746337404e8cd706a62dfc5c28389051e2c6a141cb8719b2025c1838cdd17060b7404b8307074a0e9c1d18b5f16c20d4c1b88cd705062c525c1ccdd19b20e941d3861717060d4c5dec09d19ad2ece2b5861897170e941d383a316be2d841b98a00970f33645c38cd9012e0c1c04e8cd7074a0e9c66e835313452e1e04e8cd7012e0c1c1d283a707460cec5bf835319b901de03b8145084231a25b4c28f01951fc61bf8ba28f4b0a3c2e94709874a0e9c30482f905a5137e1d283a705ee41c20a2c28d021f0ea41d182ae80ef434415c822700ee156c055857b190a35d466a82db05ea0bec304809d1a7a354465d8d13006e264413b90a50e761d0c3d4823d021e12b46be87f11af1043e24e8145096e05c46bc8c490cb610d426f407780ee2cda086c01701950376008801d019101de0878077022a318a03bc7a50e1203745c38097007603e417682310e861c1403b810c932304744c8410d821a0e9c1d18c5d16d2315a5c3cca719360e9c1d18b698cb61f823d2c1150f4a31f23f8c6a10cb6) (ReplayFast.packedGroup 6 0x282e5bd8a3514152dee09d813d16f528d609f8a349a033f7c8034cfd840e080c4a346478dba2c2a29fc0570e4214fc03c45f38be630d43234cfb8dae147c8034ba186760cbc5d04cf9841e14ca0b2c165094d33de1658fac99eb0b2c7d681e7064933ce0ad8a2e89ff141427f818d1f5531ce1c08c7299d3189425d4ce78dc2155a672c15b02e92f4e2898bd299a71b842a74ca18b3e334a4d2c9a51941336601d83d499a71b848054ccb826607da662c58307e1330e01783e70826015c7b04cbf82d60c8a61ec7f50c81199e01d8666826304c425346678df62e4a0e3c033187a1cfc11741af8cce16ba0d6c1ad038e06ba65cc433091532d60e781a88d27149c83a8f770d2532c64bd8abf065e2a62657c96d0276278a656c06d049932ae02a8c5496b3189c5ac4ca19bfe37e46fa4c99864a0d2a64ac2070c4e1b7464a4c61960a318455f4c9596aa155a647c7f50c85322e369864299071b7463dc2070aad31de19a8a4a98eb0ce4522478f8e921e3c7b24c73841a3182637c47900da101a4c1c331130531b61028c6098cf0ccc5234c63827e05d23bfcfeb1ede1dfa630c6e5201e1dfa62ecfa700f11916322855685e70bcc0dd4c558062315262bc4330109315603c87038e061f3a61ccfd90aad30d63fa87e698631e1422f4c2f949629741ba8a488cc700c420a80550dee198c03c4c2b841e06ea614cac306fa2a7a5a8cb5107a13066561839313c130561a98a48981b29744eb838b14950b9600b826e8013180400442c185ca0b025d3c207174d3026101903084b701dc12d41f3895607ca3eec50b0fb9139e04684e693eb00cc4fa4b598da62d62602c50f21212d9e2bb8b668d271b543494bfd8dae3e925fac6e320452fce1be8fda93a316144e849c78416271a2e5c57b0b951a9601b86a4932b00d44ca47378aee1cda4adc03512b52fc6072904a97bb060c8174bcf841240fa5dec20b1f61154e2a08552972715ec5c94ba5870e405a1f3c02f07cd2e8e0ff901c84bf086c12f477f8dca1dfa01fc03f0eb90a261449086966315245984b9380760f4222fc57708bd2e2e2bd84b10b952e1e2858fea970b18ec8374b258b0a161c3684ae18c120bd430e4a2f8c4e0c3a513c26316bd11ce803907308e528960c5850293a7079c0ef81bc93a316f42ba406780ce07da4e7c9cf1caa0b8c72449cf85de0b9474147bf8b0209123d5c0971a9a347c69b827706a60c1c000425b84b63212299c54d01da07da068c221078a165406841f388c213940f985330f7e1eaa4e6c5211ce5272e6e98ddf05c637ba4e4c5e70ae9271e06c8ba52009267e36a85f6933b036c2ef847289f3182430c40a1814213e422e45cb8076172a489c50d200923de1088f7a8fbb1fdc83085508fb308040d447b186620cbc4e847a78dba10a23c9c6dd040e1ec484d4737881e3fe2392c11909111b26304861a8d770bfc11b46a585da08c2041c40d0105198e3a387008bff04ac021815287bb13b41ee453f8e0e1e421eec3dd191113b62a68115091113a61058f4c89cf09ec0d280bc893b0db406f426584ca3caa24bc055100d05be5b5816e892b1d6c1624493807a3eec0a9445f882a1f3a221c6270e6d05be071816e87cf15e411742eb8c120bec8594291841a1b941d98f6f1fd5067637784970ac103f64e08d9c8173119c01a819d01fa02e2145c4e909ce3cda0f2cd0b01e636420b7c0590516400c17582911b02118c01a80590aee2e0c6d7808f077e152c2a4854d03ca2fec5fe8bf111ee0f54249849508861e04377856100a20f9c0b741e588c6029c5c18daf03ca07b42a4854d038212742488c0717ea289c22f8c08893b152c2a68a2518062fcc602845f840211162ef843f8dc21bfc2a8429185d61b0c24e84ed05222e0c6d580350aee1194047854908be315420a83d10f0e1c4421f8445017a1484603429188ca029c14844ed89562c9224ec4651706029c36181e503da15246bb84e5164a301c29081c1144d117e2a5843109b51116232808f1706152c27285171aee10fc2bb8035017a36ac388878707a2103426d443f84ea1684674827d1ab50f962e185d085d72e0c0538d971b4635cc23384ab052307940f6854917fa2ffc28881c114450a2e5c180a703ca07b42a48ccf198606f466284e5051628c42558cbf1382332a145cccf034a32e2143c57904b300cc11941f389ca08f20b7c57d0cc6364206fc60902560bec16b4093850e1682048c57b04b101666de80591382361a02ccb831b66016425580e31b8101660488059006a00e401d8cab19a633cc14585a0812315ec679809105fe42fa048c1f30d7607943648d4f01220c847bd87d9156e0cbc549409183ca07b430482f921660a446e08cab1ad207040d282eb140d01664e48b831b66152c1e987870e8a36f426e865f1a9e016408e8121024a334c69c82fb02a6012467987dd046101666de89c907a61e0457783e51b2a152c5c18db3078215242a68059181a244c60a80df07ce1bbc0b780910126117a0b7c5490a9630543ec815d0a9a30341038c2f0a7e1cc43d38ba70d4a11c421f8bfc81131f442a840599b7a27241e9878107ca36545c18db3088a0164276899c80b31f644e38aef040e152c26e865f1a9e2e0c6d98c2f0a7e0164272846f0aa210c43e28c6102de1bf202cc7d9040e1ea43788b831b66)))) (q (q (ReplayFast.packedGroup 6 0x32b2202c41308090a2e2a1828a833b0f040ce4d398a120a42630c58d0ae92f5e7908e4108c63cba5a6c2071aa92bb64f28aa306e62aca37fc91f1246124448c46cd80c23d82098c119026117c673e827704fa38522e2c6e10a071bfc669439b840a210a098cd61051a04c2179cab1159e0cec4b641318bb204c46ac84a307ae4082098cd6105e6185c6b484810b7a0aac08a86cf0d821b3435c85d90d8e0a9c085811b0be236547d986a10262403c7e687e1064632fc6d681e71de22d344af850315da3ed41cd41318d721b3c36686c10b7a120416d82a70be23ecc6ca8bd7203a171408d810b050a03e40988c6099973ff47ed4c619df23a1c6f290311dd104c620686c10d8e109426e84b71a7231841b68b5f03ce04c426a4c618d8e32fc2ec8ccb060a31840e0814b030e361a630c95f1ff23184805852515dd34e66f38efb1dd634e477242f38c2e0bcc8118d590bb2405c1eb8cf589c626922c2c2cb1e450bce6b082f30b0a16f415384810be10bce30b8d61054e0a142de83270556045436786c10d9a1ae42ec86c70902046c80e8d950be23ecc81b843719ea0bcc7d685350a1205948138df907372af45828b0715ca2aa457c8aff07361b6c6e04df9852225ac5608ab91f9e1e4a67ac6a105ea3d0c791800f013633d2630cc61201614746fc4cf58d8217641a68cf5170a13fc576c95f1ff2402c2958aec99eb0c9c2ec86c719e940de6b082ab0d8e0bd41a68b7b09b933d61a6895f19ea31846fc8fb505222afa819cab105222b2a818c5790826015c5c4502f95ba2acc1988a90a04f2acc1488ad8a04711e42415021890611e44d29016a03b163423c85f0a02f2b2c5668dbd12d940567fe9014a01f2c2c55f833b12f54006100820712a5372615785ef090531868008c609b8b37142078dc89ffb3ff47e9444d812a113273ece7d04f6381a758ce2d1d1a09e47584ff19fe2268a805cadb1f6a2b62800d0011f6a27aa800cfb520422af25a6c6cf0d9a2d327fcc95313d636f44f64f4d84260ee2576cf4d15da2bbc2868ad29fc302442bd803b20b93f364b78add06762aca5c9c09120662e4a7e5cfcb113608344404f618b1e09327a6c9e71f9a2ada139c01104e537e655e89eb06e62aa26c3cb911b0d269e19889a6973f39240b88e86971300bc7b082308c1f183c7a6473f8e7e08aa4c2c3310521257e4af8b9e8bc7178c4c245c5890217124c6c3331711260e2f189831319055e19981569b7b1b841039036973f37e46de40cf8026007c06749ab84aa16ea3d8c7b1173e0cec4d541318d9e1b340984e57860e395a7efc1810a221f627edc6e307653f662bd86669f833f0426e4fd38dc617da7e1cfd30be93f0668285389f73403c7b54e3b882238ea7dac6e1206d273609e89cc9f6307ec8314fad8602070a0e3c279038d257e6fc820503fe257a7d3c2632111332e66582d8973f1ec45cf4bb9831a409a50bcbb906ea0e2c50b4bb994820dcc5dc4c398dba30e43d34fa5841602c429281aa9f3b016c12345fb8a5a17ea7c9c3f309a91eee28987ba9efb365430e4e858b7a173a259c51d0965396672c8ec505ce3a127b7c20d0aad3d963ea868a9ea704fc25946458dba18943224f4d826e129a6d5c2cb1b560daa662c05b19893cde1ff806e890b121403d4e5583be0c8a723c1490375341636086c71a0902fe20780be9a2f149c68b42f383120bcc1b54ccb8d9e1b340978cca97af15a42b785f08be7167c36d85f29743182416a49b98dba1b7c5eb480780ae201a4d6c9ad066226e24fecba113f937e61068201040e25626facf131e0210546f74ddf803a0b5a50ecbdf143a0dfc5d44b9582ba056c5ca4dc18c4a1eea6dec9b703f6286a6c3c6cf0d9a1b1c03784d5079242622e2c5671b0d026e2e2845a8133026c04c81f69b73171c1374db38a4a2b4a6d6c2cb1f5a36ae0f383209b4f003400b80ce9b4b10546e346d386661b4a65ac13d0a5a1b5c65a4bfd8cde0df45fe47d38dba1f4a6cec5110302203a6cbc15d0c4a353e19c8d4e8da71b4c6cb4a0f827604fc5074d9783f604f40ab47f39a66073c09e8fe08ecf28bc3b387f30c85266e36b899a98df16346374d598b0a16aa347c521027a080c03a85511ab21f1c0e7868e9a1f147c6874d958aca15ac2f847bb8a8e2f7433987ba82af056c31381569b270cd4543416786420c7c0b3824c835314b40d44d8f88361352690c6d31a41362631290a69a4308046904d878ada17c24cdc207027e147c4cd4d838b7a17426bec1891aef0b2c1b54d6f8442089418f4d218722348265ac1fb200e1f243e387270cea32d40ba4d218a4e1f4e69090068f771eec3e94d698b0a16a26b0c5bd0ba5356e0178f6107cd27262f589c8859f0b3c1b54d598a4204f42a88d559ffe05ca6a7c13f02ad350e021814e9a7300c429f44d189a213340b48406963f0f241e284cc8bc7178c58f4d33840e04f48008fd69a5f167c52c4d258dae148c2a74d218f921f1c3fa87d50c861aa47ce416589a6059426647a197ba1e845f84d058a0e079c26a472f840e056c682468f8cea1f620d4c68f0e5e06a268bd0690d2131b619d8c6c9a1f0e143bf4d0d871627e2685c523040e2d820d6c13d0359342629a901a82af055c3214d078dba155a682d0010aa1340e1658f5496f705ac1924b61a0d22d8251ac1610971) (q (ReplayFast.packedGroup 6 0xea434486a10a0a326c04e82890462346c3a0835304ee1dbc0048495072a36a46a38195025a0c040aa45059b6a33ac3198d3105c600ec2bd86c503d609f423382330b962e2c3a18da9198e1c3c85b84e70a0a27cc68d471f971e346a319d0d11b520f2c03b857b074a037c6638991095e27d46ae454b8a9618ca238c60b05b1072e21d867303062f7434187bd03961e8c23844cb8996102a082c4ab02091c7610781be8e2727f44ea41058af6256a07fc0ff03960412386c39f02b61cc237cc1e706d512d680384b50f5a1f1a37ac50d08761a0a361c20901b61c4c4ce4683a00e4184278467f883611fa167c67f059d199e21585a88c1f1bac2f1c2131ef50b9637590988493092c124856305c916de37588f68b673f0c80244a98dd6421a04fc18b1a1214d40df809f0381127619e8cbe88bb0d043188668886b1b847c787fa8807183c18443c1908220fc01342c7824a0b1a1ccc5c108b9096e12d8c6882df05bc2f1430b95ba167c56d43038b9e0b7e2b185a8858715a42d442ad8ade173a12ec56d0b9d090e7db82a28457088c7dc421d970a32b465f42198c620c82001d057037500066a8810f055a0c0c16d810f04ea087466f809704320e941d3800106a6349c86780771aea0b7c01983c101be182465d82d9033e04840088019045637e439d874318921bbc387805b016e35ac1218d7880030e9c1d280011a4e433c6ba83c1043a337c03b803305be0c0c16d810f04ea025c10c822b0e761d0c3a5825d0006090437c811d131d000e1d283a71515000618182db021e09d410e8cdf012e000c1618d3d060e08b42ac80008587000c087821d19be0b0c019828f19090b0e18182db021e09d410e8cdf074e0e8c11989fb0155000e18182db021e09d410e8cdf012e1cec3ad8003061634f2001c307092a000c161430b8e760c2c3a58303021e09d410e8b6506020272185c73b0eb60c0c16d80970abe16cc2db82c506160e8c1d28a9f185a0e6455586e320f90c0e10e8cdf074a33541818d5105c629da181ccd5021e35441a982ad850a344a10ec3a907460a3415681150e12349c7c38cbb1aa2078c0f58c850376067c0f283530476344a0f2c3a513bd05be1d58982828f08141048934823f288c600852717fd028e10d808d0ddd0166051805919de0a3402c823719dd028e20180a31b0205bc02c8cef086a32940478463023e0c0c667411f893a0eec08f82db00b233bc17c8d351aca08740cf81470e3a1c7c377870d03ca02f462d8275007d127602c8cef06062e0c66784af1b5d10d602c8f6d19dd05be02c8cef0146360401a8f6d194901360268f4680b313b402c8c5b02de423c6c0416f80b2316c6528033095215ec11787430f0a05bc4ca840396d6368a0b7cb831b5e12bc0b78db7086a196c27143bf8d061f3a02cc05903cb152c2a6805500ae079202ccca500b22dac6d184631b02028e4e08db680b3329436181ed077e368c0518d1d011a100c6c08b831b5e0f0402c811f024a127466743bf994a0efc04784031b02016408f8666893b127469a4059806612a410b854d0df21bd43a1870d07ce02ec07c8059084e122a333cca5199e05bc0258f44880712a42bd8667081a152c2a68415082201642018d908953359413e84ed1949047e090811f1a6a12a46d74b618dae2d825c3c57907ce410c21147f78a162e1c83087f68bff420c0c48fa10bfe06fa84cc3431ef517b61d485ed0da1424e10780c7038106ae10081aa88071624201418f85063d520c6c18f031942466b18d53096232da844c67d2096141220cc41907ad421e1a088f6a0e719f42ba84530a0928963028607144941c60c8868506d526be31784d7135d412e1e3904a831b0634013401f803e15d2837c1ef09a941a60f48506a0cb19e42835029832240a233ec67d0d0215d282ec0130046053a3afc00f0ebd416e2a38541181d090e07c8242a09717042ba45b9851a0a3c63540958a8e150c04a85b908a141262b185d296d300640a7409f813e010c5b4444b8a8e150c22543e98a8e15141f4444b811e112a822c5430a8a048424d503f80ae0faa163c601058d172e25585caa06f00ac03c503199ce419425d4495860e08ac000873b0abe125275ec61113913ade1d386310da116560368594819700440654dd79d6e3af42098dd68b2b165420350278ac616b2811c46708bd1a2e30286030da1145633685150d1535260a4814b01dd26ee10483711375351e6a48d4703ed38563728e148c5718b43158574a04317342ba4ff58dd60d0c47b4ce982ba33a27bacff51ee91fee370909c8f4f1b7419b87fb0f4d190622a847e8bf31b6c84e87c90f961fd43ef86410d5e17e200fc01f08b9405e28e8290a01718bc2694ffd8b221b427fccb250b4d3f3e2cf8a849f7308841514f9f9f3e0a8a61ac59f0bc230d48514bb3976617427d6c607094130d661a85f89ec307a40df4e4783c207a40638c2b1c8e052c0734f2f8b7e174273ec6df1c2b08347dc48058dc620141d6442d8af612bc090842c8ca3158c2df86510b5137e610b805507b30f641154dc1850a2c526c3c4b1095e38fa6b4c37513bd35564768c2b0a7931861e28c6095432a844f18373156128fe4f08ac306fe2a7a4dcc375147d1ece28587b285ef1b6c4dc414d85ee0532679c33319e5342633c8d08997f18ec65f4cad8b2a) (ReplayFast.packedGroup 6 0x23d447e88290f6615042858673200a110c47d40d391520f141e485e511662d940698919124e248c45e88350f6615040c180d90416247c1a483090fa22364386884681a717944598b6512520e7445487330a8619cc0698909117641f2069c1830ce6150c5b28929073a22a41e283c70a1a153c3e887cd10421ce42ec85e108fe22d440e80d30f66082c456870d107920863128627115a20344104733922a248445c882f0a3a178439945e588da12220e5ccf31166242c48381cb0a07177c2f288bc839724a40e589151242248c28e85029217151c494839d11520f141e488f91202240c47a88fd0f66142c33988fb0886334a483ccf31166151c494839d11520f141e48b8b120e23e4480890311ea23f43d9820d0a1619cc47d855308870c243e284431195241e5c58cf3116624a448381cb1242248c3ddc20d1f69072e3dd850d03951eee1ce88a912121eec48b49078d56177c4938923041a060c37a48b392520e744548907121a243c48585410f66142c33988cd0a9e189c3e687390bc222cc4c28b8a99e712042718cf28f4f08343d34d1b9ffe154a42cc0db01b221645b2884c986b1b6c61a4c5b83f6080c40b4909878a0f24312862718b523361e283c9119a0c244844821878a0f244104d13923e3e4445648b785562202456c3c5079222b418488b6943b07741b649c7878a0f24449830910f124ae7b287c68db31b9436c892a932b0e2c7ee41258c02049248dc0ed08fd22ee2ef85e1121a2d9445d481381b6036440948558162271a3f5c0250036008400a83c08f8710ec3e1474d8af626520f6c1ed0da113961e183c909ca287425684b11e3913961e183c7079239a47378e711ce613942558854863f0c9c3f582c98c620c7a092c12506a60b243a68f9681230ba40484855922a300450a8855123533ae78e84ad1cd12f5e5eb8ceb1e32119471a4d078dae3672677ccef19e704642ab4cef9f7e155a675c46108ce38f22abc5570786159c1e28ceb0b56269237cc2cb063e0c7435f86f899d7155c4424cdf8af608ba47ac5e10bbe204e4588b6511e91c0e381807a8aaf228c44d8b830dc2337c7b787fb0aae220410382ab1025337e1e283c3086e16647e145838b063e7266ac2751705333e1cf83a11159331e2f08fb49977079c0a98c2a994b0f1c1e4906499370364642c20b020131a62f0843e90870c641274733841610fa0fec1fd121a239442189170a8e036c1ce817f18d21ccc8314c69878a0f240ad815d18b72354184891c905b23ec3868309119520864108309105931260ee8f7a925f1da484a4929989224a4370892e98931b6c36e8926985b08441dc4b8b9716220260ac85106122172600c3c707922d2a5dbc5df1f692e2e1528b838ada174a42ac8550a5a149c48b485590b6147c431407f90b601fc42a4b1f89ae18bc58f4b7b8f961c5c82f4b658bde0f141e380f708fd2d460f381df037d2c6e1e283c91462103c79384af1cd928c679984af1ced288e77d84151bcd28761e183c91e623c842578e7280ff20dc206801b0786005440b807f00ea28745118df7095e3742511c4ad0956373250ec3c30792373c6fd84b11be528560c5906a922324444b9469f878a0f1c06c80db0d3d24461e283c902b6057448849f586ea3f724f9c0f71e9d086616582189223233c18489108d3f241c7a788b48d331a7c34c86d093ab11d44d141ab82fe14941bd80b503551a461ba869093831434292851d146126e637384db0cd126464c88e09006a3a4a4c8c033007638ca4c7c46708c6367a4c1c5230a3a2bd249ac33506562a32420c5bd0b7e1b42239c0e50bca11ca41fc51f15bd1ffe19c8a788c6715ec31947cf95822ab41ba8b0e8f7b147c5b047ad960a2bc44bd89cd13d91e8e37386688e9728743a58a1507162eda3a5c37313711c7e09b8f508e133a5474e84af1c91129e30384a68d731b1c35c86688df718442ba463380761bec1e9445d8dd611722e5cb0b06722a12282c62f0c760d2a279c5770b022d4226fc60720951256292843e880f16a477c43958dc23dd21a4c20b1a0d0bf6526893b00ea2582160c63b16f5099620a826508bd0a2617f82f91ea9098623a8594847711d47a3800d001e1ffc20342318a420a420fac15b069233ca0f8c1fd20fd07961978cca825b15ac30f411d823a34c40968001074a0e9c30482d900223d0a08ec11d19d604b40008f95023a0a34675411d9aba04b400081f104ea07d468d81e50462331c01b8f391936023408e8559058107961188db503c635740fa8d1b06a607ac66381bf03460792118c12d200600020fac28503e102f604781a508ca02f20f8c1f11aba07d41d28c1483eb09dc0f8d03b1a35055607c82b4825b07d469881f1198e0554053812d0476346c0f181eb1aba06ec0cf835303c907d6384812c83e304b47b38155025a08ec68d8d5d04f6137c6988353012e07c41d281f503c607ac1d382fd1a8e0c1c1468b1a82ab04b47b68c9a825b33ac3198d31007615ec6ae812d0a0a1c7c08ec2e304fa08cc39d875b0e9602341a9826100123e5c2af8da91b320b2430384f3023a129a096c12d19d618cc6988d5d05c600ec2bd83cb012e07c40fa81e303d60ea464d809d0512346c1a98277001212546d48d470c0e0c0430f412d99d618cc6988d5d05c600ec2bd83cb012e07c40fa81e303d6))) (q (ReplayFast.packedGroup 6 0x332a010c0210111032666a886d04de0944044cb8b011207e441d40899136097444d888d1076091c43a88a30dc20eac5c58089002a03247eb8d3302b6057468940c981923fd4425424799aa091a18fc6e101d1091e44d82470112228c37080151076224c446815d027e03a2123c247110909be12888b6848f1034137848b16ca091c40d88a30dc200543fd820b0f961c5c18f810301b220f2123c40d048d0c7e10580751ec640d217cc4131dbd09be1288881055621b212ec88104a3005470a42479076221403a881a8433378c2078de883fb104420a8eec839718a4221405b841a0e2480840258d42175200ac0151075008644082ab1705005600a8327019215c4012856700420b5c0fe863100b62e2c0b3405b80b600860648021064e185c0e586d9002a222443e889b1156260c34841cb8192183c44040219f7e0082044cb1f019100862ab81cb0192135c00a832707920224010888110fa224c446889b1fc61fdc4258897142a2cc428489f51155008606483ab0dd62e2c01041ff83be3dea044c327019207fc5c588810b6e02220ffc32f10f1022600a81cb0192135c62d887d1036224c446889b10f221c4425854501b205fc290870d011107f643a832b10f1072e0e581f99036221443888a3040601d406c81030e2e1f2c3fd889a83972d945c5832f1116271c40d888507c601d436188a280ff105475f4015802a0cbc43c8015066a21d400a820501920c9c165821903ce18c46d683c907560f1c8148351063e225c455866d1136143c3fe886d071241b202dc33510e9005619380c9171622043758f7b0426016c00a881b01b221c202dc0c90dd600867bd81df1fda006a00ac3271716220401080c90dd623dc00a885b199e233c0ad889b07920f1c81488ab1a0e225a00dc631064500561938021019222043758b8b07920f1c814863f004a006c1e18567002a0f140a781cb05b63dec275853b03be139403f813d1cd639b432d8a31163615dc2bf821904a2393c02d85a316ce1f5c725874705f2395c123407f804a00540a7802107920f1c81488810a76139406486eb1ef6084c0fc8b8b10ce213442f886300fe205c67d84d70f921f1442e87b50e5612440ae84b90d5e18a43f48851047e1be20e5c327004215c430f4021819222043758b8b004215b433d8f7b03ba0db4142826e819322a41e080c906760972064c0c9109607fc0fe908305720f041cf88a90a061ccc0ff81fd0cf6072c6be88ca8a071b74313815b0ecd03260e580c911b600941e08015032a053c1cf820711521b740e583c5078e0f2481488f90a7204f44e684dd0612055c465425d97160f0406488a9064e0ccc19c88791fda0972275c4eb0a16148442f44eb90c6145c49043cf80621c0a1e0c1cb0fd501fe0128015029e01fa1cfc1cb120107f60fe889a863f3fb443e82cb063d0cc628f829083fb0f040fe425d90fa1be443a41fd819221f4454825d1156147c0fe87c90fea1f3436e83cf0a8e0f1c1e4902909d60e7c3138c8b06622e2c28187390cda225a275c3c9078e40a446888a90dba22ac12e851f03fa1f1c3ea8514879f072c48083cf039624121e7c8a904ba147c0fe888b16ca072c4588f911205097647c81cb915222340e58929124e0f241e380c911d240a412e86ff1246144c1e7425d83960f2412e891f124e24a444683c7019223a481489230a2622a41e7c54f0f921fd41e283c90612236431388470666190a12ec1cb124e22a43c9884683ff032443e41cb84ba072c28480c91b820f3c29c904d11ca17142f085df03fd0f3e1e283c7079240a465288e503d217142ec85df08fe23720ffc8dd16ca22ba0e5c25d111a15b41e78dc10ba60a3c0ff8513039613aa0ffc88d209a300442f852b1e463e8c0ee81ff110222a42b883c3078e1874570858511a20cc434fcee11c45072e1e78dc11e463e8c0ee81ff1102413444688a90a2612440e541ff95c20ee20e5c3c50792072c45d891d10c60c240ff88d50662332a0e5c2910b8a0cc40e543cf98020324470888d0a2603242b880250ada0f141e485d3051e0a3413a84eb09220f3c46f830905b113ae1e183c707923cb478f84631c7d0f3e446851311521b6c06483c3078e1244409839f0c4e13ac7678f1b1e163a6c4c883cf001113ae2a184eb087623745b2869f115d204e1e283c911be0c24462469f8bc241f2348c6911eee3faa1e0c3c507920c2426e8cee83fb1b742a740d39c4e118471440c984ba07f406480d3180214241e48b3111520d44444889b1f961b7415581ab10d907f606983c91662212a064c0d318021424652817907922cc41ce88a90192218c40b86dd0416401c3e88859106e15041e283c9174e1c3460a40c98042034c00a8ca502f20e74454802500361a7c064890110521b741008fd710261f441e08541078a0f245d3882c819324a401283c901a62cc400a814f0d3e30042848ca503d607a40ee86790a920d4445483c5078e032444086e91ef60c9c7df85571f8211fc36881fd0c462d547eb47338ae218720fec831016207f2064c3730d3e0084069801507922cc4064881b07860f240588e2a8d3f034c6008509194a07a40bc839d1152245c415869f0dba244440741f18db607c22f2c2051fb5110e2488a348397177c2f088cd16ca22b2069c929073a22a41e283c90396034c47c89011206) (q (ReplayFast.packedGroup 6 0x7243ce87170fbe07540fa894515f63e4453582a514aa02cc02f8101087e17d423581d100a6035401485dd0bb615dc20a84ef033a1c043c0807b18c60f4a0fac2a915f63e2c53541d585ca30b419386a30d5219cc553908305720c3c54a84a915fa25d41038d4f15d507263b6872b03aa07241a88aa70cf64134129835f0d461aac14c8a6b1f4e0aa452a8afb03ea25121afc76d03aa0d445538189039e05643dc850d04220e8c278843b15c6153429981f7128a03dc2b8435185ca060c339856f128a0aac1548a5506be29aa172c2110dd22a041a882e512ea2a5457e8af90aeb1b740a1457381ea009a2b7c21101f2027c57b856f01662954152857195f62034535456f8416040438b87cb12262bea2b6c50b15d50d7e1bb835e8ad33fac3e8877d1ed60cd44ba4567852e1f443be86e513763f741488aa707020cbc8418a8105962a522abc3871fb91256100849487b3085c1ec453f8a4610fa29dc78f0b0514662c68ffc8a2b19e42a48fb32095005600a86fa8a07005484444eb802a4082272c01520e5132e00a867c831b00540c64003802a000a062c0150189124600a9056891700547234443802a18aa21ec0151a910f8e00a902c8793005475e43c7802a27221cfc01513a1039e00a80e686cf00545b6435b802a3e221acc0151f09071600a81c486af0054599430d802a2e42013c015004d0b0e00a857483db07ac0f642418402090215fc5190f850aee01d8cde852f1b947b742958b22132a12bc5790d49051e10681468477105c11d40ef802a0a4c11580ee84831b5c68b421f8dae342a10ac1fb0bf5055636e87f281c3104c29f40cf87261a4a011c3391929007e070815506ce033c156822b074208941108215078a031c00f8d0910fe227c43b88950bc21b8c16080230a8619cc4488295114d008e067822500460884009863105920c9419f8cba842b03841158293055e033c0aa80c701c2095c115887f113e17844028329042a21ca070c15501f20d9c12b822b044a087c1108223113e038414b82551d423aac73d8241057621cc22182c3114e3ad42bc859f171204646ea429782aa0aac43440e182aa0aac1b3822b01c2095443440e1819e0ab4374887706a2095c011801310e6054c07042958c4a41f212bc2570789007e00a82ad019e15cc2b785691e7a007c12ec5352125095e0678155018e0ab411182ab044a3c8c115889f10f621fc2f0836f10e6085466582051071085606782ad044a088419386a107c63bc418e41f581661c6a0aac89f10320f1c06782ad0422027c1158895110e203444c414399060ccc12e87c881c3089410f82231d56050c73d40cf9132085428185670a8213ac155815501c2033c1128223055a3c8c11583a111ce2194419835706a60de406c88c1088624b40fa8844842b1b8411585e10a06159c27583ab01c210fc12b821510ae069482042578a06159c11585e1087e1494424415582aa1394070822504460ab479188e310c2234c477837904ae22fa0aac4e501c2089411182ad1e4621240aa88e711ae23c41bc88c104af0cf41cf41558a061394070822504460ab4791829502aa095c1e4415584560a4c0aa42958a060384067822504460ab479182ab10ee089411082c110321b8411583a101b221ec448883906ae2e9a070c50309222264070884f052a231c1e188c8852b089411182ad1e46230c427817f0556207c46b86e11f4a2322070c22504460ab4791887b045603842f0889e81c3089411082951d460aec067835b06b208ac28188990ace15041d080e1052e0a6c29d87590eae076c18686b2852f140c44c85670456036410a8257102a125441942578556122a10ac8eb0556209a070c22504420a5475182bf019e08ac12b88990a060a5c06c80e10442087c73c8275042a0a3c2ab8e1100660f0c408843c852f40343b9829a852b033c115850311320a5c14a822b0ace0e84424889f02fe14540ad88388acf0834105820110a60aac40a453b8dca1b7437088f1125a110c4604491845614ec24888ef10c22fd44924557841a155c11544918a7612422abc8650a9f178480a448b8456122c4294491892221fa29dc22504420b042818223055a3c8c11583a1055621ec4248899113e224441c881902fe1b8406c8ba6873f0ab4112821f073e0c1228bc2010aa9140e28188688a2b1b842a086fd209d140e067822b04aa0d9a067c4eb019e08ac4348899113e0aac2f086e110323e34395904e89d708ac272885311de122e10088f1091623aa272c36709ca0dcc432822b0bc21eec43044e59132124642483c3110d122e2f08494878f08ac14982b4819f033c1b3c22504460ab4791887a819f21241bd82750446033c44380b51c25050e1738e50801318040a180088457226443783c701d608ac2ec82a9054e227c434887f06ce083443d83712029110e7fa8225043e0d0c82e830487c7185c3f043c790de0f1c24443c9904a208c1b9881486cf0894111836706d207a4360822a878f03dc2f7822a878b15bc2e943c38a4a3f721e0c6d50d190e7e616905c873708941118f2286d717a41514351867a23da137c6bf0d6e31241b5425d8c4e323a128c5ef0135091e32586570da107e62c085790b4503260f08f608113141c28086790a7900860108deb08263c12010c411081e37c200ac0210192228c00a88bb0736) (ReplayFast.packedGroup 6 0x20d66aa8fd0906718bc3d1483194463b922a5c54b03ed09061bf82408dbf1b7c59a482f888620b634a81f68d0f062c34340c582d20312415c4ed0c3920a633c81f68dbf34345a440278292052c013468783d607b40c48686875b1b7c1d64827847e092c1eac09707a920961608cad0611208e706827b1d01208613e82771c35207e0f380a506ad205613a903b102920761c4897e8bab148c2ea481b8c9a03b212dceb31c5e09e4747409d84b6027240cceb11032386413b8e0a903309ec13e8e7e902f3b64710827b1d59205666e8c8104f23442409c01d134503b62a680ec902325e455e832f152d053e016814e901b201428d8ad8900b20144f2851d13cd20162908db28a372bfc28d89ea8fef13b430c45d58a5e27aa2b5c56b0ba9165e31b85968deb18dc37a418595ba25bc548818515b11fce1d280fc8fd7159430c47e99562385456547c39612404c56147bd95b2404c559433792ca25ac19b897c8f772a244bf8339161d1e3e4b78ad915ba01ec559477980de12423b9c9ff065e0cec5cc4177950e26640bb8b748ecf1acc1904759929601d4567442d82e210b238fc71f1ea91d5e2a685d0818b030406246878a9a1a1a39cc9f70ba11cce49f832b12651c7626184e08e33081c3e940998bf602640c94713841e06f2385c4ff09411c0e35981f68dfb1bf46e284151c751c0637384868dff24cc197893e849f0f5412746fd9c6238e42098dc28df72f2c5df850d1799152e2a5863705851bd61fc85968db3081c3de4693971a1a4c5ec46d59342371a368cc1d1842149c51b46c39482147c51d46b38c7218d416146a98a2a0052352cb4d18f51a8e326865903ed1a662e182c28ccb3a5472484b11d3d194e329866503ed1a4e19989b68d2304c46c146739e2212c4731407f9bae19cc03f8dd88ce7103c2088ddc804300843398efc8d1b390c6d28e348d1718f42a6443d803e07a40f081bb087a411a342c59310851a0e0b88e628a7315341614089811214e233ecc19070e0e244f846739e0e10546f6466d88860d6a328c69b09d904ae09580268bf7044408380fc82c7257416981630bf5193e18684d48c57110c098835a8c530294013460b93fa26b43894601978e0cbc5cd45fb80360c8c2c385a68bdb1c2c22645e988720b522c8c2e705da3b1a229c4530d0241a423f419185960642077c57b19b101a607782a280cb01a403280fc8ae300740a9456f84223fca2b6c12d0ba115a631784d70cd1159e5cf8dd280cf42f430c405980b2019a28cc0590a31091e02c82468a9b0164420454980b21a62299c0590c9d11c602c84708a2b01642f644f180b23fe204cc059013113b602c868a89b30164328448780b23ada21dc059164910e602c860a87bb0164845405d80b201721eac0591f650d6e02c835a87a70164671402d80b200b20fbc0590da103f602c81f681c715942d5405981fa038c02c436f805e13621afc42f0b5d0d5600e827086a31874187c5650b510b967f7824e84df046462b425192da0cd455842098b1616aa004c353001100e62bb803907a907fe0068b6881fb03f456c854901fa2b4c2858ad683eb081c19c8c3883ab15ac2e940fd83aa2dac07e41d58a9a120c230846503aa13b464441d5884e2dac07e846507ba2dac07e8465050213b464f40fd81fa35cc23384ed19250436006810c8393148c14841bf8c5228d20c8c33d04de36ac19086b503fd060e0078b2c81db184c16140db82560bec0a940d596be0b62061c52510a9019e035806680bf1694161405383221a146bb402980be014c0148ab915f21b9410680d515ee03b457180c3128a2b5428690070f8a1ee45ee8aa703121c72061c0d515ee00a455c8af90186295406d8aa706e215b47ee40db81da2b8c06d8af900522ae40618a550dca017c029867b0386029c82f871912ea1c5c1c0877915023dac6be81c881db2b542a680d515ee2be40618a5500be014c0148ab90a1a060c4a2820f01da3f741b88b5121162a9a0c1c0291572030c52a856712e90356684818b00522ae457c86e500be014c44881c30e3a06fc053894503c625d46048ac901aa1b9c5128617209617041aa8515038a16941fa85eb0b2d03564ba80d515f1030e02f805300522ae47e881c3128a029c1048ad5018629ac57c86e5179e1c5c3e590070a3a2baa061caf915f6017c02981c315aa030c0148ab903062bdc2a48d090cf209444ba81d5202e2baa0eac33b065e2bf454a86e71d6d060e0148ab900be014c7e8894503862b543728f7f154e0824053850d030619cc14884e90dea1a0c571843901ee17bc4ba847f091a05c420d8e7280bf075402f8a6a83ab00a455c8af9041a14246348afa80bf07540148ab915f2142402f8f7f154e0a9c4a28bbd06de2a0430b897506762bf20eac02915722be4106850915f615543e8877d00a629548068371154e062415b81151855017e014805f157107261978a9481ab2bf403dc33b1cf9017e69c8af880a72be48298b3115ee00a455c80530c2e2a04575850b0ad1014e57e80291572414c5988af712ea0cec2438ad48053014c57b8af900522b52029c21103162cc429a9054805300a410389748053143401487c90aaa2bea014c2e5185a0c9c39380290dba2bf41a08975152a2bac0ad8c6280531da4393850d05ca30b4193888f200e1f143e387cb0f72))))) (q (q (q (ReplayFast.packedGroup 6 0x19aa15ec0bb113e02ec15e44d19eaa16440ab8a8e862325b41038acf0dba29ec3d38447156232bc2c88c2d0d910af653d8acf057a2b2418886210dd22ac4266c3811db10c4608e861d0aca180c30384ed09a211e426642bd92da2b2c10386dd1b2e2b1a127c0bb217a18720b2c2bd1d8e3cfc72d88f7195d02ee46680bb02ca18fc11b8de51d0e3be44b68acb159a081c03c82450dd61fa2122cea514f6228c7cd86b90cd2121c3178a8f15922e54188824f0ed600643948ba10b2205d203cc02f03f201542c087d70fb61d1c3828245086a01e205dc1650c7e08dc3f288cd1dee37947438ef905fa105401783e7170e03e477187431dd208ec330870f1dde3884047846501751f960b288cd0cd708dc2facde51d0e3be420a8ee30cc23d6c710429589da187a0e5c2a90439059608e816504a2293453d896d06562a3c22e81638b3229ec6ac80e30b562b341e9858b0cd60b243f281630cf62b420b2c5f5046e05945228a8312ca06fe49e80751ba601d454286e1181209f46f741658bea007c11b81650d723e6c460880312f224cc4bd816184163e6c35c87fb0f921f1c3e587b50faa1f7c1e0897f0f461c04311862f088625cc4b38975204a06fc0b09031039625c424783e1052a25da1e0c38f0782267a401cf9b0d7233f419a832b1196234c3ee87338dd6117433487330c5e01d446182ed1ba51f76561838f119d05962fa823702ca0bf444441658bea200c4bc893312e6082c324811d1ab2038c2d5897b07a6187c2c585890ff619ec33c81630f8a25a44bb816505921db41bb87dd1ed226a2444cdd305d237ba401c237023a356407185ab07a6187c2c5867b02c6272c16480750e6517d64688a4515062594542820719ce1f2c3e887df0efa17d435c8f9b07622a24380899314fe30b444489da87632a1440183b114be0aa453c45f5950a16642fa48d1919a1ae47cd88c111a225e446a897f0e02259c4b9832912d630b44a980870a42050473948d592f60e3c067901312a616dc4b548d19f361ae419a832b1196234c468838f0c1e2b0a469c32b0e0224d45498c2d11122772465c8cb157923461958335040e233c22e82a91532331c53048cf957e2b0c67387c71f6a1f541e0c6ab07811f961c783c10fca17d2466c11d0c9219546ac889b03ed232e22e8a969193296c5268d2f0b5e3be23acc3390eb1227e44f8ace918f16242d548c592da0cac54748c3865601d454e8a97152a1b5c0ae86a49183222c3758487148a22fe4b0832b148d22f6099836c917704bc16b488b9116291245cc2130772175a45bc5230b8922ce6e38def04f6376a366c3190d9a407c0fb86951fed0bde7ed83b305ee3092457c8af17560dfc5f04243848604641d482b48487046412182b690cb0ef443282b490bb22dc30a87f88487090c1a6834f10ba185408c801f116e0ad242ec2430ff11c9678a83ed1d510b9e7688e7305ce3a7a384ce691ce212ac73946738ce63c02121c119003e0ad412185cd110d090e12187fe867f1c2442c424382320ad41428085083e0cfc39280f713e611dc1de82428e131c245c98cea8fe322cc42e87f117a122de1b38619116b173445548b3969e217243dc4d71709163643d858d105d22c62e6882e915b3b2c78e8f19024a3ae2343c6870375068e4568e370346380a457ca17143d22b60d2819f1cd522ae34d86950e0509fe05a827e88a7079c22940a18b820282454cab71c2a2bba425ca8714ea0ccc4b2440388061372097c12f1095229e016815291471b2c35e866890fb259c194896a8d3f3b8434f887d08c2387a44fca7b067225b244dc54d0d2a17423f9c133025e1fcc1694899950e3f3c53d430b86162b1244bc32b1535225652d8c7512c1224e308801f078e20ba414c6e9105122466ca84ec911f3de437486950875223633d86e903ed222e63b8960824707e42bc81228fff04b42e74337866e1ffc19d8d928fff1ffc5604889810e2732127c487049d221e3088367105d221615585d291030e9c318854c90ff215c2eb487d9dc2387201bc03b006d1dd635587748e070e9c381487b8c2213aa43cce41033e39ca43bc5350385136626c85d290eb2a8c559837515bd21c62b185aa806f00cc01b8e0290df2d1c4c48b2f00f62d0a436c375155121a65338ab315b625bc0f28a908a93083c0e181bb03d615243434867956e2bd41c589e6894b12941824865803e218e825886193e6122242fcf0117263a32417c6e7105d21765098a3906ea286242dc5e11b79206e32c881a90b33c845c98e9e90af1a6c42ac54d0ba520f631d85488bcf00447dd45bd8b7a179c74b84651c0d179e23084631c1916f67048e9308ce3a6a229c1df0375079610281e48007007c00140d58c12035214ac5e708a501ae035829487ab08fc1ea43bf80620efa0f2c5e103c913662de84d88a5f20f42978a3290a72af43b3ca83066a25e218ec76704420c72428c563002e0932427cabd160e0cec4bc425184a229ea3d8cfaf0a0d0f8e6b783e28d271ec4349484d972e26f41978bba909704cc07e40e7803e039a424c9e315a20e2c5584847908e28fc1c58373155d211e4f88d6913c114be295852f183d21164e78e631d1a0b9c76448439e6a3a7c7948cc31bf9210610389b29077148c41d483da11a047c28f8521145520ee36b8f831a4920de36b892b200d) (q (ReplayFast.packedGroup 6 0x1cc05d8ef90b3a166c20686e100460b6c743822d0e761bc40c984171dd210a41f7419381e6295c52c893b0ff61f243da8961017610dc1f08ce909120fcc52a40d194ae258452d807b149502ee05d80d082e3107443040f381e600a401140bb823a02ec01140f381e63e540dc81f482831acc19140f383720344011819302c2050408e881903561d74006800f00921a440b8896d086e202c24085d712de2754079883d17ad0506011819302c206e4068814103571a346fa88b3045209ec20a8eb882830adc011819302c206e440c875d001a01240b8897b12fa25e44b686db101606444b485d712de06ac0a04171902e05c445942299c863c4c13d8ec2837f421440c41938326008c58a86911172016a0c9c2b1056e03440dc81bf03ea064c1dc81e103f32c546b082a283271d7402482b103720f942e888b306d603dc21e819302e31b54341817104f6394a0facb151031072e05a80b3126d06fe6f28ef91c423a9477181bf05260ac445c82ae837f1bdc3318749016630c20dcc115056e175c61680cc832725f44bc893312a625c41a480af16f5063e2f780f70545058614e8161055e0644136885104d5058e1dc81dd1f45058614e824880cb005c0c9806482af059c7a541118b861bac7bd8881143a11c205dc6490caa185c3ab405b856e0abc08582a28053185c2eb4023805225840148a5902ae016c0148895017610346f281111df20f9c52d8a4514ae1cec378816114aa1c8477480231906105c52387c91dc63d443d78fd90c66123c09f84b282c3081c36d8d9714a5055e02d8029112a02ec206859914b6291452b8207080e3f242c48ea51dd2008c322853a82ab30b415b4111846e3a1a074c1d50c39034616f85d28053016c014833701a221cc42585d70dd230b44ed80e906f63dec53b81dd042619ec7d182b1053e09a438140e9866e30b44ed896514fe021c09e8e6281a3016c014833701a21ce46168953071a08dc07482ed1d19034602d8029066e0ce40688c2d13de0e3409d80e9810e398a068c11106721eec1c786d915e500a602d80d100522a1c541896500f629e2014c0d1046e016c0748029161625ec55f86dd07020eb40ab87770eca1fd40b0842905e22bec15c8f5480530344074802918e625aa014c05b01a203a40aa86e1046e18840ab81611cb6063c0144161846e3d5c7434029840e1b8472d84470052021a0abc2071d0e3d5c0ab807b151905566398ac081d3133455e40d180b6058c06889650e7230b44ed8a7f027a0582068c0d10e7230b44a9838d1db103460688b0b01d230b44f6838d02aa2bc2074cb0b040e2c341c78d210fa627b4284850f0c36289458040d1837e047407486e9037218ec10e8cbf170a0a8406881f6837330b40dc8161027607d44f441b98dc22bf44f7815d037103a611b8e870dc227dc364831d0b22056407441bf846e3a1c39c8c2d037e3cfc7ac41bf8b2205820dccd3315e5058e54189790e7230b44f5813b02c3021c72d4141985a254a088cb07067225e203cc07912fa0cb44b340798672225a02dc0bb081a18fc0df86b91f3608dc02d88c11df2379474383e7170e1cf477486f303f23a94594845d0e02058c525405b837e3e6c35c80bb02222a0c542807900b6259445186b90dd613b40a08a89185a29fc4ed8087216627320a0c141072616dc4ed4141840e2d8428f8a7e80f308dc31f840d1df23794743836f00f215fc7528ee902c22ca2088c1bf046e3e6c35c811103721c0410b8c2d010e072c4b98953071a050473141cb8e02085c61680870656159c50782e91cc506e608881b910a6072c4b583812025072e19a8ac3071e072a0dcc1bf11461ae43758294822308dc743856d04520adc76c827d07020e341bb82ef1c42278454f8e5b022206e42ff4229985a021c7ac405b932629e4380805b1511085e49a887c83971b6455b41bf8176169432a811d0c921d5c2a6801f0029059614f8db882c7295c5228a5d1a1e294a0b0c23708ba0abc14e82b7022a206205dc0bb057a02ec5228161111622fc466845c82c3379452688cd1df210541eb8ee2817702ec11b816102c629ea0b0c0bb046e05840b1c1cb0b5e17d20b0c89f159e25b45658e870dba081c1888ac92102134205dc16302ca02ec11b88cd0d723e6c0b08a8312ca14245428cd30f961f443ef877d037e0ec454487010c1e264a0b0c16502c6233411b80bb045225e44bd8509042e25ac41c81610c1e24ca114c3350656232c7cd86b90452183c35087328453081c19a89350e021f7210bc3811fb9058e0b28251042e058c22e4217918a29ea0b1c16504a229ec4b6832b151e0e8c0b14165846e059446685f482cb08dc74382170c7e02ec284801f14f6220c4b68acb0452081c1488ab10dd6233477c824508ba19a40fc8581151e110c3eb85b102ca158205dc0bb049e0af644a88c8849f02ec15e824f0397072c5438a8312ca226454286dd040e31ec65087c90d5e30f20e5c3370bc60f044be897912f60cb42cf85f912ce072c49943c1866e0e8c19c85cb112e2c1c31d8cbf170a1c7c7aa820718de257467387c70f961f543ef83c1111a1eea2f1c3370bc625f44bc897b12ea167c2fc8c3512660aa44b145e3866e0ce42e58b0715fa081c370815d19ce1f1c3e587d50fbe0f043dd86e9185a27bc09d86a50bc61d62127c2bd049e) (ReplayFast.packedGroup 6 0x1a6c278430d82960c340db436f854a0c421b1c36306dd000e10880028a271b4436185210a5a309a287cf0308c63c2a21ecbd7087a2162114cbd704510fe6244843707f211e432884ea8a1b27640588a668287050c4a5450b8db617da0a1c6dd1266050c49f45078dba190a0d1c1a315b1140656d85e114cd13465848ac3161e01ec4bf44cd97ae2162259c755077a412c742847e89430ef440d87f887e71a5434d861507e5124e34d83ad912218721a3c3470759117633f8488888f07a40f081ba81fb0c5418b836503da03f221ec9e507222b7a21ac47f01e215ca218cfb50bc2298a20ec3c708390fe6191848c87eb0aac1a741a3834627aa1f7c9c10a3507c656c85c515b5068e4a38b0514da07c458340d190be068c5c988ac806f03441f780370ffe197c00f84830792058608e88b0806f0fbc068865f0c9a196432e8037064e1ffc21b801f051a0a3c2e686a10d2a184400a858d18c207b41fc83f50746078c000809d03821024160898f02c10fbe068861707cb197c32686590b9e04742a643479e1e39942578f0285833fc45b140d181a218842e682c1081a16bc01b801f091a0a9c15583471156407467a40d186020b042068037064e0fbc1f2840d0b5e04746fa83f7051e070c14284310c321bb43fb8f990bb203442f9874a886310342d7811d003e1a5430a869b09d614644d243ef8582103427142c185820fbc30e830f0c42173401b834f07460aac1528651091a407421b42c189c60fbc20d8ae1003e0b041a543f78d421fe2184c30906990fbe19383ef07ca1fa21f7c3ef006e007c1fb83a305560edc3fc86950c2a13ac21d832287ef1fe400f85cd07ee10a609888ab06990fbe1f784e2883b0ff42cb440989423eac40984fe880f17842ef8a6887df007c1f783a305560edc26e87f90b9a1a5430a8489078e152a1f7c3ef06990fde00f82850d2a185434d83b507e70f5427543ef88362b8400f82c185821372184c85d05690b0616083090c0e435c27585cd0b1e22aa1f2c2ab091906de0db81b301f90f8e0078570878312241fb847b08ea18a21dac32d05690ec621d85a886ab0d5428e850b17810d9607e836511750796547896d159a2ac40f28a64875b3a3c3198f02824b3b3475d8f1f024a3c6a1cbc3970a5a14ac56f439793e214a44f2438f877a10221c3cb770a1a2dc21c0c46508ce3bfa1b7cb79140e14945b84325864a2dcc2858b7486d72c244368abc86c70d8c28e852114090d8e504852b16e90d565e98bc2869308142f08cca867f062c280405d856a0174244411f8a5e047a196c18f09110c8e1918436864b14742898b7c86470fd424441af885e06ba188ca85150624f421a8a5e85e32bd41bf8aa4846738042318e6083473a7473f8e99024a3a0a0bbc1e71f8900de01b840d02ed061635f86c70d96152a0c1c7f305a900de01b817784860aac0424037848600dc0c1843102320e9c038801f051a0a3c13a8327076e0a941a0849309124314310861d15c21b342e688ab0c6a0c9423b815917ae0bc40bb4183867a090a01bc0371f5101760c78b2913e500de1218119086201c414783a3076a00dc02e81831f7a124c0d98ff503160e645eb8184806f0a9485483b707560e8c2198119083e10c400f828d051e09d418882db0686179c244846d0ff218543508695078e1a242e681c30a963eac19181a31cea19943848673006e15e4119873b0e821bc43b78725072e067c6c341a393ce0cb40d18f00865b3f8470584671d3d0c8e19f8ad286230d2c1db83a302320bf6244864d0ffe153444942f98a320b0a178c9cf1e023f6474642c98b920d8c1aa8470858f132c28342bd95b220fc5694295852a1b7a150cab315b22b7c4f28ad307163f9214fc94d016227e214ac29517b60e4c50d429587120e1c51e41cb8396293a136c295038108c606c8996843309b469d41fd846207f410c42959e761de2136ccdb05c6348a134c3891ff5094683885368397072c4f280af1285093e809896a84931bfc4a0416982d203d479b42458a4620da118cee705f23782116c6b31ca908a656c8adf13ca090455141f583de207a0dcc20b040224c20c9c66f107505865698ad9156608c44f24121859203fa03cc0791095040e03683e281ff085c4c940f39dc63f6474340d1942e22ba032c01900c902ee35085d6814704bc16a402987f601ba011c023005203cc06880bb01e6008c52b896114b2296c2a086e1014629342cf8c7b1df237fc3e28c6705fa06447a682a914922974521821d0bc2362452a40a381e6295c4b0820714b21b842a080230326319c0c88a4901463d341548a5d148608742f08a550c4a429c82c40a381e629644b08a57017624ec3fd87c90f8a1ed43cf81b9086e3e540c981f501e6295c52c893b0ff61f243da896118ce1f143cf81b9170a2954674879302ba1f2c38b87270666081c435802305b60584114859d091211b41228dd302e603fc0818ddb045a00cc09080d701461cea122c2db0ab61e443b18745058e0f9c74182fb0acd08a652b8a591f861fea0fac0f312c2064c63380230322295c52c893b0ff61f243da87c50f3e06e415884890bde27cc07b8f9e832722e40798a5912c2295c05d893b0ff61f243e287b50f3e064c7ca843703730f84674899d14aa0fcc528419381e6295c52c893b0ff61f243fa89611bca))) (q (ReplayFast.packedGroup 6 0x290c2f0832d0682291c0ad831f14ad0cb65268a5b0be62962191c3090cbe138a184c30905560c0432f80e886430aac1548311948629644b0885b14ad0c2618482ab05520f84188896114b2290c52b86e1040e12045278a5108e61474529431188360aac02182a9009220640079084861300f4155804b0746136421b42fd956625bc19a8a7c8243048419b42f985f22f0c10289be85f3083442042e78c5e193a172cc7d08ce352a05bc0330e7e02da16ec5af0b56161c373882c85a309d401142b39dea3bda08fc397023d0216042802283f300cc117402f805e1212033c65b085e019a07bc0f705920aca07bc2c905a21a6c34a848d022235847a181f7001a1a14158848901ee07e2168c2c90bad0b361fe84d285930174297424b8632092a128c4e31b1e13720a4caa915ca29b43d08afe81cf083c0e081490296039a0d0c1a11c0a21e20d0ce631c5a068478840b5816a04ec70041698836120c0b484e08473194c38e422d98ba168a114d08304a1039e07381b684432cfc5918b4716822d0c3d98b3c84330b244f741259dca3c0c76682dd024907c632b864b0a9a0d642b385eb0d2a091a0f6c3071515061634e869703d9044e1c381130ac2275a03fc67909fd0086010807f04f61bf20a8c18509a9028e09780a31b2a05420f3c6bf0d6a226a0dcc5d31ac241247a385c1001a41e20d1c68503f106361b88389155d05c620482c082a30b442f4411182a2044402e82b70c9a196400f83a30a9a221c15841638a9a0be20a8c05d02220adc326865907461d5a0a1c05d0bad04de1d1833d0d150446088805d056d04460a1805d05620e8c088834b09122c5442b8319031d0446088814300ba04dc158833d0c2a054417282230659054602e9048828701745d941378746223c333411180ba04441584113871a0ddc4ef41118836017400f904903aa218a076c57301e503464d389b480f318c419040698fd6435c163405d80ba034403483b7006e03b480183cb054a0a341478f430ff2003435085cd0386044419e8079028504463fc86a115c2007c30e81c50aca181c1268111101a05440f38c9882230b9c18840ed87460d0c17e406980ba03b400f806881db01743268659003e0ad42bc83a90c2e1282068c1b900b901e640281a280d30c241a7405d80ba01a418185a90d2a1a6c2c3851516420ec2034c05d00f2007c2d2806907461bac32480ec80d301e430b805d02e20ad202ec079051a0a1400f805d00d2400c7a183050022182427c85cd0d2a088406882b510ba0d9c15182d903d241ea068c163077208b416c406980ba01e414682850ff2173411087f90c2a007c161869b00d21374191811d0bce12241da83c702c630b445584711f7a0c12034c01f05861074244405d80ba0a3c03c80d104ea0a3408882a50c2e184c20b886480bb0a3c03c80d104ea0a141468111054a044c30b83a90ace0c1474290cb0c260b6c02e8219059a103400f804f086e07c4034806d031a1292089c6170b9e184c2df90cb077a007c29e811308a626bc2444111860a185c2e785bf1d0a432c20682b507463fd408885670a7a004409b8bb91e86203421e834681a301e430b85cf21960a3c14282fb200608e406883a31fea159c29e822881a301e430b85cf050a0bec80185bf21960ef430982db051a0a3c13a840d003e0ad41d4856700ba3d541b18faf01a10d8e7aa81128433107c43240798432007c1b790c50c420d8c2e683b9185a0a940ee861d038a1594303860902ce054403c880d1ded0d8e15a83a906de188434a869b0762431419b8219051a0a3c1cc81c306c6187430489cf1cb10d8e862833706c63bda1ccc2b507520a1400f900307f23f1c1da436f8432007c1b783a30dd61ffc2e68695002a110c21d87a286df007c3ff85cd0d36110c2bc4219803e0f2410c83a3054a18842e683b903be18740e2849309ba181c7c9421987920cdc1b78399051a0a3c14290c50c42187415a81c30c0e18247cc82191cb217bc57682c1084a1a7a1ccc28f2006021c1f190c50c3a18845128c2d07320cdc34f878e86df0dbc1e48337051e4314310861d056a0ea434d860709da17bc160842507810f2600f86570c961ffc2bc8695074607dc1e484888af3007c3ff82b50b9a1a543544171a19605c22b9cef71c42119c77145718ebe3d240a883988433182410c8650899b07d400d44a58386203426640d197ae0342089c5370a7a23b43a78113094908ce1198e5c8acf1fe42e786570c9615321f9c69f1d123f64772433b8676180219cc3390e31002613b8008844308841f9425d83160972288c3a31051033614780cc82570894095422384461a62265c0c71069044e26587b08133044c04c439b873613aa004c2e300110d561aa86fa85932c0c2888b0682cb0594164414183ea050219dc33b131914366638bb71625096e286882304b515861bc8a488aa312440e042d385aa22f4169432183ea0c8229dc27d0be209dc2308e1685930b240fb438793b629141bd8a7682670b5416981331f450c96192838716f11436410825a8a033cec778877903810f0634f8a7c830b1adc0c241f1803e0f0421b41b9884a00da0a1c1a30372050c28081f0837333f40dc41438aa2050c3e3879d08d602c42868cc713d914be1eb80368a37061c0524435803e105c21a848885a30e9416844f18d2a) (q (ReplayFast.packedGroup 6 0x131426180a3011202a467c848c81531b14350876081470614476406f8b16055a032c51115d9018e20a84f2801702a4039800a805b0e042874021872632d2001c2a90556084c1d1811502160084240802d00c6175c6b086e900ca01bc07e83090006143405a89d70176070a001c3a3055604640168d610bae1ba4051806500de084c08580fd022a0c2411b804f00c6081c100898113ae211432f8002816b37042eb8f23168a2cac58c898b0a4a0de409d839880df0aac45c40658556175c7a682ab0bae1ba41548d61209207546e0802d0216045410983a301fa0c24791806f049609342a4851100c901be01083a305560aa408c8115005a175c37480a30426042c2408d6101fa039420d82370612013c6e08f2300c601bc1a49001022606ac4bd8adb016a27b2072c2370269028e1558115004200b411b8425014604d452740a380c6084c15582a9022a00842408119084a042c0168023076e0c2407282071f2a0e8c093884501460d041d64127950a331c52f40e592f625844b189710dc2101c24a85f712a61f8c7f9872b0251018e15588b9005a042c08a82ab06122a0c4bc8a5715b2018c4f5838d0169018e0108ad9022a042c01683b7061212041548213024e070c0dd850903160522016c02d160a00b419082a900c6064419e8f4d14da2c245f98aa880c700b4155897911720c9c01680630642008424082a9080e2b945368ad9152e03940ad850b0fce1fb43f187690ee21cac5178bf105320ae457f825520e22aa2016c063005a081c1548021090205a47a6833d0356064a016c2a90042120403181691e9a0cf40c98115037e339c4b881b90fda1dc44b78963005a40045f8887712ed06fe3e587df12e206e62ef850a832725ec2ba8a9882d3018c190802109020aa40b48207037206ac0df823916b62d4c0c98b5c8473320c3e2872b0b76095455541bf97f2304c0c98bb08373320c3e2879f0e56081c0d58ae714de2b6c2dd8bf104a62d7c58041ab880e3ed20b4c02109020aa44b7897b12fe101c45b413784a62d7a031c13700c625f209bc06305522c2c583885b14e104d66e08818825326ac4b4402189060aac2eb813504260ee4374801f022a0aac1d18dc120920754161854d0042141418086bb01760c7a010c021003e04d415581d520920b0c6e0816904260ee43748115055204dc0948237103105a610983b905560e8c326887e826b138c109865f077104a659c89871676216c588412791ee00b42b740638686183a010c2ab05520c4415585d70dd2042c08a83a3004237047ca8d610ba63dcc0dc88190a9a130c48d4021855641242d58dc1022a046401084790356084c15585d707720e8c0f3823910fd000e093800305563d046158187055204a45228cad00c605a40df412985560edc15483a302520464037412984962152093c2ab1e820aa41098ff3026a0d2c615818b12ba129c41284dd1089030606081b106ae17ea06ecd430252049c06e40bf8aee02fa13fc39304fd0d963628364872f147c1cb42cd8c6e0b321d4c0f10c810e86113853a85ef3dac17b437d855a12ca1b2c60d06c9064e1be819285371f1439587d107421cc414d815920a10e663508e64872f081c81e434994be276c4b28a85150617840fd8fb485fb2b1402e82ab054e0bf45598adb12de0d2453342fd85fa185c7e6427b8b4a18aa0cbc815032e09ec66b438788362842023c28f008d0dde02e848c800b315400283be808f175c08a80cd008e05562468111822205521b7cd050e9e11fc35f906e86c73b6c76b8ed31d8a07cc76a435b908e31121a8c09719b6310c055849682df05bc34f40fd887203f218ec6b9105d048e0198122831b0634617424b8d7e1adc1ea824a80df111c001845300dd0c2e153805c85db10341eb42df85da10b216ec5bf07a50ace20d859481973cbc6c186a30e71011e14780470cc23dcc0658d610869076e02b8411206d022e04587ed212d022e3db81db011612e2138c40d1f5107160fb824720ce07120a0c45d091901b6036826d1f5101b6136848d0b9a2024136801f041e031c16e82710296120c16f803704ba42dc098848b050a30b42e690930aa207ac79e847f00da0ffc200814109b619b43f082b3115109c613680c7051a0a1416f81c1006e30b42e6801f04ea0d6c84981eb1e7a120c2368271088607c43d14271866e1a7c1858efb1de6389476e8de91d5e383c2f680bc84db173402e827100ba046402e80c7041e0b7c01b8c2d0b9a007c15386a10d361a5477890931f4212040f58f3d01be224418e84eb104e14641368869029603fc34f42dfa0060f5c02e82dd8b9a09c64048fd0828f051c1d941c1851e07042d485890b5e3f2416f836300ba202408c820f04e2052c1a841c1838201746ac8b3705b907062e6820f0dce007c350869506b207040f5843a86c7070c1adc5cd101100be02a802e868f0c1c6954271803e1402093c1270bf509ae138826b0ac6171c1d4835a818b007c0628ef086371b1c367885683f300cc18d81f8863f206418f432d8c760d32191c1190045060e0a5804e81fb03f40c1431f838606844eb402d860200b20a9c1530dc2191a0a9cb050db62c1a024c2071a3605d2016c3a30092084c0a9810b00590c2602482130746229a024c323001e010c02482a9055606fc18482ab055204e4193896114b2) (ReplayFast.packedGroup 6 0x1d140128d7101de312c7b9827507ce024e1468ce0804b1e343cb87910e8a151c2a1808f0896025422884651a2a15642d88d7f01260bac0128ce11aa634a413a80aa81df170401e85d321961234084811700da053a01cd0031b0a0fa43c68797007235c4077811900ba3dca077d0031b0a0fa43c68797007235c421b85c1035e174c068805d08ae116c12e875e807302546e08d14800f00e463280072006321a003cc9d0072319400380ef035e1a8434a869b1946007c2558c9720a6181c17084bf191a076c06981051952103c17e8d6081df06bc003803918ca1a8434a869b1946007c23084ab1922325c2e084df20a605242f58d6108b601b43af4007807231942a38541000e414c30384bf01de1a5434d80d3003e0f1c60740ef8072319482984bd191a150403390d71952135c2078bea800f00e463285470a86151464b81f101de1e0437887890f52126411e849b0abe15742fe8c79000e112411282fb0506037c1f88c912096187c32b867b023a32320f8c03918ca15140f88c910b82004486586950d360b0400f84770e06052409380d3037e2e7479f904b0b260c0463c8c71060e31fa0f8c4610022328a077c03918ca03bc63585b90b4107162e081c50b9d00e664e8039012e32a201ccc9d045a328c01c8c8d0502321c25881f0807332741168ca3083600e425684b1192e321c30384bd1ee23d1a01cc0391866327420d822d194608bc1eb8c86845f10541174039993a08b46518545211e321c258823300721e043d49045192e12f45fd4233a11e321c2a3854108c2324423a8c0e845f151c5f18be708c211d4648422d802232720f8c40f03e21cda113c5bf01b9086e2a38545207d085e2a285411805084e2a38545198907ee20d8d7a83ef06946a941f19eba0fa2066c0a7019a175c3588543039a076435385411a12308c38d8950810310cc04040d18902017203ac07501a21c540b941ed8ada1a6c0df41eb9e7210da0f3c77b0f9a0a5a0f1c2a70045030613c825e8003000406041db800214e20eac00104f5072e0008cf8829f00040a741c780020c720e2c00109e106fe00081c4818b000406240e78002039a07ec00101f906ee00083ac837300040f841638002058a0dbc0010fed06be000856682cb00040b2419780020c320c9c001036d061600088ba825f000409741698002079a0afc0011121055e000887e829300042a54145800220ba09dc001103502660008098826b000435141298002194a093c0010ca1048e00085fa80b3000402c411d80021462089c001048d043e0008532820b000421d40dd80020f4a069c00103ed034610190388197000406e40bf83f6339205bc087003102d600080370195024600086a1012102ae1718258813b01c4011408b800220aa02bc411100d006602b8dcb211e011c04580191ee608ca045c0571b96011c04581c31c02006408c81ca8117015c6e58fa900ae372c206808b211e3972045c0571b962dfc72280471c0200647ec82791ca2170c012405780ae011c7004057813a399c05a8e5d082a15dc1dd80ab1c8a00ac0538071003232cc65b8f731cc208cc04783d10f021e1c3c186f10e8e1e2438386f301061aec14980230dee393414e8e510436113423682b31cbe015c05f81db0e422c74211846f0dde18940af808a816b02ac72280191f2902ae055809d1cce397420a80b51cca119c7ec82791b82394205ac0bb003302747338275051e0a347008e450032372c1f387430f0a02ac72e845f204608cc0728e6481570a04731409d9cc6025e32d835e812320241818e8505b9022e10186db0f021bc4390855b01161012046c001006e1362041c2af00060ac2016c5bd04b60e8401680d280ef27b40578a58802300043508566800300441eb8000805f0cec06889c480230004212811c800300bc000814501562e3c0088077166e043c07c8275051e02340418ca6811b01c404b8001074e0e8c20a80a91faa0d42041c097021e09d407c83a5074e0e8c6b38d1f1a9a33c40468217100203fc24b81c7016e185c1e682f080ef00dc0874011971e004408780371886006608c83768023051401780ab00020e940f181eb074600446b38d1f19e209dc01d822f0e761d0c3ad8785003243446d88077020a029c6df80df0d4233440dd84af0fe100661748d1f064e025c69b87ab060e0d4c2af82c48023004407c8b36802305141d286cf0d7a078c1d386cb0746024405380b5013a200431f90ad0c12185c16c801100323cfc343835b0226025c66e80830245044e1d283a3108d027604e83a70746092204ec119013902d605380b5032d02a602a80310aee160420a822c813b30fc6228c4106a6025c1d283a703d90246210809c805f0514093802f0152200466d402f8842089c04e83a7074627ec0178001012e42e46228c4304fa024439d87430e8e1e1408981270252103485e85a70b1231342c18307188243443388c53095e30da094cfd908ce0fdc62c41278cb60472089c57b0e9a256c6288c5901cb1704404402f805e02a60d7811c805f108405a811d0842000432d857b007608bc39d8747085e16b481390bd0b1200bc2088d41015243443388d8b05be3302017c0970af60e9c1d18fd9005e1dcc40482e4816b089c13e88148153025c2be8589068e41da051c0f90919022620d84db0836120c23c8387097a)))) (q (q (ReplayFast.packedGroup 6 0xa141b682d70053046c085812e80031a6c34a800100ea034a000c06d1b82413435080010386400c0148081216e3cec36380091ee6174c021803d02823bc42678111011100a600086a1041e070c7d080df00da168479d8dc1010242dc77886c7003e1a540048689032a3dcc2e99003007a010c31d804503da128c1808119005230b411f8033005a096c17c902f06aa01441b1403382de00ca022c045099d02261ff84828087400c7b985a10d42137440c8bd704410006301801f0d4200241478089036a06c4021808b020e048c00080c5209218f2045c08920060a3c0aa4089822a0a3c35080c90d360adc147810d04223dec0d182b08103180c00f86a11a122cc482585c10c6e414c3d281c2808b0ffc1fd8482807b3cec28d81c3003e009c8334009803e1a5435086110c2e1b9c344819500ea00f409a80d3037e121c61688330c5a110c0b08223209616c482682d31a123eb404080090b4201140e140819e72400c0e1400980120c945938f0d1e023c240f98ec880133c447908e9f1e6a3cc47688ec10aee002203ac06d1ac101a6149822b06cd001e003829a80cf001c83e4065800e1c32028c2f71c2a0dc43bb89b1176a24bc5c0403390de185c019403d81ba022a019cb1713122d0c59783351c2900ae00f839f0056158c2c383bd01261a54069402b873e16b411382c2800f001c08a828f1ee60332003c00700660096350853c800f1504003827500a22ffc2a08033145200f4015802507964242028cf730129001e01980250a8201440328481000e28a451083cd1465001e2a0803d15b2009400384671ac50196019802b004a001c2a38541145a2fdc4e1905b08ce04f466640518066001c2a0848d00ba0a7c5a1403d8056001c0cf81a5199900ce01581c300661a84040802b0d42355424640338a8e150c2a08c11006600f429a90ca807b151c2a085431822062c0158713091100ce2a08547004a001c5fb8463012a00446cd402b804a001c2a3854100a200f4231809505d61a84696853d0452355c0158baf1b820d4c68c402b80a200f404a80250d4223b429e808900560204019402b803e00ac16383fd06dd00ae350801f00d218bc30384f521860f1c015819701a6055c0528267012500f604d86071f5e022402885470a822fdc47f80bd203200f48048d0903d201d423f8067098e019203ac607078d019e0f485470a822fdc303847f05c2357a01ec5410112014405e9019175a2ffc09c86ad03a607343538c0b007a026c30380bd0a8223fc2a38bf71f5e02240288139039a075c0ec901b0d6a1b044df80e508fe0ea448d80f50156009c4a780670336188403a856917c9039604d86071f5e151c2a08bf711fe02240c580bd07fa140a05ec54111fe151c5fb809b0c0e3ebc04484f50d4214f4015819309920df2015c0f501e211f40558027005502ae0f780f501e211ec013900b0c41026e0448051027215045ff809b0d4204e402880890a822ffc04d88ff0a8e2fdc10b87610a7a1814340836f07fa0b0a04dd0290a822eb435681d3039a1a9c5a5833f181600f601e8a288113026c2a185410a8e304402884810112301a04dc5430a82306c0128bef079a301a04ac025000e118c2338da081130094003846308ce00e46d040518b82024c07280510c0e3ebc85b84fb09fa007c0a4847701363584742800f00da15c2028c5c101260394028808901a23dca049c69b0b9d022601280e500a211dc01985c121961a5400f8148806715142a0803317d901462e082c10b9d00f61bf81a8806715142a08c03079a305a015c1130c41009601582ed004900ae012840d000e00f46bf802b1b0a082467f80511ae200cc3ca878b0426231c6b64051881a007c2e081c5219619541ac8695020900ae01e8d7f004a10340038051189600ac2098d6d142235c4232844b0f361e6438887c10112428468a84e71aa502262a185410d1207dc298405184e2009201ec6a10eaa202474285bf1af61a840898618804b00f40448481004a00e63508142804b00e401e8007004a070c02840898912001c0128039007a01442a185410a8e30440c58c2a80a332f42a385410112014451640898a8202240288a28811312042a08051127202cc06889d6810312040a1403d8a8a15045f6803d0a8200e40128cbd000e2884028c19f1aa500f60128039197a150c2a08051007a2fbc29a8beb1af6019c6c284e31ada0fa43c887450a82197c4de8d3f027e095c5b78ce11fea0a2442640518072001c2a385411afe01445f484751ae211945f24051804a274c2a385430a822fbc5f488f3144a062c0de81e109ca0f1c2b182cd08fe054427184fb022500e601283d7084a33242128427082e001c02880811b1a001c10d87910e8a36ec01c8d5e81030f7c2128cec80a30f7c2138417211e317c61d8c4f07d21e443a28c47007309f41778286806711942254025800e00cc0128039007b02246bd4033800e01440128039007a024c019803d004a00e46bf85470a8202046b8847517d1020613a846508961e6c38880bd1aa500f601280390a821684670803d167101460038025007207ea01ec27d1aa500e620b83da804b00948018d6c804b400c01c803d004a35c42e090cb10121a5434d801f020a137c82582c108ee049a01ec5470a8a086c1f58c4b00a200f404040398072400c6c283e90f22) (q (ReplayFast.packedGroup 6 0x19c5608063144e098c10c82911fba0e0c54385850fc1018e03380630569019e031894b008e296c585805513de0a9453880c315b9018e0238a5b05562b0402a89ef0402016403181e705ed018e1558327066e1f84030cdad0c7218d41cd404780aa27bc0238b0b00aa27bc1008063129602bc80287c70f9619d438b810112fa07440304063961601544f780630fa2145a031c77d174a000c56040619f622bca02cc15300aa27bc1008aad02fe2bcc290805914b60dec4be813d1a01016602a89ef15e614845568b0b00b2252c80287d10efa018456083732019018602a89ef15e614845858059129640143e587df02a60a947c58a7080b32bcc556805513de0aac4be8fe31581015e3728fd70fa21df40a3405580aa2b0402b8a5b00022c3c1c4806080ab000c02c8b0f15ba015c52d8b0b042222944a5809f041602cc02a8b03087e155427485b30d5617742ed87c50f8e1f2c3dc879d0e2e11ac2348c85082a3cac2bb80310882074406b87d7033a13ba02cc0570d12175a02bc06d161e2c2c02c82ab054a252c538820b00ad01660368b0f15820164543838500c33f7428f8af280b3016415a894b158201b45878af30a3e2ef414887cf007e1f8202ccac1041a2c2c0368b0f054e29c402bc5e10a7e2b7202ac51d15e501363e487c70e4e19d40ba81cf034d011e2908af2808727bc5608b0f160e144c4ca404197460e2c3968214807f062416587fc8013021c004812c807718c416586f91b560a9c0378f9a8073149c01c400f80ba0ee40f0803b0562174c2f785c113e60504007403b80061222017c1df03de3bc40a740298c1600a42ef802e8073073c0b687d8806b18c40ab4005800a379401c8061008200146f28ee3006a00fc743857b007604647b98dc1008e0ac47778ead1c420a4c23180c10ea21e141e8840d010900e60028de5023200146f2908f00863a1c01a8f731b82011c05d8eef1d5a0ac4710857304f2063c65c8038806b00146f281190069010e0028b7f1bc900e677c8ee30aee3bdc74381f9034a3b6201ac059091900ae071802a800b00140388042800b00d477c80711c42027401c805d16ae001201cc0351df20824752803900ce3a1c5ab8ee30af60aec39d86f1118e3ba4208805708b20fb201ac03500730a3404e4035806a004c1eb403580e2008c77184151d0e00d4752827500b20f9c079873b0de23d7c77782611dd2330c22c855a806b01c402a8035004600e402382751c42018c771846301e500d601a8ee30026013201ac06900aa0a347b68e211a8a00d405d8ef680d3103420a804d1dc50156777806900aa3dcc146827500b23a1c0518d5a80d3104c20a8ee904763b8a033c07105a1018e01183d700b3005402e403985da10346f280391dc500166f28ee3000a103401c40059dc6029c01180050ae6118c6e08eef002a02842e090cb110a01b47d18aa11db1001601180050af60a347434005804609d46f280f9000900e620884151dd2231c77c4033941602da014c6931f6a182a013c2bd004b260c584852915dd003e007841f0045005600783228027004c07b800f000637046b0805b1e86003434281568027003c8478022801f009413a805d01f20464009828d001e109c20b81eb2006070c08f8842801f0174013801301a20094007820f018e424c7d08f81002a2f5c3de401597ae21d2007c0290066005400983bd061600e4007863105f6059a007c03900ba0344009830b0216046c147802712be0a3400a8275004a10340a7800f1346047c1f98cb11022101c21f403980ba0344009830b1d0a0a3c013895f051a00a400a83bd055a1d546e0811904ea0094206804f0b9e412c2df80dd086e32b43d6811f099a101c1f9843f102100ce00987fe8053004c3fc40278006017200ac05d0006004c74280150dda06da00ac3e50027017408c80f901a209d401282ab00da173400a8037084e105c1ef8f43001e004c4d18027028a1844098834510f601fc0194027802a00dc02e8f4300261734155842907e900560148427003e173402e802709d60054187402980b2007c2e6805d00da103417e8dc1023203e40688275004a071c0498695051a0c2c0af81bb09d604c4182811d115600a406a803880b3017403685cd01a20094801805900c6007c043875f216e07544d190090b520c3c0bb807e80c701b420682fd01a20b040658bd680b3400c146801f00ba01b4155895f0b9a0344012840d038e0a9c065827501da403c0d5884e80730fbc42140278232024c34a8105023a10da012c0250072046403180230072042c03683bd055a1d5408c80c7041e370482580910a36355480181b3086e016401390b280c702ec1fb826d07c9014633e8c0c808b06346148c2e806b023c81187870e2202e43c087890e8e15dc01a84670b0201540318cab093e1efc13283cf0db603ec0ad86270bc2019c14585b5089d010e1478022807b2b2c7ee8ab0805b130426d4017802e040a00ec00305ea0d3c01682f50c12193401b86e7044a007418982af00d203ac24382a30cf6377c135401d85aa04cc00e8164805b0bd401e8ae10dce197c0168344807b19741a7402d862a0c5c17a8723048618241128ae1001200b40ee81e906ca061407e836116be0d9c157827501f2182411286a102c600ce4068842805b0c5c17a8609044a1a540698367055e) (ReplayFast.packedGroup 6 0x6c08c800505e600ce00a89a4806308d40c140258006185c15080250c2e14f40018617003604641508031002200f41e68f251bee104c78b8019002a175a018caef10ce3f7455b402f841a0e240038bb715d100b603684ca8053052c0858115090600a4017402b956625ac55e8ab5004a081c22240298052000429b40298326136c0b584c50232000c016801f09c614241ed836f08ee13dc22a8129021e065c07f81fd206500860028021140625541978a00804300844ac832912ad008619a832b14190076015826f0032025c0058022803303dc008852f1b82000c00c805b003a0d3418c8156803b00640b48134803300440018dc88017004402e4007800e25ec57880191532056c0058a850656266c5824019800e2bc40058a8512f604fc00e894904062c141cb851f0dae1f243e887af0fea1df47a983af091e2afc00c839113da12a402385cb1916365c024862315f605641288f50803325ec003800b150a2bc41cb87d10efa0ebc55f851f067200cc25480468017001c4bd8af10016296400c8b0504d22ff455f8191155500660058a59000e25ec578801d12920064023802119623fd458289ed072e0e4c33b803a80430064023800b003a0adc0058a59000e25ec5788ff513da0084582401980322a62005c0390052001c5788b050a3e00c455f877f0016403a018c1910061002e5788007160a00a400589ed1fea3fec55f4029801627b4003801d00522afc1ba8aab007200fc15a4039800e00a455f8af119620cc45824029805200c655580070cde25ec00e894904062b6c1228b048033001c00e894912f6080c00c8af0805325ec578800b13da3fd40238007003a25241018191153200661998b591609002e003801d129225ec1018af100160e2c1bf8abf15560a940c88b0514de2a641cb80d90f961f440328717033200a2005c00715e214b44bd813d032a09d416d801d1292080c450889d003e00640ff875f00622c141cb8cb50d1e09043e487c7159a2aac3938675032208540d68fdf00722a640bc817d02f602c40568b0102e61b4c03e82cf20e201cc005804700be04ac0a683d90f0e012c748845f1d1500c64bd8af1000e007455f8031155601040c08b01144e0ad2018c00712f62bc40188abe807714b405781ac800f001c55f8b0d000227b44bd803b150a0e0c019403b800e2afc586800113da25ec578801d160a3f8c7f380571556296419380611961001e4bd8af1161a00044f6813d003a25241018b050a4201340ee804f0c2e011c0a9855300761f243e387270cea019c54c8cf715560e740bf8fb100ee0a9453780d9101e057457d863b043a12747aa8007195a17642888402809f2c3402681dd000227b44bd8a8500660e341bc8a5915560a147d1404d961a00044f68af1160a1484374897b027a3dec193803b008e0d043978a9880770c9c586800113da2bc4582852112f604f400e89490406154c02682c900ed00a600e8949054a326c537401d803a000c55f401d960a38541d5900f0052007400884da803b2c1401486e515b60094578897b040a135c56683cd003a27b409e84b4803b00a426b848315b62bc4582801d052e1f143b683ab12f6405c19a8cb100022a147aa816b1a062c3415c81cb155605e41ba835c806305fc0204029960a00a400e8004805325ec1938335150a185c58680290a3e2bc2014c029075600147ee833519620dd4542803b155500a6191801d864e3854582401b80220f5a00ac2ab00220a9c00a8abf12f63ea465688c7160a1b9463d87c90f6a2b6c012801b1962001400e8419161a1a84418401b92f6004446383e1197e2bec0ae84bb19d2188c023800d13720e3a00ac2a700520054531885b1579005615383e1055632b4014801b040a29b42f0854f1996213c3b380150c2e1be41b5401b840a0a5c03d8cc71c2a3ed43e48047065e1abc3da8a61003632fc0ac84bb14d500a64b1896b0bc23f4c3f687cd12de25e4012820d0aa900760e48abe802b17847e987ef0efa1fb43e686e318f620442f240139fba41b45e48bb717bd004600e8069023203e40098481002a106c008804f0bae055c7b980011e9a192c4af84dd096e18ec25f802916962034018404f84ea007400a80110902004c03481191b8203e40d7869b00021a54155801f00d613ac1ea806f02e201fc38584dd101a18fc30b808700c60b4c00d828f051a013c0fa406380c604947538efb0152379a037c3d50c6e1bd42b4851502623df2035c01d002a06bc34d84810616057a018cefb1bce3bac0188ee4803b01c46e0806f003a1a541b486a1000201a408c8481002641240ab8f7300ea10dc03580851b4e020420584c71695021603a806f0d42370404282ff06020c7a042c06f0d2a0c6c09a80e8810309cc04c407580de1a5418d81350006055c19684dc80df007c0378071085615ac09d861880e3004c01b406f802602d2034c013011a10bc00a403180620382033c333017d009603380010049019e40280670a562bba033c80513d500f6424803c802f1f841a68004801300248334013884a004a006c00d002d018e193812080b3039c6154047808e2c1a02ac7752029011e5858047161e01544f78043019e296a021cadd00b2011c02a806312960aac021406394e2011c5878055046227ba02cc04700aa0a94021404780aa27bc02c804714b6))) (q (ReplayFast.packedGroup 4 0x1e3c15f821f1576014c423402992d6320c3e487f50fc22a343138506804f0aac561401b8756134400980150086003400d838b00f6254a00dc013002a010c0068c6d2056254a00ac003157a2c2400689eb0716001c4af800d023e0152009c00700260034001829512be2b6455e8b090baa0152009c00300360054006895f0026033c1c990750a4e09043e3855717521d4c5e28c0504fe04dc5ea401393c20e240098fdc80370034001805113e22b0c1e18ade802b297400689d720ea1f443be8ba30006292a009c52313c9003600c800d0106006c00a820700621424085811500060004006820f0232078c01680071fe60f747da8bb700521aac240801314a200bc01540158036042c08a8001001a083c08c801503c6009c7f983dd002200a2018c01b001a000410781151f4200c4013c003000e011455e8b09040a009c02a4031841e04547d0801b00020034103802d8006001c0228fb520261f0c355883b1565006e0068001000625844bc801b103a25aa00dc003049d0056041800d805a004400688710382173a006c2850022007c08c801b018e00c4153803700da00cc27180290e6a136c02c818b030e124400f8003216e0b9c006801503c900ce008801f0232006c0638031000600dc01c90cb01b601e4001801b023200140198fe88073) (q (ReplayFast.packedGroup 3 0x1234000c001000e1ffa000c01d022a006400280030022001c3508483001a0f1401a904903720d64000802100120682006c0190b9a007c0dc81c6800b004400c800709c600140018336800f046400381310c2e000c00c80110946007c01188b5002d001e006801b000600540038013054e27c44af89d90bc214fc4f2401b80361664013401b8036003401240278006009c006895f000e005400982a7072a29ca013c0150a4e265400982a700060054006895f0862001a00dc015000e004c00680430036000c4af8027156232842f082a714c5009e0068013002a006c021802700062784014896b19061f143dc8481156a) (ReplayFast.packedGroup 0 0x3000e002c00c80050002003a003c0010285001600082b68007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22682 : (runProg 6 (evenMask 217) (s22682,get4 s22682 0) p22682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h20 h44 h76 h84 h88 h94 h102 h104 h106 h112 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22682 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z5102,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1810,(R (R Z5801 u102 102) u106 106),Z1810,Z1810⟩,⟨(R u49 Z2932 49),(R Z6890 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4212 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1103 88),(R (R Z5229 u20 20) u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u104 Z2063 104),(R Z6058 u94 94),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3164 127),Z7198,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4608 u102 102) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u122 Z1330 122),(R (R (R Z5304 u20 20) u84 84) u120 120),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2343,Z6258,Z2343,Z2343⟩,⟨Z3351,(R (R Z7692 u44 44) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z622 15),(R Z4938 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1511,(R Z5594 u112 112),Z1511,Z1511⟩,⟨(R u49 Z2598 49),Z6556,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4000,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5153 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1852,(R Z5852 u106 106),Z1852,Z1852⟩,⟨(R u122 (R (R Z3017 u106 106) u114 114) 122),(R Z6977 u44 44),(R u122 (R (R Z3017 u106 106) u114 114) 122),(R u122 (R (R Z3017 u106 106) u114 114) 122)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4243 u20 20) u84 84) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R (R Z5248 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2130 u106 106),Z6086,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 (R u118 Z3220 118) 122),(R Z7296 u94 94),(R u122 (R u118 Z3220 118) 122),(R u122 (R u118 Z3220 118) 122)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4696 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,Z5352,Z1390,Z1390⟩,⟨Z2361,Z6340,Z2361,Z2361⟩,⟨Z3417,(R Z7759 u44 44),Z3417,Z3417⟩⟩,⟨⟨Z689,(R Z4977 u76 76),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5650 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2670 u20 20),Z6615,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4088 u76 76) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z5192,Z934,Z934⟩,⟨Z1880,Z5978,Z1880,Z1880⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z7027 u44 44),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z275,(R Z4410 u120 120),Z275,Z275⟩,⟨Z1248,(R (R Z5266 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2219,Z6134,Z2219,Z2219⟩,⟨(R u127 Z3254 127),(R Z7479 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z478,(R (R Z4773 u20 20) u84 84),Z478,Z478⟩,⟨Z1427,(R Z5385 u102 102),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6458,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3493⟩,⟨⟨(R Z721 u94 94),(R (R Z5028 u76 76) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5720 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6692,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4174 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,(R (R Z5209 u20 20) u84 84),Z1048,Z1048⟩,⟨Z1929,Z6020,Z1929,Z1929⟩,⟨Z3114,(R Z7120 u94 94),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z317 15),Z4496,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1291,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1291,Z1291⟩,⟨(R (R Z2293 u76 76) u112 112),Z6195,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3272 63),Z7644,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4921 u20 20) u76 76) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,Z5510,Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z6518 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3560⟩,⟨⟨(R u79 Z744 79),(R (R Z5062 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z6819,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z5111 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1815,(R (R Z5808 u102 102) u120 120),Z1815,Z1815⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6909,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z194,(R (R (R Z4220 u20 20) u84 84) u102 102),Z194,Z194⟩,⟨(R u118 Z1112 118),(R (R Z5234 u20 20) u84 84),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),Z6064,(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120)⟩,⟨Z3177,Z7234,Z3177,Z3177⟩⟩,⟨⟨(R u104 Z386 104),Z4628,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1355,(R (R (R Z5309 u20 20) u84 84) u112 112),Z1355,Z1355⟩,⟨Z2348,Z6278,Z2348,Z2348⟩,⟨Z3370,(R (R Z7707 u44 44) u94 94),Z3370,Z3370⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4943 u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1515,Z5600,Z1515,Z1515⟩,⟨(R u113 Z2623 113),Z6570,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3642⟩⟩,⟨⟨⟨Z35,(R Z4016 u102 102),Z35,Z35⟩,⟨Z882,(R (R Z5161 u102 102) u112 112),Z882,Z882⟩,⟨(R u104 Z1857 104),Z5887,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z3037 63),(R Z6984 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z249,(R (R Z4248 u20 20) u84 84),Z249,Z249⟩,⟨(R u88 Z1216 88),(R (R (R Z5254 u20 20) u84 84) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2135,Z6091,Z2135,Z2135⟩,⟨(R u63 Z3237 63),(R Z7357 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4716 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,(R Z5359 u112 112),Z1395,Z1395⟩,⟨Z2365,Z6411,Z2365,Z2365⟩,⟨Z3437,(R Z7787 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z694,(R Z4985 u76 76),Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5660 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R Z2695 u84 84) u114 114) u120 120),(R Z6654 u44 44),(R (R (R Z2695 u84 84) u114 114) u120 120),(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4122 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R (R Z5196 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1892,Z5990,Z1892,Z1892⟩,⟨(R u122 Z3099 122),(R Z7048 u44 44),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4434 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1260,(R (R Z5271 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2230,(R Z6151 u44 44),Z2230,Z2230⟩,⟨(R u127 Z3258 127),(R (R Z7583 u44 44) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z491,(R (R (R Z4781 u20 20) u84 84) u120 120),Z491,Z491⟩,⟨(R Z1443 u76 76),(R Z5414 u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6476 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3505⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5731,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6728,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4190 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,(R (R Z5214 u20 20) u84 84),Z1064,Z1064⟩,⟨(R (R Z1948 u40 40) u54 54),Z6034,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z3122,(R Z7132 u44 44),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z331 79),(R Z4504 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1299,(R (R Z5291 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2304,Z6212,Z2304,Z2304⟩,⟨(R u127 Z3294 127),(R Z7655 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1495 u94 94),Z5522,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2533 113),(R Z6524 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),(R (R Z5067 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1786,(R Z5764 u112 112),Z1786,Z1786⟩,⟨(R u127 Z2847 127),Z6826,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3939 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z5127,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1822,(R Z5828 u112 112),Z1822,Z1822⟩,⟨(R u122 Z2992 122),(R Z6921 u94 94),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4230 u20 20) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u118 Z1121 118),(R (R (R Z5238 u20 20) u84 84) u102 102),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2084,Z6071,Z2084,Z2084⟩,⟨(R Z3201 u54 54),(R Z7245 u94 94),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4652 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1366,Z5317,Z1366,Z1366⟩,⟨Z2352,(R Z6306 u94 94),Z2352,Z2352⟩,⟨Z3380,(R (R Z7723 u44 44) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z660 79),(R Z4955 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,Z5606,Z1519,Z1519⟩,⟨(R u113 Z2634 113),Z6588,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4036 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),(R Z5173 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1862 104),Z5954,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 Z3051 127),Z6992,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z262,(R Z4336 u102 102),Z262,Z262⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R Z5258 u20 20) u84 84),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2154,Z6122,Z2154,Z2154⟩,⟨(R u63 Z3244 63),(R (R Z7439 u44 44) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4733 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R Z5366 u106 106),Z1401,Z1401⟩,⟨Z2372,(R Z6430 u44 44),Z2372,Z2372⟩,⟨Z3460,(R Z7833 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z702,(R (R Z4998 u76 76) u112 112),Z702,Z702⟩,⟨(R Z1630 u24 24),(R Z5684 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,Z6662,Z2700,Z2700⟩,Z3716⟩⟩,⟨⟨⟨Z88,Z4140,Z88,Z88⟩,⟨Z969,(R (R Z5200 u20 20) u84 84),Z969,Z969⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨Z3106,(R Z7071 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R Z299 u102 102),Z4452,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1282,(R (R Z5276 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2238,Z6158,Z2238,Z2238⟩,⟨(R u127 Z3263 127),(R Z7623 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4894 u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1447,Z5443,Z1447,Z1447⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6494 u94 94),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3524⟩,⟨⟨(R u15 Z732 15),(R (R Z5052 u76 76) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1735,(R Z5737 u106 106),Z1735,Z1735⟩,⟨(R (R u118 (R Z2801 u114 114) 118) u120 120),Z6744,(R (R u118 (R Z2801 u114 114) 118) u120 120),(R (R u118 (R Z2801 u114 114) 118) u120 120)⟩,Z3764⟩⟩,⟨⟨⟨Z141,(R (R Z4196 u20 20) u84 84),Z141,Z141⟩,⟨Z1074,(R (R Z5220 u20 20) u84 84),Z1074,Z1074⟩,⟨(R Z2001 u40 40),Z6039,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3139 63),(R Z7158 u44 44),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4542 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1311 u58 58),(R (R (R (R Z5295 u20 20) u84 84) u106 106) u120 120),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2319,Z6222,Z2319,Z2319⟩,⟨Z3318,Z7663,Z3318,Z3318⟩⟩,⟨⟨Z579,(R (R (R Z4929 u20 20) u76 76) u84 84),Z579,Z579⟩,⟨Z1502,(R (R Z5552 u102 102) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2537 113),Z6539,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3613⟩,⟨⟨(R u79 Z752 79),(R (R Z5072 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,(R (R Z5789 u102 102) u106 106),Z1791,Z1791⟩,⟨(R Z2855 u120 120),(R Z6836 u94 94),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3982 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1846,(R Z5842 u106 106),Z1846,Z1846⟩,⟨(R u122 (R (R Z3012 u106 106) u114 114) 122),(R Z6941 u44 44),(R u122 (R (R Z3012 u106 106) u114 114) 122),(R u122 (R (R Z3012 u106 106) u114 114) 122)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4238 u20 20) u84 84) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5244 u20 20) u84 84) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,Z6080,Z2104,Z2104⟩,⟨(R u118 Z3211 118),(R Z7267 u44 44),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4664 u106 106) u120 120),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1376,(R Z5337 u120 120),Z1376,Z1376⟩,⟨Z2356,Z6319,Z2356,Z2356⟩,⟨Z3397,(R Z7743 u44 44),Z3397,Z3397⟩⟩,⟨⟨Z679,(R (R Z4970 u76 76) u102 102),Z679,Z679⟩,⟨Z1553,Z5615,Z1553,Z1553⟩,⟨Z2647,(R Z6610 u44 44),Z2647,Z2647⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5177 u106 106),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u127 Z3062 127),Z6998,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z269,Z4352,Z269,Z269⟩,⟨Z1235,(R (R Z5262 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z6128 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7448 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z459,(R Z4764 u112 112),Z459,Z459⟩,⟨Z1410,(R Z5378 u112 112),Z1410,Z1410⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6440,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,Z3467⟩,⟨⟨Z715,(R (R Z5009 u76 76) u120 120),Z715,Z715⟩,⟨(R Z1655 u94 94),Z5707,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2719 49),(R Z6678 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4160,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1038,(R (R (R Z5205 u20 20) u84 84) u120 120),Z1038,Z1038⟩,⟨(R Z1919 u102 102),Z6014,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u122 Z3110 122),(R Z7107 u94 94),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4460 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R (R (R (R Z5281 u20 20) u84 84) u102 102) u112 112),Z1287,Z1287⟩,⟨(R (R Z2289 u106 106) u112 112),Z6182,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3268 63),(R (R Z7638 u44 44) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z512,(R Z4910 u76 76),Z512,Z512⟩,⟨Z1464,Z5463,Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R Z6510 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3542⟩,⟨⟨(R u15 Z739 15),(R (R Z5058 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5748 u112 112),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2806,Z6784,Z2806,Z2806⟩,Z3794⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4204 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,(R (R Z5224 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u104 Z2009 104),Z6051,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3153 127),(R Z7177 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z353,(R (R Z4596 u102 102) u106 106),Z353,Z353⟩,⟨(R u122 Z1323 122),(R (R (R Z5299 u20 20) u84 84) u112 112),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2330,Z6246,Z2330,Z2330⟩,⟨Z3325,(R Z7679 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z618,(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),Z618,Z618⟩,⟨Z1506,(R (R Z5568 u106 106) u112 112),Z1506,Z1506⟩,⟨(R u49 Z2545 49),(R Z6550 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3617⟩,⟨⟨Z758,(R Z5084 u112 112),Z758,Z758⟩,⟨Z1799,(R (R Z5793 u102 102) u120 120),Z1799,Z1799⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6851 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z5104,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1812,(R (R Z5803 u102 102) u112 112),Z1812,Z1812⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6891,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4215 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1105 88),(R (R (R Z5231 u20 20) u84 84) u112 112),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R Z6060 u94 94),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120)⟩,⟨(R u127 Z3165 127),(R Z7222 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4612 u102 102) u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u122 Z1334 122),(R (R Z5305 u20 20) u84 84),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2344,Z6262,Z2344,Z2344⟩,⟨Z3352,(R Z7693 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),(R Z4939 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,Z5596,Z1512,Z1512⟩,⟨(R u49 Z2610 49),Z6558,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5158 u102 102) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1853,(R (R Z5863 u112 112) u120 120),Z1853,Z1853⟩,⟨Z3018,Z6978,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4244 u20 20) u84 84) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R (R (R Z5249 u20 20) u84 84) u102 102),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z6087,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3232 63),(R Z7321 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4700 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1392,(R Z5354 u102 102),Z1392,Z1392⟩,⟨Z2362,Z6402,Z2362,Z2362⟩,⟨Z3418,(R Z7760 u44 44),Z3418,Z3418⟩⟩,⟨⟨Z690,(R Z4979 u76 76),Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5656 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2671 u20 20),Z6616,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4108 u76 76) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R (R Z5193 u20 20) u84 84),Z935,Z935⟩,⟨Z1885,Z5982,Z1885,Z1885⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z7028 u44 44),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨Z281,Z4422,Z281,Z281⟩,⟨Z1256,(R (R Z5267 u20 20) u84 84),Z1256,Z1256⟩,⟨Z2223,Z6140,Z2223,Z2223⟩,⟨(R u127 Z3255 127),(R Z7480 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z480,(R (R (R Z4775 u20 20) u84 84) u102 102),Z480,Z480⟩,⟨Z1433,(R (R Z5386 u102 102) u112 112),Z1433,Z1433⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6470,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3495⟩,⟨⟨(R Z722 u94 94),(R (R Z5032 u76 76) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5721 u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6721,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4176 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1051,(R (R Z5211 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,⟨Z3115,(R (R Z7123 u44 44) u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z318 15),(R Z4498 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1293,(R (R Z5286 u20 20) u84 84),Z1293,Z1293⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6196,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R Z7647 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R Z5514 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R Z6519 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3561⟩,⟨⟨(R u79 Z745 79),(R (R Z5063 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,(R (R Z5754 u102 102) u106 106),Z1770,Z1770⟩,⟨(R u63 Z2820 63),Z6820,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z5112 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,(R (R Z5813 u102 102) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2953 113),(R Z6912 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4224 u20 20) u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1114 88),(R (R Z5235 u20 20) u84 84),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),Z6066,(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,⟨(R (R Z3198 u54 54) u58 58),(R Z7238 u94 94),(R (R Z3198 u54 54) u58 58),(R (R Z3198 u54 54) u58 58)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4632,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1356,(R (R (R Z5310 u20 20) u84 84) u120 120),Z1356,Z1356⟩,⟨Z2349,Z6280,Z2349,Z2349⟩,⟨Z3372,(R Z7708 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4949 u76 76) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R Z5601 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2624 113),Z6578,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),(R Z5164 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1858,Z5891,Z1858,Z1858⟩,⟨(R u127 Z3045 127),(R Z6986 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z251,(R (R Z4252 u20 20) u84 84),Z251,Z251⟩,⟨(R u88 Z1222 88),(R (R (R Z5255 u20 20) u84 84) u120 120),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2141,Z6092,Z2141,Z2141⟩,⟨(R u63 Z3238 63),(R Z7412 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4720 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,(R Z5360 u120 120),Z1397,Z1397⟩,⟨Z2366,Z6414,Z2366,Z2366⟩,⟨Z3452,(R Z7788 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z695,(R (R Z4987 u76 76) u112 112),Z695,Z695⟩,⟨Z1606,Z5661,Z1606,Z1606⟩,⟨(R (R (R Z2696 u84 84) u114 114) u120 120),(R Z6656 u44 44),(R (R (R Z2696 u84 84) u114 114) u120 120),(R (R (R Z2696 u84 84) u114 114) u120 120)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4124 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z965 u84 84),(R (R Z5197 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1893,Z5991,Z1893,Z1893⟩,⟨(R u122 Z3100 122),Z7049,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4436 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1262,(R (R (R Z5273 u20 20) u84 84) u112 112),Z1262,Z1262⟩,⟨Z2235,(R Z6152 u44 44),Z2235,Z2235⟩,⟨(R u127 Z3259 127),(R Z7592 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z502,(R (R Z4782 u20 20) u84 84),Z502,Z502⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5424 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6478,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3517⟩,⟨⟨(R u15 Z728 15),(R (R Z5041 u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R Z5733 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2745 113),(R Z6737 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4191 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1070,(R (R Z5216 u20 20) u84 84),Z1070,Z1070⟩,⟨(R (R Z1950 u40 40) u54 54),Z6035,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z3124,Z7133,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z334 79),(R Z4518 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1300,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1300,Z1300⟩,⟨Z2312,(R Z6214 u44 44),Z2312,Z2312⟩,⟨(R u127 Z3297 127),Z7656,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1496 u94 94),(R Z5525 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2534 113),Z6534,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3578⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5069 u20 20) u84 84) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1787,(R (R Z5770 u106 106) u112 112),Z1787,Z1787⟩,⟨(R u127 Z2849 127),(R Z6829 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3976 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z792 79),(R Z5131 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1828,(R Z5836 u120 120),Z1828,Z1828⟩,⟨(R u122 Z2995 122),(R Z6935 u94 94),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4232 u20 20) u84 84),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1129,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1129,Z1129⟩,⟨Z2095,Z6072,Z2095,Z2095⟩,⟨(R (R Z3203 u54 54) u58 58),Z7249,(R (R Z3203 u54 54) u58 58),(R (R Z3203 u54 54) u58 58)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4653 u106 106),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1369,Z5319,Z1369,Z1369⟩,⟨Z2353,Z6310,Z2353,Z2353⟩,⟨Z3392,(R (R Z7724 u44 44) u94 94),Z3392,Z3392⟩⟩,⟨⟨Z669,(R Z4966 u76 76),Z669,Z669⟩,⟨Z1520,Z5607,Z1520,Z1520⟩,⟨(R u113 Z2635 113),Z6590,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4038 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z889,(R (R Z5174 u106 106) u112 112),Z889,Z889⟩,⟨(R u104 Z1863 104),Z5955,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z3056 127),Z6993,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z263,Z4340,Z263,Z263⟩,⟨(R (R u88 Z1232 88) u120 120),(R (R (R Z5259 u20 20) u84 84) u102 102),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6125 u94 94),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u63 Z3247 63),(R Z7440 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z5368,Z1404,Z1404⟩,⟨Z2373,Z6434,Z2373,Z2373⟩,⟨Z3462,Z7837,Z3462,Z3462⟩⟩,⟨⟨Z704,(R (R Z5003 u76 76) u102 102),Z704,Z704⟩,⟨(R Z1631 u24 24),(R Z5692 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2713 49),Z6664,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4146,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1023,Z1023⟩,⟨Z1911,Z6006,Z1911,Z1911⟩,⟨Z3107,(R Z7077 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z300,(R Z4454 u112 112),Z300,Z300⟩,⟨Z1283,(R (R (R (R Z5278 u20 20) u84 84) u102 102) u106 106),Z1283,Z1283⟩,⟨Z2240,Z6160,Z2240,Z2240⟩,⟨(R u63 Z3265 63),(R Z7633 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4904 u20 20) u76 76) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1452,(R Z5451 u120 120),Z1452,Z1452⟩,⟨(R Z2477 u44 44),(R Z6495 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3528⟩,⟨⟨(R u15 Z734 15),(R (R Z5053 u76 76) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1736,(R Z5743 u112 112),Z1736,Z1736⟩,⟨(R (R u118 (R (R Z2802 u102 102) u114 114) 118) u120 120),(R Z6759 u44 44),(R (R u118 (R (R Z2802 u102 102) u114 114) 118) u120 120),(R (R u118 (R (R Z2802 u102 102) u114 114) 118) u120 120)⟩,Z3765⟩⟩,⟨⟨⟨Z146,(R (R Z4198 u20 20) u84 84),Z146,Z146⟩,⟨Z1075,(R (R Z5221 u20 20) u84 84),Z1075,Z1075⟩,⟨(R Z2002 u40 40),Z6040,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3140 63),(R Z7163 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4574 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1317,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1317,Z1317⟩,⟨Z2326,Z6224,Z2326,Z2326⟩,⟨Z3320,Z7664,Z3320,Z3320⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1503,(R Z5554 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6540,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3614⟩,⟨⟨(R u79 Z753 79),Z5075,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1796,(R Z5790 u102 102),Z1796,Z1796⟩,⟨(R (R Z2880 u40 40) u54 54),Z6842,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3984 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5144 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1849 104),(R (R Z5843 u106 106) u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u122 (R Z3013 u114 114) 122),Z6942,(R u122 (R Z3013 u114 114) 122),(R u122 (R Z3013 u114 114) 122)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4240 u20 20) u84 84) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R (R Z5245 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,(R Z6082 u44 44),Z2105,Z2105⟩,⟨(R u122 (R u118 Z3214 118) 122),Z7268,(R u122 (R u118 Z3214 118) 122),(R u122 (R u118 Z3214 118) 122)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4672 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1387,Z5340,Z1387,Z1387⟩,⟨Z2357,(R Z6330 u44 44),Z2357,Z2357⟩,⟨Z3399,Z7744,Z3399,Z3399⟩⟩,⟨⟨Z683,(R (R Z4972 u76 76) u106 106),Z683,Z683⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5630,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,(R Z6611 u44 44),Z2652,Z2652⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4056 u20 20) u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z5188 u112 112),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1873,Z5963,Z1873,Z1873⟩,⟨(R u127 Z3063 127),Z7006,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z270,(R Z4356 u112 112),Z270,Z270⟩,⟨Z1236,(R (R Z5263 u20 20) u84 84),Z1236,Z1236⟩,⟨(R Z2214 u44 44),Z6130,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3251 127),Z7449,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z471,(R (R Z4768 u20 20) u84 84),Z471,Z471⟩,⟨Z1413,(R Z5379 u120 120),Z1413,Z1413⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6450 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3488⟩,⟨⟨(R Z718 u94 94),(R Z5010 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5713 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2724 u54 54),(R Z6679 u44 44),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4164 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1043,(R (R Z5206 u20 20) u84 84),Z1043,Z1043⟩,⟨(R Z1920 u102 102),Z6016,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u122 Z3111 122),(R Z7113 u44 44),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4480 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1288,(R (R (R (R Z5282 u20 20) u84 84) u102 102) u120 120),Z1288,Z1288⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6186,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3269 63),(R Z7639 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4912 u76 76) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,(R (R Z5478 u102 102) u120 120),Z1465,Z1465⟩,⟨(R u49 Z2511 49),(R Z6512 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3553⟩,⟨⟨(R u15 Z741 15),(R (R Z5059 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5749 u112 112),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u63 Z2808 63),(R Z6788 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3799⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4206 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1084,(R (R Z5225 u20 20) u84 84),Z1084,Z1084⟩,⟨(R u104 Z2010 104),Z6052,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3154 127),(R Z7191 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z354,(R Z4600 u102 102),Z354,Z354⟩,⟨(R u122 Z1324 122),(R (R (R Z5300 u20 20) u84 84) u120 120),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2338,(R Z6250 u94 94),Z2338,Z2338⟩,⟨Z3326,Z7682,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R (R Z4934 u20 20) u76 76) u84 84) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1508,(R (R Z5569 u106 106) u120 120),Z1508,Z1508⟩,⟨(R u49 Z2551 49),(R Z6551 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3618⟩,⟨⟨(R u15 Z759 15),Z5086,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1800,(R (R Z5796 u102 102) u106 106),Z1800,Z1800⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6870,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R Z5106 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1813,(R (R Z5804 u102 102) u120 120),Z1813,Z1813⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6896 u44 44),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4216 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u118 (R u88 Z1106 88) 118),(R (R (R Z5232 u20 20) u84 84) u120 120),(R u118 (R u88 Z1106 88) 118),(R u118 (R u88 Z1106 88) 118)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z6062,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u127 Z3166 127),(R Z7227 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4620 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1335 u94 94),(R (R (R (R Z5307 u20 20) u84 84) u112 112) u120 120),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2345,Z6270,Z2345,Z2345⟩,⟨Z3357,(R Z7694 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z645 79),(R Z4941 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1513,Z5597,Z1513,Z1513⟩,⟨(R u113 Z2621 113),Z6559,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5159 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1855 104),(R (R Z5869 u112 112) u120 120),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z3024 63),Z6979,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z244,(R (R Z4245 u20 20) u84 84),Z244,Z244⟩,⟨(R u88 Z1210 88),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z2133 u106 106),Z6088,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3234 63),(R Z7338 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4710 u112 112) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,(R Z5356 u106 106),Z1393,Z1393⟩,⟨Z2363,(R Z6406 u94 94),Z2363,Z2363⟩,⟨Z3420,Z7763,Z3420,Z3420⟩⟩,⟨⟨Z691,(R Z4980 u76 76),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5658,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2681,Z6618,Z2681,Z2681⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4110 u76 76) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R Z5194 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1886,(R Z5986 u94 94),Z1886,Z1886⟩,⟨(R Z3096 u44 44),(R Z7042 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z284,Z4424,Z284,Z284⟩,⟨Z1257,(R (R (R Z5268 u20 20) u84 84) u102 102),Z1257,Z1257⟩,⟨Z2224,Z6148,Z2224,Z2224⟩,⟨(R u127 Z3256 127),(R Z7567 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z483,(R (R Z4778 u20 20) u84 84),Z483,Z483⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5387 u102 102) u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6473 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3496⟩,⟨⟨(R Z723 u94 94),(R Z5034 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5722 u102 102) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z6722,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4178 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1058,(R (R Z5212 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1933,Z6031,Z1933,Z1933⟩,⟨Z3116,(R Z7124 u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z320 15),(R Z4500 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1294,(R (R (R Z5288 u20 20) u84 84) u112 112),Z1294,Z1294⟩,⟨Z2300,Z6198,Z2300,Z2300⟩,⟨(R u63 Z3274 63),Z7648,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,Z5519,Z1492,Z1492⟩,⟨(R u113 Z2531 113),(R Z6520 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3566⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5064 u20 20) u84 84) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,(R (R Z5757 u102 102) u112 112),Z1782,Z1782⟩,⟨(R u63 Z2826 63),(R Z6824 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z5116,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1818,(R Z5818 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2956 113),Z6913,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u118 (R u88 Z1115 88) 118),(R (R Z5236 u20 20) u84 84),(R u118 (R u88 Z1115 88) 118),(R u118 (R u88 Z1115 88) 118)⟩,⟨(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),Z6067,(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120)⟩,⟨(R (R Z3199 u54 54) u58 58),(R (R Z7243 u44 44) u94 94),(R (R Z3199 u54 54) u58 58),(R (R Z3199 u54 54) u58 58)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4636 u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1357,(R (R (R Z5311 u20 20) u84 84) u120 120),Z1357,Z1357⟩,⟨Z2350,Z6282,Z2350,Z2350⟩,⟨Z3375,(R (R Z7718 u44 44) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z657 79),(R Z4950 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1517,(R Z5604 u112 112),Z1517,Z1517⟩,⟨(R u113 Z2632 113),(R Z6583 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4028,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z886 u20 20),(R Z5168 u112 112),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1859,Z5915,Z1859,Z1859⟩,⟨(R u127 Z3049 127),(R (R Z6987 u44 44) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z258,Z4320,Z258,Z258⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5256 u20 20) u84 84),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2143,Z6102,Z2143,Z2143⟩,⟨(R u63 Z3239 63),(R Z7429 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4722 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,Z5361,Z1398,Z1398⟩,⟨Z2367,Z6419,Z2367,Z2367⟩,⟨Z3456,Z7804,Z3456,Z3456⟩⟩,⟨⟨Z696,(R (R Z4988 u76 76) u120 120),Z696,Z696⟩,⟨(R Z1628 u24 24),(R (R Z5676 u102 102) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2697 u84 84) u114 114),Z6658,(R (R Z2697 u84 84) u114 114),(R (R Z2697 u84 84) u114 114)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z5198 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z5994,Z1894,Z1894⟩,⟨(R u122 Z3101 122),(R Z7057 u94 94),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R Z297 u102 102),Z4440,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1264,(R (R (R Z5274 u20 20) u84 84) u120 120),Z1264,Z1264⟩,⟨Z2236,Z6155,Z2236,Z2236⟩,⟨(R u127 Z3260 127),Z7593,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4795 u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5431,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6482,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3521⟩,⟨⟨(R u15 Z730 15),(R (R Z5047 u76 76) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1723,(R (R Z5734 u106 106) u112 112),Z1723,Z1723⟩,⟨(R u118 Z2788 118),Z6738,(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4192 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1071,(R (R (R Z5218 u20 20) u84 84) u112 112),Z1071,Z1071⟩,⟨Z1977,Z6036,Z1977,Z1977⟩,⟨(R u63 Z3127 63),Z7141,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4527 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1302,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1302,Z1302⟩,⟨Z2313,(R Z6215 u44 44),Z2313,Z2313⟩,⟨(R (R Z3316 u112 112) u120 120),Z7657,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z568,(R (R (R Z4927 u20 20) u76 76) u84 84),Z568,Z568⟩,⟨(R Z1497 u94 94),Z5540,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2535 113),Z6535,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3589⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,(R Z5775 u112 112),Z1788,Z1788⟩,⟨(R u127 Z2850 127),(R Z6830 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3978,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z5135 u120 120),Z811,Z811⟩,⟨Z1834,(R Z5838 u106 106),Z1834,Z1834⟩,⟨(R u122 Z2998 122),Z6936,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4234 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,(R (R Z5241 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2096,Z6078,Z2096,Z2096⟩,⟨(R u122 (R u118 Z3208 118) 122),(R Z7252 u44 44),(R u122 (R u118 Z3208 118) 122),(R u122 (R u118 Z3208 118) 122)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4656 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1370,Z5327,Z1370,Z1370⟩,⟨Z2354,Z6311,Z2354,Z2354⟩,⟨Z3394,(R Z7736 u44 44),Z3394,Z3394⟩⟩,⟨⟨Z671,(R Z4967 u76 76),Z671,Z671⟩,⟨Z1525,Z5611,Z1525,Z1525⟩,⟨(R u113 Z2636 113),Z6592,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4040 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,(R (R Z5175 u106 106) u120 120),Z907,Z907⟩,⟨Z1864,Z5956,Z1864,Z1864⟩,⟨(R u127 Z3057 127),(R Z6996 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z267,(R Z4344 u106 106),Z267,Z267⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R Z5260 u20 20) u84 84),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6126 u94 94),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u127 Z3248 127),(R Z7441 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4747 u76 76) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,(R Z5369 u112 112),Z1406,Z1406⟩,⟨Z2384,Z6436,Z2384,Z2384⟩,⟨Z3463,(R Z7843 u44 44),Z3463,Z3463⟩⟩,⟨⟨Z708,(R Z5004 u76 76),Z708,Z708⟩,⟨(R u88 Z1649 88),(R Z5703 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2717 49),(R Z6674 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4152,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R (R Z5202 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1912,Z6008,Z1912,Z1912⟩,⟨(R u122 Z3108 122),(R Z7102 u44 44),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4456 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1285,(R (R (R Z5279 u20 20) u84 84) u102 102),Z1285,Z1285⟩,⟨Z2241,Z6170,Z2241,Z2241⟩,⟨(R u63 Z3266 63),(R Z7635 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4907 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1453,Z5452,Z1453,Z1453⟩,⟨(R Z2478 u40 40),(R Z6498 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3536⟩,⟨⟨(R u15 Z735 15),(R (R Z5054 u76 76) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1737,(R Z5744 u120 120),Z1737,Z1737⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),(R Z6782 u94 94),(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩,Z3774⟩⟩,⟨⟨⟨Z159,(R (R Z4200 u20 20) u84 84),Z159,Z159⟩,⟨Z1076,(R (R Z5222 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u104 Z2004 104),Z6042,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3151 127),(R Z7164 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4592 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u122 Z1318 122),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2327,Z6234,Z2327,Z2327⟩,⟨Z3321,(R Z7673 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1504,(R (R Z5555 u102 102) u112 112),Z1504,Z1504⟩,⟨(R (R u113 Z2540 113) u114 114),Z6546,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3615⟩,⟨⟨(R u79 Z754 79),Z5076,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1797,(R Z5791 u102 102),Z1797,Z1797⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6843 u44 44),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3992,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5145 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1850 104),(R (R Z5848 u106 106) u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u122 (R (R Z3015 u106 106) u114 114) 122),Z6972,(R u122 (R (R Z3015 u106 106) u114 114) 122),(R u122 (R (R Z3015 u106 106) u114 114) 122)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4241 u20 20) u84 84) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),(R (R Z5246 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,(R Z6083 u44 44),Z2107,Z2107⟩,⟨(R u122 Z3215 122),(R Z7278 u44 44),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z406,(R Z4680 u112 112),Z406,Z406⟩,⟨Z1388,Z5341,Z1388,Z1388⟩,⟨Z2359,Z6336,Z2359,Z2359⟩,⟨Z3412,(R Z7754 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z686,(R Z4974 u76 76),Z686,Z686⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5632 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,(R Z6612 u44 44),Z2658,Z2658⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4064 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u114 114),(R Z5189 u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1874,Z5966,Z1874,Z1874⟩,⟨Z3068,(R Z7011 u44 44),Z3068,Z3068⟩⟩,⟨⟨Z272,(R Z4360 u120 120),Z272,Z272⟩,⟨Z1239,(R (R (R Z5264 u20 20) u84 84) u112 112),Z1239,Z1239⟩,⟨Z2217,Z6131,Z2217,Z2217⟩,⟨(R u127 Z3252 127),Z7450,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z472,(R (R Z4770 u20 20) u84 84),Z472,Z472⟩,⟨Z1421,(R (R Z5383 u102 102) u106 106),Z1421,Z1421⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6454,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,Z3489⟩,⟨⟨Z719,(R (R Z5017 u76 76) u112 112),Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5715,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6680 u44 44),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4168,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1044,(R (R Z5207 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z1922 u102 102),Z6018,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u122 Z3112 122),(R Z7118 u94 94),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u15 Z314 15),Z4484,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1289,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1289,Z1289⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6190 u94 94),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3270 63),(R Z7640 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4916 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R Z5507 u120 120),Z1470,Z1470⟩,⟨(R u49 Z2515 49),(R (R Z6514 u44 44) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3557⟩,⟨⟨(R u79 Z742 79),(R (R Z5060 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5750 u120 120),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u63 Z2811 63),Z6790,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4208 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1093,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1093,Z1093⟩,⟨(R u104 Z2013 104),Z6054,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3162 127),Z7192,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z364,(R Z4604 u102 102),Z364,Z364⟩,⟨Z1328,(R (R Z5301 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2339,Z6254,Z2339,Z2339⟩,⟨Z3327,(R Z7688 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1509,(R Z5577 u112 112),Z1509,Z1509⟩,⟨Z2594,Z6554,Z2594,Z2594⟩,Z3619⟩,⟨⟨(R u15 Z760 15),Z5087,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R (R Z5797 u102 102) u106 106),Z1808,Z1808⟩,⟨Z2912,(R Z6874 u44 44),Z2912,Z2912⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z5108 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1814,(R (R Z5807 u102 102) u112 112),Z1814,Z1814⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6907,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4218 u20 20) u84 84) u102 102),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u118 Z1109 118),(R (R Z5233 u20 20) u84 84),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z6063,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z3175,(R Z7233 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u88 Z382 88),(R Z4624 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1343,(R (R (R Z5308 u20 20) u84 84) u112 112),Z1343,Z1343⟩,⟨Z2347,(R Z6274 u44 44),Z2347,Z2347⟩,⟨Z3359,(R Z7702 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z646 79),(R Z4942 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1514,Z5598,Z1514,Z1514⟩,⟨(R u113 Z2622 113),Z6560,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4014 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R Z5160 u102 102),Z864,Z864⟩,⟨(R u104 Z1856 104),(R Z5871 u112 112),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z3025 63),(R Z6982 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,(R (R Z4246 u20 20) u84 84),Z247,Z247⟩,⟨(R u88 Z1211 88),(R (R Z5252 u20 20) u84 84),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2134 u106 106),Z6090,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3235 63),Z7339,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4712 u112 112) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5358,Z1394,Z1394⟩,⟨Z2364,Z6410,Z2364,Z2364⟩,⟨Z3434,Z7783,Z3434,Z3434⟩⟩,⟨⟨Z693,(R Z4983 u76 76),Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5659 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2694 u114 114) u120 120),Z6620,(R (R Z2694 u114 114) u120 120),(R (R Z2694 u114 114) u120 120)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4112 u76 76) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R (R Z5195 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1887,(R Z5987 u94 94),Z1887,Z1887⟩,⟨(R (R Z3097 u44 44) u58 58),Z7043,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨Z287,Z4426,Z287,Z287⟩,⟨Z1259,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1259,Z1259⟩,⟨Z2229,(R Z6150 u44 44),Z2229,Z2229⟩,⟨(R u127 Z3257 127),(R Z7573 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z484,(R (R (R Z4780 u20 20) u84 84) u112 112),Z484,Z484⟩,⟨(R Z1442 u84 84),(R Z5388 u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6474 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3498⟩,⟨⟨(R u15 Z726 15),(R Z5035 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5730,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6726 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4188,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1059,(R (R (R Z5213 u20 20) u84 84) u102 102),Z1059,Z1059⟩,⟨Z1942,Z6032,Z1942,Z1942⟩,⟨Z3117,(R Z7125 u94 94),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z328 79),(R Z4502 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1296,(R (R (R Z5289 u20 20) u84 84) u120 120),Z1296,Z1296⟩,⟨Z2303,Z6210,Z2303,Z2303⟩,⟨(R u127 Z3291 127),Z7649,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1494 u94 94),Z5521,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6522 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3572⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,(R Z5761 u106 106),Z1783,Z1783⟩,⟨(R u127 Z2846 127),Z6825,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z5120 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1821,(R (R Z5819 u106 106) u112 112),Z1821,Z1821⟩,⟨(R u113 Z2958 113),Z6914,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4229 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u118 (R u88 Z1118 88) 118),(R (R Z5237 u20 20) u84 84),(R u118 (R u88 Z1118 88) 118),(R u118 (R u88 Z1118 88) 118)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R Z3200 u58 58),(R Z7244 u94 94),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4640 u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1364,(R (R Z5312 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2351,Z6298,Z2351,Z2351⟩,⟨Z3378,(R Z7719 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z659 79),(R Z4953 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1518,(R Z5605 u120 120),Z1518,Z1518⟩,⟨(R u113 Z2633 113),Z6586,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z5172 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1861 104),Z5942,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 Z3050 127),(R Z6988 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z261,Z4324,Z261,Z261⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R Z5257 u20 20) u84 84),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2145,Z6106,Z2145,Z2145⟩,⟨(R u63 Z3241 63),Z7431,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4724 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R Z5364 u102 102),Z1400,Z1400⟩,⟨Z2368,Z6426,Z2368,Z2368⟩,⟨Z3458,(R Z7808 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z697,(R Z4989 u76 76),Z697,Z697⟩,⟨Z1629,(R Z5683 u112 112),Z1629,Z1629⟩,⟨(R (R (R Z2699 u84 84) u114 114) u120 120),Z6660,(R (R (R Z2699 u84 84) u114 114) u120 120),(R (R (R Z2699 u84 84) u114 114) u120 120)⟩,Z3710⟩⟩,⟨⟨⟨Z87,Z4138,Z87,Z87⟩,⟨(R Z967 u84 84),(R (R (R Z5199 u20 20) u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1896,Z5995,Z1896,Z1896⟩,⟨Z3105,Z7064,Z3105,Z3105⟩⟩,⟨⟨(R Z298 u102 102),(R Z4444 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1268,(R (R Z5275 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2237,Z6156,Z2237,Z2237⟩,⟨(R u127 Z3261 127),Z7608,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4872 u102 102) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5432,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6484,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3522⟩,⟨⟨(R u15 Z731 15),(R Z5050 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1729,(R Z5736 u106 106),Z1729,Z1729⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u120 120),Z6742,(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u120 120),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨Z139,(R (R Z4194 u20 20) u84 84),Z139,Z139⟩,⟨Z1072,(R (R (R Z5219 u20 20) u84 84) u120 120),Z1072,Z1072⟩,⟨Z1990,Z6038,Z1990,Z1990⟩,⟨(R u63 Z3128 63),(R Z7147 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4538 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1305,(R (R (R (R Z5294 u20 20) u84 84) u106 106) u112 112),Z1305,Z1305⟩,⟨Z2318,Z6220,Z2318,Z2318⟩,⟨Z3317,(R Z7662 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z573,(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),Z573,Z573⟩,⟨Z1501,(R Z5547 u112 112),Z1501,Z1501⟩,⟨(R u113 Z2536 113),Z6538,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3602⟩,⟨⟨(R u79 Z751 79),(R (R Z5071 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,(R Z5779 u112 112),Z1789,Z1789⟩,⟨(R u127 Z2852 127),(R (R Z6834 u44 44) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3980,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5136,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1845 104),(R (R Z5839 u106 106) u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u122 Z3004 122),Z6938,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨Z218,(R (R Z4236 u20 20) u84 84),Z218,Z218⟩,⟨Z1142,(R (R (R Z5243 u20 20) u84 84) u112 112),Z1142,Z1142⟩,⟨Z2102,Z6079,Z2102,Z2102⟩,⟨(R u122 Z3209 122),Z7253,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4660 u106 106) u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1371,(R Z5331 u102 102),Z1371,Z1371⟩,⟨Z2355,Z6314,Z2355,Z2355⟩,⟨Z3395,Z7737,Z3395,Z3395⟩⟩,⟨⟨Z677,(R Z4968 u76 76),Z677,Z677⟩,⟨Z1526,(R Z5613 u112 112),Z1526,Z1526⟩,⟨Z2645,Z6608,Z2645,Z2645⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4052 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z5176 u106 106),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1868,Z5958,Z1868,Z1868⟩,⟨(R u127 Z3061 127),Z6997,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z268,Z4348,Z268,Z268⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R (R Z5261 u20 20) u84 84) u106 106),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨Z2189,(R Z6127 u94 94),Z2189,Z2189⟩,⟨(R u127 Z3249 127),Z7444,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4751 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z5371,Z1407,Z1407⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6438,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,Z3465⟩,⟨⟨Z710,(R (R Z5008 u76 76) u112 112),Z710,Z710⟩,⟨(R u88 Z1650 88),(R Z5706 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2718 49),(R Z6676 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4154 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1037,(R (R (R Z5204 u20 20) u84 84) u112 112),Z1037,Z1037⟩,⟨(R Z1918 u102 102),(R Z6010 u44 44),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u122 Z3109 122),Z7103,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4458 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1286,(R (R (R Z5280 u20 20) u84 84) u102 102),Z1286,Z1286⟩,⟨Z2276,Z6174,Z2276,Z2276⟩,⟨(R u63 Z3267 63),(R Z7637 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4908 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1455,(R Z5457 u106 106),Z1455,Z1455⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6503 u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3540⟩,⟨⟨(R u15 Z737 15),(R (R Z5057 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R Z5747 u112 112) u120 120),(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R (R Z1759 u102 102) u106 106) u114 114)⟩,⟨(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u120 120),Z6783,(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u120 120),(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u120 120)⟩,Z3793⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4202 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1081,(R (R Z5223 u20 20) u84 84),Z1081,Z1081⟩,⟨(R u104 Z2006 104),Z6050,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3152 127),Z7167,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4593 u102 102) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1322,(R (R Z5298 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2329,Z6242,Z2329,Z2329⟩,⟨Z3324,(R Z7678 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4932 u20 20) u76 76) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1505,(R Z5567 u106 106),Z1505,Z1505⟩,⟨(R u49 Z2544 49),Z6548,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3616⟩,⟨⟨(R u79 Z757 79),Z5077,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,(R (R Z5792 u102 102) u112 112),Z1798,Z1798⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6844,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5146,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1851 104),(R (R Z5849 u106 106) u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u122 (R (R Z3016 u106 106) u114 114) 122),Z6974,(R u122 (R (R Z3016 u106 106) u114 114) 122),(R u122 (R (R Z3016 u106 106) u114 114) 122)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4242 u20 20) u84 84) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R (R Z5247 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2108,(R Z6084 u44 44),Z2108,Z2108⟩,⟨(R u118 Z3217 118),(R Z7283 u44 44),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4684 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,Z5350,Z1389,Z1389⟩,⟨Z2360,Z6338,Z2360,Z2360⟩,⟨Z3415,Z7755,Z3415,Z3415⟩⟩,⟨⟨Z688,(R (R Z4975 u76 76) u112 112),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5648 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,Z6614,Z2664,Z2664⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4086 u76 76) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R Z5191 u120 120),Z917,Z917⟩,⟨Z1875,Z5970,Z1875,Z1875⟩,⟨Z3071,Z7023,Z3071,Z3071⟩⟩,⟨⟨Z273,(R Z4406 u112 112),Z273,Z273⟩,⟨Z1247,(R (R (R Z5265 u20 20) u84 84) u120 120),Z1247,Z1247⟩,⟨Z2218,Z6132,Z2218,Z2218⟩,⟨(R u127 Z3253 127),Z7458,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z475,(R (R Z4771 u20 20) u84 84),Z475,Z475⟩,⟨Z1424,(R Z5384 u102 102),Z1424,Z1424⟩,⟨Z2401,Z6455,Z2401,Z2401⟩,Z3491⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5025 u76 76) u102 102) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5718 u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6690,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4172,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R (R Z5208 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1923,Z6019,Z1923,Z1923⟩,⟨(R u122 Z3113 122),(R Z7119 u94 94),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u15 Z315 15),Z4492,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1290,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1290,Z1290⟩,⟨(R (R Z2292 u76 76) u106 106),Z6194,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3271 63),Z7643,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4917 u76 76) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,Z5509,Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R (R Z6515 u44 44) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3559⟩,⟨⟨(R u79 Z743 79),(R (R Z5061 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5751 u120 120),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R u63 Z2814 63),(R Z6813 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3809⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4210 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R (R Z5228 u20 20) u84 84) u106 106),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2029,Z6055,Z2029,Z2029⟩,⟨(R u127 Z3163 127),(R Z7197 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4606 u102 102) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u122 Z1329 122),(R (R (R Z5303 u20 20) u84 84) u112 112),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2342,Z6255,Z2342,Z2342⟩,⟨Z3335,(R Z7689 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5587,Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩,⟨⟨(R u15 Z761 15),(R Z5095 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R (R (R Z5798 u102 102) u106 106) u112 112),Z1809,Z1809⟩,⟨(R u49 Z2929 49),(R Z6875 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22682 ok22682)
