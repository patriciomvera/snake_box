import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s35290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056383) (lf 801717702841729036) (lf 57349)) (node (lf 12953329809) (lf 1008892084880695324) (lf 7748515314347014651954) (lf 12953329809)) (node (lf 1908933) (lf 95668786528302) (lf 1908933) (lf 1908933)) (node (lf 7047274535) (lf 107764957872148) (lf 7047274535) (lf 7047274535))) (node (node (lf 145136138895364) (lf 3522845) (lf 945847186716147732) (lf 145136138895364)) (node (lf 129754989936780) (lf 1116999922186387510) (lf 8117513256112264724548) (lf 129754989936780)) (node (lf 50033618231379) (lf 1117024660258488432) (lf 50033618231379) (lf 50033618231379)) (node (lf 13429788193594314358860) (lf 1099000915765919782) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 26939175837705) (lf 3244363) (lf 882796790993436708) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 1008926176385433690) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 963883575726948428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582389332) (lf 1004413780866187334) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12550627467) (lf 3309941) (lf 7748515307749944885286) (lf 12550627467)) (node (lf 16980091037) (lf 8855446040869469945872) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232520916) (lf 882780300131205128) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056315) (lf 801715503818473480) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204359) (lf 8657969217) (lf 7231952416195958210572) (lf 1204359)) (node (lf 30239724199943) (lf 105564391891008) (lf 9003001997752602951730) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 102265856294970) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642341) (lf 129755190755348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885787659) (lf 3326247) (lf 129749620228116) (lf 2885787659)) (node (lf 1071961176664260774) (lf 107215269232704) (lf 8707809069770579001418) (lf 1071961176664260774)) (node (lf 8929206034056162730178) (lf 1116988373153185838) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194287) (lf 122608834625584) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 3178841) (lf 882803388063301668) (lf 5570207763)) (node (lf 1581241) (lf 6862891436130552741904) (lf 1581241) (lf 1581241)) (node (lf 104576584825608357357961290) (lf 1135043453861691468) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712114389) (lf 1062960569982378058) (lf 16712114389) (lf 16712114389))) (node (node (lf 85837127663781805736280084) (lf 3506559) (lf 846774590507466800) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241712) (lf 1116985077034582044) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 12987084341976450695200) (lf 105012755857420) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9298289549712696230074) (lf 8117369107938839773192) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 8707745985290935238668) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 131952670539843) (lf 9003074058645175894072) (lf 8486322021408760414342)) (node (lf 51132458639373) (lf 113260972589132) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638241449) (lf 122608700391460) (lf 15638241449) (lf 15638241449))) (node (node (lf 42332338626571) (lf 3424567) (lf 1098979471933243412) (lf 42332338626571)) (node (lf 11289920815357025861650) (lf 117660831105100) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6241820741) (lf 7822284280641524072506) (lf 6241820741) (lf 6241820741)) (node (lf 13577380161132323209264) (lf 1044940128856637490) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1237015) (lf 3318163) (lf 945859281344233508) (lf 1237015)) (node (lf 138001260109995) (lf 1008898685172187152) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817037) (lf 9298167936022699835476) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712130775) (lf 1099000919389798492) (lf 16712130775) (lf 16712130775))) (node (node (lf 188431) (lf 107212048007184) (lf 1062952873400696880) (lf 188431)) (node (lf 1663171) (lf 8265006121918684200988) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1004411577950584844) (lf 1876163) (lf 1876163)) (node (lf 139105067180221) (lf 7453367386077380771848) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4764917767) (lf 3293453) (lf 3221520404) (lf 4764917767)) (node (lf 10994736881380117200906) (lf 981891932828155950) (lf 8117513251714218213436) (lf 10994736881380117200906)) (node (lf 16040714439) (lf 1008922876038611028) (lf 16040714439) (lf 16040714439)) (node (lf 16040943819) (lf 129749620613156) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3522881) (lf 1098987168514752532) (lf 5301739535)) (node (lf 16376103096) (lf 1117005970372755534) (lf 16376103096) (lf 16376103096)) (node (lf 134155184283858) (lf 1080969471202000960) (lf 134155184283858) (lf 134155184283858)) (node (lf 8255332403) (lf 945863680263340100) (lf 8255332403) (lf 8255332403))) (node (node (lf 10738647176) (lf 3342697) (lf 1098993765584617508) (lf 10738647176)) (node (lf 12953559227) (lf 9150449830861283524624) (lf 12953559227) (lf 12953559227)) (node (lf 51132995575837) (lf 127556167467103) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034793) (lf 74769206771720) (lf 8658034793) (lf 8658034793))) (node (node (lf 1826959) (lf 92369916755996) (lf 1044946171204288560) (lf 1826959)) (node (lf 12027664488512300269574) (lf 8043735265026314502172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047258149) (lf 14965571604) (lf 7047258149) (lf 7047258149)) (node (lf 9445872510601273245884) (lf 828739301008375820) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 548869) (lf 1958111) (lf 891789696731316236) (lf 548869)) (node (lf 319523) (lf 1080971123422527516) (lf 7453376416366379712562) (lf 319523)) (node (lf 127556637982856) (lf 1008901985317683246) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040927463) (lf 122608834625556) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520455) (lf 3490079) (lf 801734195516096532) (lf 11342520455)) (node (lf 26941189349391) (lf 878307492936286266) (lf 8560280149878373056580) (lf 26941189349391)) (node (lf 102158438020456222141603906) (lf 7084387489496965791790) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980517101) (lf 1004411579963850794) (lf 16980517101) (lf 16980517101))) (node (node (lf 10035244958226898321416) (lf 3391821) (lf 1062942977795899428) (lf 10035244958226898321416)) (node (lf 9076653868811560468630) (lf 1135026963804553306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967253) (lf 1008922871206674508) (lf 8120967253) (lf 8120967253)) (node (lf 13724936103172250566740) (lf 1004423676470984774) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1286173) (lf 3506553) (lf 9002956955159259398182) (lf 1286173)) (node (lf 516155) (lf 9298275985030361579536) (lf 516155) (lf 516155)) (node (lf 1135028616763703452) (lf 909801897895477256) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8255332443) (lf 891787497708060680) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1335435) (lf 17249050849) (lf 7305757406889440149516) (lf 1335435)) (node (lf 10847144907794593103878) (lf 11275624524) (lf 7305793459875714990136) (lf 10847144907794593103878)) (node (lf 1053962173398212802) (lf 1080966176425508922) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1621361843598311524) (lf 134155384815636) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 9597722763) (lf 3309867) (lf 891810587452260372) (lf 9597722763)) (node (lf 35737416622097) (lf 963877535526600768) (lf 8707908148962381332554) (lf 35737416622097)) (node (lf 8929206034056095482002) (lf 8043744282121173909550) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040911023) (lf 120959097602096) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 3293529) (lf 990889780730806308) (lf 14161207443)) (node (lf 2039993) (lf 8264843985735028801552) (lf 2039993) (lf 2039993)) (node (lf 121510733439179) (lf 8265105228598277226574) (lf 121510733439179) (lf 121510733439179)) (node (lf 16443547861) (lf 1004423677276291154) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730843) (lf 105564055560256) (lf 1062947375842476080) (lf 121508719730843)) (node (lf 869299194305118368) (lf 783712102170083356) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 843877) (lf 76972189581324) (lf 843877) (lf 843877)) (node (lf 70926889558125) (lf 7453313342881852227592) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 8707754992490189996044) (lf 9463472261)) (node (lf 128104447402121) (lf 138549740404771) (lf 8117450201319434911804) (lf 128104447402121)) (node (lf 12249052438445024641036) (lf 123156577386572) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16712016041) (lf 111063492804644) (lf 16712016041) (lf 16712016041))) (node (node (lf 81000833945388945089052676) (lf 3359035) (lf 945859281344233492) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 131952334995532) (lf 12550824083) (lf 12550824083)) (node (lf 5704818709) (lf 8855301948771138011194) (lf 5704818709) (lf 5704818709)) (node (lf 16175194345) (lf 882810542942093372) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237139) (lf 3473761) (lf 1098981670956531748) (lf 1237139)) (node (lf 9224227824150620029082) (lf 783705505100316688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 8265123247394833252438) (lf 68725718605909) (lf 68725718605909)) (node (lf 16577781975) (lf 1099005865245966440) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319063) (lf 954870333050617872) (lf 945863679390810160) (lf 1319063)) (node (lf 11953940565911115702338) (lf 954848888547278876) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892547) (lf 990896930777956364) (lf 1892547) (lf 1892547)) (node (lf 141304224653533) (lf 8560181037701221892104) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 107756703219732) (lf 11208302727)) (node (lf 12550758539) (lf 1080971124630487086) (lf 8707854098070271393852) (lf 12550758539)) (node (lf 1843407) (lf 981902377785966678) (lf 1843407) (lf 1843407)) (node (lf 15772246187) (lf 860285396503117862) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3227973) (lf 1062960569982205972) (lf 9731956871)) (node (lf 65424767508519) (lf 981901280086278228) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 8855392024062220468288) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 1004423676336767044) (lf 16443662547) (lf 16443662547))) (node (node (lf 12349341832) (lf 3309933) (lf 1062977062656868388) (lf 12349341832)) (node (lf 16980091067) (lf 1008885487811264528) (lf 16980091067) (lf 16980091067)) (node (lf 105180088500219139439820828) (lf 74773166194696) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 136905775554745) (lf 846751500763037704) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 4362346525) (lf 837759151358033948) (lf 1044950569250865200) (lf 4362346525)) (node (lf 14430101703) (lf 9298113862040845713436) (lf 14430101703) (lf 14430101703)) (node (lf 7852564549) (lf 122606955347988) (lf 7852564549) (lf 7852564549)) (node (lf 1007727) (lf 1062926485121302540) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 286739) (lf 8658067577) (lf 1044912086343614476) (lf 286739)) (node (lf 1400995) (lf 95668786282531) (lf 9002902918560800620594) (lf 1400995)) (node (lf 43435877294091) (lf 837769597523804214) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040911047) (lf 115461539381268) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342520453) (lf 3227941) (lf 101158828245012) (lf 11342520453)) (node (lf 61026049810471) (lf 963877535123947578) (lf 9003056050843736145988) (lf 61026049810471)) (node (lf 102158438020456222074355730) (lf 7822284274044454305838) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211023) (lf 1098971775352168490) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 3457359) (lf 107756703318052) (lf 9731956877)) (node (lf 12953526455) (lf 1117015865977405536) (lf 12953526455) (lf 12953526455)) (node (lf 189124053827670) (lf 1008923970718318668) (lf 189124053827670) (lf 189124053827670)) (node (lf 139104664576213) (lf 1098987168514957382) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 33537319477269) (lf 3391869) (lf 9002812842170206535722) (lf 33537319477269)) (node (lf 1564859) (lf 864783497901375516) (lf 1564859) (lf 1564859)) (node (lf 778331) (lf 990896930509520904) (lf 778331) (lf 778331)) (node (lf 16980599019) (lf 1044909887320358920) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7158066364012550996100) (lf 17249018049) (lf 8560136003903971360780) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 116559507521603) (lf 8560172056890246201400) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 927847087629516864) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175145191) (lf 4228251684) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476787339) (lf 3211569) (lf 1044932977064558612) (lf 11476787339)) (node (lf 1369129474381430800) (lf 1008913531800387648) (lf 9003074072938827055186) (lf 1369129474381430800)) (node (lf 7852433491) (lf 9150666020136072118318) (lf 7852433491) (lf 7852433491)) (node (lf 62129856946281) (lf 129755190755376) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 945853788618670227) (lf 3473755) (lf 882806686598234148) (lf 945853788618670227)) (node (lf 33539064487979) (lf 819747500822282256) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 9150566958536455831630) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147479) (lf 1098993770618060882) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489084556) (lf 107213659176976) (lf 1044936275599491120) (lf 990879889489084556)) (node (lf 1153027620231119008) (lf 7084369465202851627036) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876647) (lf 860280996711710732) (lf 876647) (lf 876647)) (node (lf 114852675792889672658419804) (lf 8707691939896383438856) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1105927) (lf 3178761) (lf 9002920912068589207564) (lf 1105927)) (node (lf 1044936279962468488) (lf 864786796906020910) (lf 7453376421863937851452) (lf 1044936279962468488)) (node (lf 61028197556295) (lf 954876381975183438) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742763) (lf 115455096930340) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246859) (lf 3277117) (lf 891820483057057812) (lf 10537246859)) (node (lf 12685090995) (lf 138551552344140) (lf 12685090995) (lf 12685090995)) (node (lf 64327672045589) (lf 8855392020763685584954) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248952553) (lf 990896933999181884) (lf 17248952553) (lf 17248952553))) (node (node (lf 12282159251) (lf 3162467) (lf 1062957271447273508) (lf 12282159251)) (node (lf 35738222026781) (lf 9150368766067990708240) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 8855446081551400173658) (lf 68725718605853) (lf 68725718605853)) (node (lf 2039929) (lf 1099008059235991647) (lf 2039929) (lf 2039929))) (node (node (lf 1269911) (lf 981891930814890000) (lf 1098986069003108400) (lf 1269911)) (node (lf 97926681115943859833552900) (lf 1134992876326453276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1044957718492545036) (lf 1925283) (lf 1925283)) (node (lf 139104664527037) (lf 8560280116893024223240) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 120952453365780) (lf 11208417415)) (node (lf 12684976269) (lf 864791194952532022) (lf 8560181070686570725444) (lf 12684976269)) (node (lf 15101190289) (lf 1135024765116842070) (lf 15101190289) (lf 15101190289)) (node (lf 62129722712141) (lf 1004410480183771174) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 3162439) (lf 1062964968028782612) (lf 11745222791)) (node (lf 65424633159703) (lf 1117009268907638868) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667591) (lf 8855401031261475225664) (lf 7986667591) (lf 7986667591)) (node (lf 16846315731) (lf 1044957722250641476) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959644179) (lf 3408241) (lf 801731996492890150) (lf 3959644179)) (node (lf 1581245) (lf 8265069165716397735952) (lf 1581245) (lf 1581245)) (node (lf 123709890977949) (lf 860278797419986952) (lf 123709890977949) (lf 123709890977949)) (node (lf 136905641238713) (lf 1098953083653881864) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6510092321) (lf 89620667269148) (lf 1098999263142838320) (lf 6510092321)) (node (lf 15503777927) (lf 9298140883638609985564) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 97860763140116) (lf 16443580645) (lf 16443580645)) (node (lf 2105595) (lf 846753699786424332) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1204357) (lf 8658034801) (lf 7231925394598193938444) (lf 1204357)) (node (lf 1315106069256880132) (lf 100066833752118) (lf 8117513246216660074546) (lf 1315106069256880132)) (node (lf 50033081278475) (lf 1008906383364194358) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 122610311200788) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187977) (lf 3162407) (lf 111055640854548) (lf 1187977)) (node (lf 96218744414351) (lf 1080966176089964602) (lf 8560280150977884684358) (lf 96218744414351)) (node (lf 120410819158163) (lf 9298023799943902789678) (lf 120410819158163) (lf 120410819158163)) (node (lf 7449731119) (lf 103360468844592) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3195219) (lf 120952453464100) (lf 1204243)) (node (lf 12953526455) (lf 1117024662070427760) (lf 12953526455) (lf 12953526455)) (node (lf 67626206978123) (lf 1135026961187029068) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104933028053) (lf 1004423676739420234) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 51131384569877) (lf 3539325) (lf 7305793452179133595690) (lf 51131384569877)) (node (lf 35738222010417) (lf 963862689703706652) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827035) (lf 1044909887320743944) (lf 1827035) (lf 1827035)) (node (lf 16846315707) (lf 7231925392399170682888) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483101701) (lf 9482761497348356702400) (lf 7453367388276404027404) (lf 2483101701)) (node (lf 127005338427527) (lf 123156577935456) (lf 8707773031077955321912) (lf 127005338427527)) (node (lf 59929625469003) (lf 1008911880922333248) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905372803301) (lf 105015708942372) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3195187) (lf 945857082320945172) (lf 13624500363)) (node (lf 63225878470707) (lf 1135012670153392192) (lf 9003074085033454960744) (lf 63225878470707)) (node (lf 51132995624981) (lf 8855392018564662329398) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323242088) (lf 1004410480989077554) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1243039678521843730) (lf 3244381) (lf 1098979471933243428) (lf 1243039678521843730)) (node (lf 94905178124558541550665754) (lf 927833891879370768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 8265123246295321624660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986798647) (lf 1044957723861254236) (lf 7986798647) (lf 7986798647))) (node (node (lf 990895282853224588) (lf 837759150552727568) (lf 909830483788398640) (lf 990895282853224588)) (node (lf 614467) (lf 8264979100320919928860) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 882810539720867852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 8117414143935113560072) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 8707854071681992327180) (lf 4764803079)) (node (lf 58827831894059) (lf 927848737299611694) (lf 8117477222917199183932) (lf 58827831894059)) (node (lf 12322920488879339913230) (lf 1080977171541786702) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040960235) (lf 122610311200804) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 3408193) (lf 1044942872669356052) (lf 702640716170477700)) (node (lf 12617973938) (lf 1008919577168183374) (lf 12617973938) (lf 12617973938)) (node (lf 134704470319301) (lf 9298276008120105762874) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255348851) (lf 909834889686761540) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429905047) (lf 3342691) (lf 1044946171204288548) (lf 14429905047)) (node (lf 1423205656265465914) (lf 864770298393133072) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 68725987057741) (lf 9298276037806919712880) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034805) (lf 6789032397843495747592) (lf 8658034805) (lf 8658034805))) (node (node (lf 1237135) (lf 1080971122617221136) (lf 1044943972181000240) (lf 1237135)) (node (lf 1026937276495052932) (lf 8265069172313467502620) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 1098983321835044876) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131196) (lf 9003056017858387312648) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1122313) (lf 3326229) (lf 91262686642196) (lf 1122313)) (node (lf 12617859212) (lf 954870335600754742) (lf 8117477227315245695044) (lf 12617859212)) (node (lf 1974417) (lf 1135026964140097626) (lf 1974417) (lf 1974417)) (node (lf 13429788193594314408036) (lf 1004418176765280294) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 3293511) (lf 1099005860212703252) (lf 1187857)) (node (lf 101717107957911) (lf 1080981571400237142) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 9298167925027583557696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 1098986074036666436) (lf 2007157) (lf 2007157))) (node (node (lf 12550643867) (lf 3539313) (lf 945847186716229670) (lf 12550643867)) (node (lf 16980123837) (lf 8855391997673941401616) (lf 16980123837) (lf 16980123837)) (node (lf 139103322218709) (lf 122604673695752) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284664) (lf 846751500763168776) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15100813469) (lf 954870333855924252) (lf 9002839868166017318962) (lf 15100813469)) (node (lf 13356277897) (lf 9298275991627431346204) (lf 13356277897) (lf 13356277897)) (node (lf 16443547845) (lf 105015708942356) (lf 16443547845) (lf 16443547845)) (node (lf 2105535) (lf 945832893064970252) (lf 2105535) (lf 2105535)))))) (node (node (node (node (node (lf 90117) (lf 2023663) (lf 828739301008605196) (lf 90117)) (node (lf 15101075617) (lf 1008895937198424092) (lf 8560172053591711318066) (lf 15101075617)) (node (lf 1613961) (lf 927837192024866862) (lf 1613961) (lf 1613961)) (node (lf 7449927751) (lf 107758515421204) (lf 7449927751) (lf 7449927751))) (node (node (lf 145136608681990) (lf 3359007) (lf 1044926379994693652) (lf 145136608681990)) (node (lf 15839232140) (lf 864793387331960867) (lf 8560235113882099269700) (lf 15839232140)) (node (lf 63228026200147) (lf 1135039058768003184) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175177963) (lf 882810541734133802) (lf 16175177963) (lf 16175177963))) (node (node (lf 26940249612301) (lf 3293515) (lf 1098969576328445988) (lf 26940249612301)) (node (lf 9076653869361651925158) (lf 1080983768276009050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272597) (lf 981897974504865868) (lf 6510272597) (lf 6510272597)) (node (lf 13724936103172250681428) (lf 945864779774967878) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14698111115) (lf 3252619) (lf 8560172046994641551398) (lf 14698111115)) (node (lf 16980091037) (lf 9150593946049359642640) (lf 16980091037) (lf 16980091037)) (node (lf 1008927827197329564) (lf 1004410478170505224) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389615731) (lf 828737101985349640) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1335431) (lf 8657838145) (lf 7453313345080875483148) (lf 1335431)) (node (lf 56628540203047) (lf 105564391104576) (lf 9003056040948131495986) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 954865386858905658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044900) (lf 129749620613140) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033271307) (lf 3162411) (lf 134148203610132) (lf 5033271307)) (node (lf 1071961176664260750) (lf 927847087293972544) (lf 9002956974950468698186) (lf 1071961176664260750)) (node (lf 8043744303020015894674) (lf 8265069182209072152622) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943823) (lf 111063492804656) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3211609) (lf 891810587452260388) (lf 5570453523)) (node (lf 16711688377) (lf 7084252365015470014480) (lf 16711688377) (lf 16711688377)) (node (lf 104575551798932480008470554) (lf 8265096221399022469198) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664461525) (lf 1062972121162809418) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663781805736280076) (lf 3539327) (lf 882803388063301680) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 1134999475544096796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248821469) (lf 76972189450252) (lf 17248821469) (lf 17248821469)) (node (lf 2072701) (lf 8560090965708674318344) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 9002893890470824935436) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 131954482937968) (lf 7305793462074738245692) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 116559507521612) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081641) (lf 108864469516324) (lf 16712081641) (lf 16712081641))) (node (node (lf 42332338626565) (lf 3506487) (lf 882808885621522452) (lf 42332338626565)) (node (lf 12550856883) (lf 119859854393420) (lf 12550856883) (lf 12550856883)) (node (lf 7852499029) (lf 7896071256936496496698) (lf 7852499029) (lf 7852499029)) (node (lf 13577380161132188991536) (lf 1044957721042681906) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 3691175955) (lf 3375457) (lf 990895278289027108) (lf 3691175955)) (node (lf 138001260109979) (lf 1080956279210246160) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057755) (lf 9150666041026793046100) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130743) (lf 1062977068226936936) (lf 16712130743) (lf 16712130743))) (node (node (lf 778255) (lf 927831143100301328) (lf 1098981670956531760) (lf 778255)) (node (lf 1728707) (lf 9150449837458353291292) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 909832137485139980) (lf 1876131) (lf 1876131)) (node (lf 139105067049149) (lf 7748515291257270468616) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4765048839) (lf 3326221) (lf 97859890610196) (lf 4765048839)) (node (lf 12550791339) (lf 1008901984982138926) (lf 8560235109484052758588) (lf 12550791339)) (node (lf 13893165199) (lf 1080980470076670036) (lf 13893165199) (lf 13893165199)) (node (lf 16040943787) (lf 134153237332004) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3547567) (lf 945866977925742612) (lf 5301723143)) (node (lf 1499191) (lf 1135020366734786638) (lf 1499191) (lf 1499191)) (node (lf 134154714497220) (lf 1116998268757835840) (lf 134154714497220) (lf 134154714497220)) (node (lf 7718199347) (lf 1004418178778546244) (lf 7718199347) (lf 7718199347))) (node (node (lf 12349341846) (lf 3178861) (lf 1044956066809085988) (lf 12349341846)) (node (lf 139101174472891) (lf 9298023783451228373008) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556701) (lf 860264503768612872) (lf 68725718556701) (lf 68725718556701)) (node (lf 8121032761) (lf 74770012078088) (lf 8121032761) (lf 8121032761))) (node (node (lf 8191210140627507527822) (lf 107213659275292) (lf 1062960569982206000) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 8265096193911231774748) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852630117) (lf 105014500835348) (lf 7852630117) (lf 7852630117)) (node (lf 1056891) (lf 846753699786293260) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 90119) (lf 1958079) (lf 909804095509233676) (lf 90119)) (node (lf 352291) (lf 1116999920441557020) (lf 7748524321546269409330) (lf 352291)) (node (lf 1663051) (lf 1080959579355742254) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 111063492804628) (lf 16577798375) (lf 16577798375))) (node (node (lf 1122439) (lf 3522847) (lf 828755793682972692) (lf 1122439)) (node (lf 61026184060971) (lf 102265520750650) (lf 8707854102468317904964) (lf 61026184060971)) (node (lf 102157552558725185994768402) (lf 7822257252446690033710) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980484325) (lf 1004413778987139114) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035244966473436872716) (lf 3457357) (lf 97859890708516) (lf 10035244966473436872716)) (node (lf 1515577) (lf 1135026965952036954) (lf 1515577) (lf 1515577)) (node (lf 1549304248956272724) (lf 1080980466318344268) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139104933028083) (lf 1044943972181205062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 33537051025429) (lf 3187075) (lf 9003001991155533185062) (lf 33537051025429)) (node (lf 516151) (lf 783718704608559132) (lf 516151) (lf 516151)) (node (lf 1135030266232471708) (lf 1004413776705437704) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8255332411) (lf 909801896485978120) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1597579) (lf 17249050817) (lf 7453331359479384997900) (lf 1597579)) (node (lf 10847144912192639614982) (lf 11274911811) (lf 7453367412465659838520) (lf 10847144912192639614982)) (node (lf 981897982089117834) (lf 1116994973444538426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1621361844068098150) (lf 105014500835364) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10403029131) (lf 3359023) (lf 909824986230177812) (lf 10403029131)) (node (lf 62126769446959) (lf 981890282822516800) (lf 9003074068540780544074) (lf 62126769446959)) (node (lf 1744981) (lf 8855401021365870575662) (lf 1744981) (lf 1744981)) (node (lf 16040714415) (lf 120952655151152) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 3342681) (lf 1044932977064558628) (lf 12013756563)) (node (lf 16711688377) (lf 9150287701274697891856) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139091) (lf 9298122896727891165262) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298276040563618513108) (lf 1044950569250971730) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121506840682637) (lf 734172510832263184) (lf 1098976173398310960) (lf 121506840682637)) (node (lf 1153027620231151800) (lf 7822203199355556839452) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876645) (lf 122604942032908) (lf 876645) (lf 876645)) (node (lf 68727329366109) (lf 7748461248061741924360) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 7748542315054057996300) (lf 13221568645)) (node (lf 101166412513416) (lf 138549740724348) (lf 8560172059089269456956) (lf 101166412513416)) (node (lf 12249124504285601153036) (lf 131952670539852) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9150666052579048063144) (lf 111057050353700) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887797105876965343236) (lf 3391803) (lf 990895278289027092) (lf 9887797105876965343236)) (node (lf 16308986035) (lf 131954482479180) (lf 16308986035) (lf 16308986035)) (node (lf 7852433429) (lf 9150449853951027707962) (lf 7852433429) (lf 7852433429)) (node (lf 141303419347177) (lf 882808887433527356) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237127) (lf 3490145) (lf 909834881834975268) (lf 1237127)) (node (lf 9224227824150619963546) (lf 7822203192758487072784) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 9150566962934502342742) (lf 51133398294557) (lf 51133398294557)) (node (lf 16577781943) (lf 1099005860212703327) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319055) (lf 963859940119330832) (lf 990899676335603760) (lf 1319055)) (node (lf 11953868503918561476612) (lf 981870486714155036) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892515) (lf 1004423672578670604) (lf 1892515) (lf 1892515)) (node (lf 141304224653501) (lf 8560199052099731406856) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355786375) (lf 3490065) (lf 108856349065236) (lf 13355786375)) (node (lf 15772115115) (lf 1116999921649516590) (lf 8707908141265799938108) (lf 15772115115)) (node (lf 1974479) (lf 1008923975550238806) (lf 1974479) (lf 1974479)) (node (lf 9224444023324234301610) (lf 1004400584578973734) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 3260741) (lf 1098989367538040852) (lf 11745239183)) (node (lf 30239992635415) (lf 1008922877850550356) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151175) (lf 9150539929242110165056) (lf 5839151175) (lf 5839151175)) (node (lf 16443662515) (lf 1044942872669356095) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 3342701) (lf 1099005860212703268) (lf 1269787)) (node (lf 12685107357) (lf 1080943082922934288) (lf 12685107357) (lf 12685107357)) (node (lf 105181121517887267174711324) (lf 122604673466376) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 136905775456441) (lf 882780298318872584) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6509830173) (lf 878304192388087836) (lf 1098993765584617520) (lf 6509830173)) (node (lf 15503843527) (lf 8265105201110486532124) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 12818186260) (lf 7852564517) (lf 7852564517)) (node (lf 1007711) (lf 1098955282677137420) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067569) (lf 1062926485121531916) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 95668787241006) (lf 7748542335944778924082) (lf 1466531)) (node (lf 58829979623499) (lf 864791195288076342) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911015) (lf 115455096930324) (lf 16040911015) (lf 16040911015))) (node (node (lf 1122437) (lf 3260709) (lf 103358119936020) (lf 1122437)) (node (lf 91276186993368266130636814) (lf 981891933633462330) (lf 9003074065242245660740) (lf 91276186993368266130636814)) (node (lf 120410953392339) (lf 7896071250339426730030) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584210991) (lf 105015306240048) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940489) (lf 3490127) (lf 108856349163556) (lf 9731940489)) (node (lf 12416639145) (lf 1135030262339436640) (lf 12416639145) (lf 12416639145)) (node (lf 189124053827668) (lf 1135024762163740748) (lf 189124053827668) (lf 189124053827668)) (node (lf 16980549875) (lf 1099000917913403462) (lf 16980549875) (lf 16980549875))) (node (node (lf 33537319477261) (lf 3416479) (lf 7231970447087142141994) (lf 33537319477261)) (node (lf 1564855) (lf 92369446338588) (lf 1564855) (lf 1564855)) (node (lf 778327) (lf 990866691188293640) (lf 778327) (lf 778327)) (node (lf 16980599003) (lf 1062924286098276360) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1089541) (lf 17248952545) (lf 8707709956493916209164) (lf 1089541)) (node (lf 127005875314855) (lf 116561320149076) (lf 8707746009480191049784) (lf 127005875314855)) (node (lf 51132458688581) (lf 954868685393788992) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016103) (lf 12818186276) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624270987) (lf 3244337) (lf 882806686598234132) (lf 13624270987)) (node (lf 1369155863667154990) (lf 1080969474624847936) (lf 8707908158857985982556) (lf 1369155863667154990)) (node (lf 5704933397) (lf 7822257256844736544822) (lf 5704933397) (lf 5704933397)) (node (lf 62129856946225) (lf 134153237332016) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190509587) (lf 3490139) (lf 891813885987192868) (lf 46731190509587)) (node (lf 67624059232299) (lf 837761899331797008) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675210) (lf 9298140911126400680014) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147447) (lf 1098993765584724050) (lf 8121147447) (lf 8121147447))) (node (node (lf 990895282853224602) (lf 783715955024183312) (lf 1098979471933243440) (lf 990895282853224602)) (node (lf 1597507) (lf 7822239228152575868956) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 105012756086796) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419772) (lf 9002839845076273135624) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 8707809035685718540300) (lf 1006706695)) (node (lf 127555698237576) (lf 878307492130979886) (lf 8117459208518689669180) (lf 127555698237576)) (node (lf 12322920488879339946054) (lf 963883581229940814) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449960491) (lf 122609640030244) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731940485) (lf 3309885) (lf 909834881834975252) (lf 9731940485)) (node (lf 16443187379) (lf 954876383787122766) (lf 16443187379) (lf 16443187379)) (node (lf 64327135043605) (lf 9150539925943575281722) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 891820491177246788) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642899) (lf 3195235) (lf 1098986069003108388) (lf 14429642899)) (node (lf 68723839311931) (lf 7084387473004291375120) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767885) (lf 9298167939321234718810) (lf 53332555767885) (lf 53332555767885)) (node (lf 8121147509) (lf 630578715964833800) (lf 8121147509) (lf 8121147509))) (node (node (lf 1269903) (lf 1008895936393117712) (lf 909835981346619440) (lf 1269903)) (node (lf 15369674949) (lf 7822347314543632957468) (lf 15369674949) (lf 15369674949)) (node (lf 1990851) (lf 1062954524816015372) (lf 1990851) (lf 1990851)) (node (lf 139104664395965) (lf 8707854069482969071624) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355901063) (lf 3227925) (lf 127550328438804) (lf 13355901063)) (node (lf 15906349227) (lf 878307492667850806) (lf 8707755023276515573828) (lf 15906349227)) (node (lf 16174932113) (lf 1008926174573494362) (lf 16174932113) (lf 16174932113)) (node (lf 68727060930661) (lf 891817740720455718) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706439) (lf 3211591) (lf 1098993765584617492) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 1135023667417153620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 9298140903429819285568) (lf 5839052823) (lf 5839052823)) (node (lf 16846315699) (lf 1062957277017636932) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107389979) (lf 3457393) (lf 846767993437683750) (lf 6107389979)) (node (lf 12953559197) (lf 8855364976076177129488) (lf 12953559197) (lf 12953559197)) (node (lf 139103053766869) (lf 1004393985495842824) (lf 139103053766869) (lf 139103053766869)) (node (lf 141303956185273) (lf 74770012209160) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319069) (lf 107212853313564) (lf 1062977062656868400) (lf 1319069)) (node (lf 127008023109831) (lf 8855446047466539712540) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 105015306240020) (lf 15638241477) (lf 15638241477)) (node (lf 2105591) (lf 882782497342259212) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1335429) (lf 8658034785) (lf 7305712370893166362636) (lf 1335429)) (node (lf 1315106069256880132) (lf 102265857007674) (lf 8560235103986494619698) (lf 1315106069256880132)) (node (lf 99740291233317385855918146) (lf 1080963977402253366) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9076870068535266164902) (lf 127556167467028) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11342585993) (lf 3211559) (lf 115454224236564) (lf 11342585993)) (node (lf 131403384971431) (lf 1116999922454822970) (lf 9003002008747719229510) (lf 131403384971431)) (node (lf 133604958691475) (lf 963865983540887598) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194347) (lf 107764957872176) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 3277139) (lf 127550328537124) (lf 1543675923)) (node (lf 12416639145) (lf 1135039058432458864) (lf 12416639145) (lf 12416639145)) (node (lf 51133398212635) (lf 1080987063388209228) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980582645) (lf 1044946171204460618) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569869) (lf 3359103) (lf 7453367404769078444074) (lf 51131384569869)) (node (lf 35737953509409) (lf 981877088213221404) (lf 35737953509409) (lf 35737953509409)) (node (lf 1827031) (lf 1062924286098661384) (lf 1827031) (lf 1827031)) (node (lf 16846250203) (lf 7305712368694143107080) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 7748515293456293724172) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 123158389915744) (lf 9002956965054864048184) (lf 6715398561535624495238)) (node (lf 51132458688525) (lf 1080969474960392256) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175145189) (lf 105015977410596) (lf 16175145189) (lf 16175145189))) (node (node (lf 7453250302387237781643) (lf 3227955) (lf 990893079265738772) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 1135014321366990912) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158341) (lf 9298113876334496874550) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225898279995991999184944) (lf 1004411580500721714) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1243039678052057092) (lf 3277149) (lf 882808885621522468) (lf 1243039678052057092)) (node (lf 94905178124558541550600218) (lf 954855489643642896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 8855419056655101018196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986667575) (lf 1062970465587028060) (lf 7986667575) (lf 7986667575))) (node (node (lf 270351) (lf 864780748316999696) (lf 945859281344233520) (lf 270351)) (node (lf 680003) (lf 9150422815860589019164) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 882782499154460684) (lf 1892581) (lf 1892581)) (node (lf 139105067245789) (lf 8560136001704948105224) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 8707908114877520871436) (lf 2617368583)) (node (lf 10994520702000933650442) (lf 954870335063883822) (lf 8560199080687033729084) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 1117005968560816206) (lf 13893198023) (lf 13893198023)) (node (lf 16846266603) (lf 127556167467044) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3440961) (lf 1062957271447273492) (lf 1171471)) (node (lf 134153036562610) (lf 1008919579315667022) (lf 134153036562610) (lf 134153036562610)) (node (lf 134705007206597) (lf 954868679756578880) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679251) (lf 909834883244310596) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416376969) (lf 3178857) (lf 1062960569982205988) (lf 12416376969)) (node (lf 1423205656064114716) (lf 7822284257551779889168) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 53332555702301) (lf 105012756471820) (lf 53332555702301) (lf 53332555702301)) (node (lf 8121131113) (lf 6936606350433440595976) (lf 8121131113) (lf 8121131113))) (node (node (lf 1564823) (lf 1116999919636250640) (lf 1062958370958917680) (lf 1564823)) (node (lf 1630279) (lf 8855364982673246896156) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1098955282677751820) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345000124) (lf 9003074032256896827400) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1188959098322862084) (lf 3375389) (lf 828753594659684372) (lf 1188959098322862084)) (node (lf 15839232170) (lf 963870386754863158) (lf 8560199085085080240196) (lf 15839232170)) (node (lf 16175079569) (lf 1080987067146436704) (lf 16175079569) (lf 16175079569)) (node (lf 13429734148749317144652) (lf 990896932522786854) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9346855575561) (lf 3342663) (lf 1099008059235991572) (lf 9346855575561)) (node (lf 101717107859607) (lf 1117010368419266646) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 9150666030031676768320) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727597867123) (lf 1098986069003329604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14698127515) (lf 3178869) (lf 6936777503711955402790) (lf 14698127515)) (node (lf 139101174472861) (lf 8265105194513416765456) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709890928797) (lf 1004400582565707784) (lf 123709890928797) (lf 123709890928797)) (node (lf 1121531563521933496) (lf 882780298319003656) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1319057) (lf 963877533110681628) (lf 7231970451485188653106) (lf 1319057)) (node (lf 1908935) (lf 819750800967778350) (lf 1908935) (lf 1908935)) (node (lf 1099008067021611204) (lf 101161445556244) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2056439) (lf 1044912086343516172) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 155653) (lf 2023647) (lf 846753699786522636) (lf 155653)) (node (lf 1335331) (lf 1008913529384468508) (lf 8707746006181656166450) (lf 1335331)) (node (lf 15637979273) (lf 954858789789138990) (lf 15637979273) (lf 15637979273)) (node (lf 7986798631) (lf 122608700391444) (lf 7986798631) (lf 7986798631))) (node (node (lf 145136608681988) (lf 3408159) (lf 1098969576328445972) (lf 145136608681988)) (node (lf 1433647) (lf 864793393975787578) (lf 8707809066472044118084) (lf 1433647)) (node (lf 50033618214931) (lf 1135043456814514296) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980484331) (lf 882798991828877354) (lf 16980484331) (lf 16980484331))) (node (node (lf 82208726765350394861289480) (lf 3342667) (lf 93461709930532) (lf 82208726765350394861289480)) (node (lf 9076653869361651925142) (lf 1080983770423492698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885333) (lf 1008919572671742028) (lf 8120885333) (lf 8120885333)) (node (lf 13724918087124272316500) (lf 1004418178912763974) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14698373275) (lf 3424633) (lf 8707745999584586399782) (lf 14698373275)) (node (lf 1564735) (lf 9298167898639304491024) (lf 1564735) (lf 1564735)) (node (lf 9298167940976811344028) (lf 891787499385962504) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615707) (lf 846751500763267080) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597575) (lf 17249050873) (lf 8707691942095406694412) (lf 1597575)) (node (lf 10846928735012479320070) (lf 107215269986368) (lf 9003074055346641010738) (lf 10846928735012479320070)) (node (lf 129207314800843) (lf 963872586113663034) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044900) (lf 129757338238996) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885902347) (lf 3195179) (lf 828760191729549332) (lf 2885902347)) (node (lf 1071961176664227982) (lf 927848738507571264) (lf 8560280153176907939914) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 8855392014166615818286) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040943791) (lf 122609103093808) (lf 16040943791) (lf 16040943791))) (node (node (lf 82814444134824463330082835) (lf 3227993) (lf 909824986230177828) (lf 82814444134824463330082835)) (node (lf 1515689) (lf 702640711807500304) (lf 1515689) (lf 1515689)) (node (lf 104576584825608357357961242) (lf 8855392031758801862734) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549861) (lf 1098989372571549770) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386186381) (lf 11275624515) (lf 945853783786012720) (lf 103914386186381)) (node (lf 96718788228421268288176160) (lf 6862972507520915324956) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15101304993) (lf 122604941901836) (lf 15101304993) (lf 15101304993)) (node (lf 68727732084845) (lf 9002812823478508863496) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 7453376395475658784780) (lf 4630683653)) (node (lf 101716168335497) (lf 136350717468792) (lf 7453367414664683094076) (lf 101716168335497)) (node (lf 59929625468941) (lf 117659019165772) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905372803241) (lf 108858027065380) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42333143965709) (lf 3522871) (lf 891816085010481172) (lf 42333143965709)) (node (lf 12282388627) (lf 123156241842252) (lf 12282388627) (lf 12282388627)) (node (lf 6241820693) (lf 8043645209526441345082) (lf 6241820693) (lf 6241820693)) (node (lf 132507192107241) (lf 882810542673657912) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838659603) (lf 3408225) (lf 1044938474622779428) (lf 5838659603)) (node (lf 7010609527555859234970) (lf 1116985076229275664) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555816989) (lf 9298239993616737894484) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577880279) (lf 1062977062656868447) (lf 16577880279) (lf 16577880279))) (node (node (lf 86441664369572614215221262) (lf 927848735286345744) (lf 891820483057057840) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 9298023790048298139676) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1004413776973873164) (lf 1925351) (lf 1925351)) (node (lf 141304224719085) (lf 8560172030501967134728) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 101158828146708) (lf 9597689991)) (node (lf 11745452171) (lf 1008913530592428078) (lf 9002956967253887303740) (lf 11745452171)) (node (lf 16040714383) (lf 1117009267095699540) (lf 16040714383) (lf 16040714383)) (node (lf 16846250187) (lf 134148203995172) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3178821) (lf 990902974870536212) (lf 5301985295)) (node (lf 31339772796967) (lf 1135020368882270286) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 1135012667535753280) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896691) (lf 990899682979577924) (lf 16577896691) (lf 16577896691))) (node (node (lf 12349259912) (lf 3195245) (lf 1062970465587003428) (lf 12349259912)) (node (lf 1548475) (lf 954842291477512208) (lf 1548475) (lf 1548475)) (node (lf 68725718491165) (lf 630578720997998600) (lf 68725718491165) (lf 68725718491165)) (node (lf 113643749955258445950943288) (lf 801715503818244104) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1318945) (lf 783715955829489692) (lf 1098989367538040880) (lf 1318945)) (node (lf 12027736550504384708614) (lf 8855392004271011168284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 122606686879764) (lf 7315693637) (lf 7315693637)) (node (lf 1056879) (lf 882782497342128140) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 155655) (lf 9445859000902036996286) (lf 945832893065068556) (lf 155655)) (node (lf 417827) (lf 1134996726765027356) (lf 8117459203021131530290) (lf 417827)) (node (lf 50033081294923) (lf 1116988376374771758) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 111057050353684) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342520455) (lf 3178789) (lf 1044928579017981972) (lf 11342520455)) (node (lf 61026184060967) (lf 107214866579514) (lf 9003002007648207601732) (lf 61026184060967)) (node (lf 102158438002440724053245970) (lf 9297996778346138517550) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135039063399416036) (lf 1004423674591936554) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035244966473436872712) (lf 3359055) (lf 101158828245028) (lf 10035244966473436872712)) (node (lf 66524816023607) (lf 1080987066810892384) (lf 66524816023607) (lf 66524816023607)) (node (lf 189122443133012) (lf 1135023662652096588) (lf 189122443133012) (lf 189122443133012)) (node (lf 136905641320661) (lf 1044957722384859206) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 51129237069845) (lf 3219847) (lf 846770192460939306) (lf 51129237069845)) (node (lf 516143) (lf 819747501627588636) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 945830694914506760) (lf 1826911) (lf 1826911)) (node (lf 8255135803) (lf 945830694041813000) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1335443) (lf 17249018097) (lf 7748479264659274694668) (lf 1335443)) (node (lf 100617059377319) (lf 13087604812) (lf 7748515317645549535288) (lf 100617059377319)) (node (lf 1053955576127045770) (lf 1135009371954053178) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1621361844068098148) (lf 122606686879780) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11476770955) (lf 3506479) (lf 945853783786012692) (lf 11476770955)) (node (lf 62125695688721) (lf 981891934036115520) (lf 9003002015344788996178) (lf 62125695688721)) (node (lf 6241820755) (lf 9298122879135705120814) (lf 6241820755) (lf 6241820755)) (node (lf 8855513644349823500462) (lf 122610311200816) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 3359067) (lf 1098976173398310948) (lf 14161240211)) (node (lf 16711622825) (lf 9297861653864642740240) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 8265123242996786741326) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023543) (lf 1044957723190165586) (lf 2023543) (lf 2023543))) (node (node (lf 121508719730829) (lf 878287698908119056) (lf 882806686598234160) (lf 121508719730829)) (node (lf 9445602264933595545760) (lf 8855220867485170778140) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942181) (lf 860278797688422412) (lf 942181) (lf 942181)) (node (lf 68727329366077) (lf 8117396129536604045320) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 8117477196528920117260) (lf 13221601413)) (node (lf 127555698237606) (lf 138549740404803) (lf 8707746011679214305340) (lf 127555698237606)) (node (lf 12249124504285601103884) (lf 136350717116492) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1925227) (lf 122609103093796) (lf 1925227) (lf 1925227))) (node (node (lf 9887797112474035109892) (lf 3506491) (lf 1044938474622779412) (lf 9887797112474035109892)) (node (lf 16308920467) (lf 136352529055820) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045637) (lf 9298023806540972556346) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175177961) (lf 891816086688284732) (lf 16175177961) (lf 16175177961))) (node (node (lf 1499287) (lf 3514795) (lf 990899676335603748) (lf 1499287)) (node (lf 9224227823600260169882) (lf 7895990169053459496976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 8855446079352376918102) (lf 68725718605901) (lf 68725718605901)) (node (lf 16577650871) (lf 1099005867393450088) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564833) (lf 963877532305375248) (lf 1044942872669356080) (lf 1564833)) (node (lf 11953940561512599404548) (lf 1008892084881031196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 1044940126306500620) (lf 1990891) (lf 1990891)) (node (lf 141304224522429) (lf 8560235080896750436360) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 111055640756244) (lf 11208351879)) (node (lf 129205167055019) (lf 1135002774548742190) (lf 9003056046445689634876) (lf 129205167055019)) (node (lf 1695889) (lf 1080981569588297814) (lf 1695889) (lf 1695889)) (node (lf 1941613) (lf 860290894061338662) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3293509) (lf 990907372917112852) (lf 11745222795)) (node (lf 65424633258023) (lf 1080980469741125716) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986667603) (lf 9298113881832055013440) (lf 7986667603) (lf 7986667603)) (node (lf 16577880275) (lf 1044942878508122180) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959660571) (lf 3285391) (lf 1099008059235991588) (lf 3959660571)) (node (lf 16980091067) (lf 7822347307946563190800) (lf 16980091067) (lf 16980091067)) (node (lf 123709890978005) (lf 105012487553032) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956283625) (lf 945830694041583624) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4362346513) (lf 864780749122306076) (lf 1044956066809086000) (lf 4362346513)) (node (lf 13893165191) (lf 9298122869240100470812) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 6375735316) (lf 6778560549) (lf 6778560549)) (node (lf 909407) (lf 76969035464716) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1106053) (lf 8658067553) (lf 1098955282677366796) (lf 1106053)) (node (lf 160531180961796) (lf 95668786454574) (lf 8560199075189475590194) (lf 160531180961796)) (node (lf 50032947060747) (lf 100066833039414) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577781959) (lf 122609640030228) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342520453) (lf 3309861) (lf 107756703318036) (lf 11342520453)) (node (lf 91277957943850287122169870) (lf 1008908582051905594) (lf 8560199086184591867974) (lf 91277957943850287122169870)) (node (lf 133605092925651) (lf 8265006131814288850990) (lf 133605092925651) (lf 133605092925651)) (node (lf 7449960527) (lf 105015708942384) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715085) (lf 3539279) (lf 111055640854564) (lf 10805715085)) (node (lf 1515703) (lf 1135030264486920288) (lf 1515703) (lf 1515703)) (node (lf 1794139) (lf 1008926169741606988) (lf 1794139) (lf 1794139)) (node (lf 16443662549) (lf 990902981514461258) (lf 16443662549) (lf 16443662549))) (node (node (lf 33537050976269) (lf 3473789) (lf 8117414162626811232298) (lf 33537050976269)) (node (lf 1564847) (lf 927833892684677148) (lf 1564847) (lf 1564847)) (node (lf 778319) (lf 1004423672310235144) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 1098953083654111240) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 872488965) (lf 17248952513) (lf 9002857861673805905932) (lf 872488965)) (node (lf 100617059360903) (lf 117660831776854) (lf 9002893914660080746552) (lf 100617059360903)) (node (lf 59928551710789) (lf 963875884648546368) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915945) (lf 105015306240036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3309873) (lf 891813885987192852) (lf 11476885643)) (node (lf 1369155862660497424) (lf 1080971125838446656) (lf 9003056064037875679324) (lf 1369155862660497424)) (node (lf 51132995625029) (lf 7822284278442500816950) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926084186217) (lf 134148203995184) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1243008891726479364) (lf 3539291) (lf 1044936275599491108) (lf 1243008891726479364)) (node (lf 32439015923739) (lf 864783497096069136) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 8855401042256591503444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 7986896983) (lf 1099000918718709842) (lf 7986896983) (lf 7986896983))) (node (node (lf 8117414157133615939724) (lf 878297594512916496) (lf 882808885621522480) (lf 8117414157133615939724)) (node (lf 565315) (lf 7084387479601361141788) (lf 565315) (lf 565315)) (node (lf 942187) (lf 860285394758287372) (lf 942187) (lf 942187)) (node (lf 114852675792889672658288700) (lf 7231970428395444469768) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 9002956940865608237068) (lf 1543577607)) (node (lf 1400875) (lf 95668450983982) (lf 8560181066288524214332) (lf 1400875)) (node (lf 12322848423038629232654) (lf 981897979739455566) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8255266891) (lf 120959097602084) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537279629) (lf 3350935) (lf 945863679390810132) (lf 10537279629)) (node (lf 16443220147) (lf 963883583041880142) (lf 16443220147) (lf 16443220147)) (node (lf 121510330785989) (lf 9298113878533520130106) (lf 121510330785989) (lf 121510330785989)) (node (lf 1990771) (lf 891820484734795844) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 3228003) (lf 1044943972181000228) (lf 12282159239)) (node (lf 68723570860061) (lf 7822257235954015617040) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 9298240000213807661152) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121147497) (lf 630578717038575624) (lf 8121147497) (lf 8121147497))) (node (node (lf 1564827) (lf 1008913528579162128) (lf 945864778902454320) (lf 1564827)) (node (lf 14295801989) (lf 7896134290838605381660) (lf 14295801989) (lf 14295801989)) (node (lf 1990819) (lf 1062926485121916940) (lf 1990819) (lf 1990819)) (node (lf 139104127525053) (lf 9003001974662858768392) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 129749620129812) (lf 13356032135)) (node (lf 15906201741) (lf 100066497495094) (lf 9002902928456405270596) (lf 15906201741)) (node (lf 1974497) (lf 1080983768611553370) (lf 1974497) (lf 1974497)) (node (lf 68727060930637) (lf 1004411579695415334) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892968591) (lf 3227975) (lf 1062970465587003412) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 981902379597906006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986667543) (lf 8855446067257749012544) (lf 7986667543) (lf 7986667543)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361555) (lf 3482023) (lf 882796790993518630) (lf 10537361555)) (node (lf 16980123837) (lf 9298086833846011674640) (lf 16980123837) (lf 16980123837)) (node (lf 121510733455517) (lf 1004396184519131144) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410315284712) (lf 801715503818375176) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805813393) (lf 927831143905607708) (lf 1099005860212703280) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 9150593952646429409308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443613413) (lf 97862910623764) (lf 16443613413) (lf 16443613413)) (node (lf 2105583) (lf 891789696731217932) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1597573) (lf 8658034753) (lf 7748434228663000907788) (lf 1597573)) (node (lf 1315106069256880132) (lf 107214867333178) (lf 9002956961756329164850) (lf 1315106069256880132)) (node (lf 99739700883462732043010058) (lf 1135007172930797622) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 127550328922132) (lf 1908841) (lf 1908841))) (node (node (lf 1384585) (lf 3227943) (lf 120952453464084) (lf 1384585)) (node (lf 131403384971407) (lf 1135014320964337722) (lf 9003056051943247773766) (lf 131403384971407)) (node (lf 120410953375891) (lf 1008901980485681198) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194343) (lf 122608700391472) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 3293523) (lf 129749620228132) (lf 1812111379)) (node (lf 16711622839) (lf 1135043458626453624) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 1117015860944044108) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641205973) (lf 1044957722653294666) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85835946946058649289785356) (lf 3383707) (lf 8560172049193664806954) (lf 85835946946058649289785356)) (node (lf 70922862534705) (lf 1008898685977493532) (lf 70922862534705) (lf 70922862534705)) (node (lf 1827023) (lf 1098953083654496264) (lf 1827023) (lf 1827023)) (node (lf 16846250171) (lf 7453286321284087955464) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 8117450174931155845132) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 131952670539811) (lf 9003002001051137835064) (lf 8486322024707362447522)) (node (lf 59928551710733) (lf 1116998271979421760) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789388457) (lf 107764957872164) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3309875) (lf 1044936275599491092) (lf 1155085)) (node (lf 11289668611578869858322) (lf 113262784528460) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 46734814781461) (lf 864793388137316410) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510992432) (lf 1004418177570586674) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981046450943836164) (lf 3293533) (lf 891816085010481188) (lf 10182981046450943836164)) (node (lf 94905178124557991190806554) (lf 963862688898400272) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 9150566961834990714964) (lf 1810525) (lf 1810525)) (node (lf 16712130803) (lf 1062972122370768988) (lf 16712130803) (lf 16712130803))) (node (node (lf 778273) (lf 878307490117713936) (lf 990895278289027120) (lf 778273)) (node (lf 1614019) (lf 864776895462899740) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1004410478438940684) (lf 1925349) (lf 1925349)) (node (lf 139105067245757) (lf 8707709954294892953608) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 9003074034455920082956) (lf 4764852231)) (node (lf 10994736881380318601250) (lf 963877534318641198) (lf 8707773033276978577468) (lf 10994736881380318601250)) (node (lf 16040714443) (lf 1135020367070330958) (lf 16040714443) (lf 16040714443)) (node (lf 15906726091) (lf 127550328922148) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973575) (lf 3473729) (lf 1098986069003108372) (lf 1140973575)) (node (lf 16376070322) (lf 1080977171206242382) (lf 16376070322) (lf 16376070322)) (node (lf 1098999269653364932) (lf 963875879145537600) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679219) (lf 1004413780731969604) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416458889) (lf 3211625) (lf 1098989367538040868) (lf 12416458889)) (node (lf 1423205656265465884) (lf 7896071233846752313360) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68725987057693) (lf 14965792788) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528306077753) (lf 7231754255613330292744) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1826967) (lf 1134996725959720976) (lf 1098987168514752560) (lf 1826967)) (node (lf 56630687948871) (lf 9298086840443081441308) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852597349) (lf 12818087956) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513899808129212) (lf 76968230027276) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1188959098322862084) (lf 3391773) (lf 882796790993436692) (lf 1188959098322862084)) (node (lf 15839084684) (lf 1008906383028650038) (lf 8707773037675025088580) (lf 15839084684)) (node (lf 131956429406352) (lf 1117015864165466208) (lf 131956429406352) (lf 131956429406352)) (node (lf 13429788193594314408012) (lf 1004423674323501094) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 26939175854089) (lf 3162443) (lf 91262686642212) (lf 26939175854089)) (node (lf 135802102669479) (lf 1135024766928781398) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 9298276011418640646208) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329415253) (lf 1099000917779185732) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12550627475) (lf 3195253) (lf 9002812839971183280166) (lf 12550627475)) (node (lf 1548445) (lf 8855401004873196158992) (lf 1548445) (lf 1548445)) (node (lf 139103322218653) (lf 846751503112175624) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315186360) (lf 1044909887320260616) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1581217) (lf 981874339434151964) (lf 8117414167024857743410) (lf 1581217)) (node (lf 1630345) (lf 837765199477293102) (lf 1630345) (lf 1630345)) (node (lf 1892455) (lf 105015977410580) (lf 1892455) (lf 1892455)) (node (lf 2056431) (lf 1062926485121433612) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 286725) (lf 2023615) (lf 882782497342357516) (lf 286725)) (node (lf 303139) (lf 1080953531236483100) (lf 9002893911361545863218) (lf 303139)) (node (lf 1908873) (lf 963865989043896366) (lf 1908873) (lf 1908873)) (node (lf 6912794663) (lf 108858027065364) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907719) (lf 3473695) (lf 93461709930516) (lf 9731907719)) (node (lf 26941189349415) (lf 864793387533336634) (lf 9002956971651933814852) (lf 26941189349415)) (node (lf 63227757748243) (lf 7822239238048180518958) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175177957) (lf 1004410480452206634) (lf 16175177957) (lf 16175177957))) (node (node (lf 10035172900632860393480) (lf 3375437) (lf 909820588183601188) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 1117012567442522202) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967255) (lf 981901273039798348) (lf 8120967255) (lf 8120967255)) (node (lf 13724936101522781798484) (lf 990900776048754758) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8043618171440365453450) (lf 3449251) (lf 9002893904764476096550) (lf 8043618171440365453450)) (node (lf 532543) (lf 9150666003643397701648) (lf 532543) (lf 532543)) (node (lf 1135030266232520860) (lf 1004411577682149384) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615675) (lf 882780298319101960) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1204363) (lf 17249050865) (lf 7231970430594467725324) (lf 1204363)) (node (lf 10847144912193109418018) (lf 11274911779) (lf 7231970454783723536440) (lf 10847144912193109418018)) (node (lf 129207314768011) (lf 1008908582387449914) (lf 129207314768011) (lf 129207314768011)) (node (lf 1621357445551800420) (lf 134153237331988) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5033517067) (lf 3244331) (lf 882803388063301652) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 954870336271843392) (lf 8707854105766852788298) (lf 8781505959233624260750)) (node (lf 8929206032956583854226) (lf 9298113871936450363438) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911055) (lf 115461539381296) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 3277145) (lf 945853783786012708) (lf 12013723795)) (node (lf 16711622825) (lf 7822122127965194256400) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 8043744299713359953998) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549845) (lf 1098989367538212938) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572230797) (lf 107215269134371) (lf 990889780730806320) (lf 121506572230797)) (node (lf 96718788228421268019740704) (lf 7084333436405832597532) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1153045214564941984) (lf 105012755988492) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727732019293) (lf 7231952413996934955016) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 8560181039900245147660) (lf 4630814725)) (node (lf 128105521160359) (lf 136352529449080) (lf 7748515319844572790844) (lf 128105521160359)) (node (lf 12249124504285601153092) (lf 119858042454092) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175145129) (lf 122608834625572) (lf 16175145129) (lf 16175145129))) (node (node (lf 9887580933094851559428) (lf 3277113) (lf 909830483788398612) (lf 9887580933094851559428)) (node (lf 16308953267) (lf 123158389325900) (lf 16308953267) (lf 16308953267)) (node (lf 7852433477) (lf 8265006138411358617658) (lf 7852433477) (lf 7852433477)) (node (lf 16175194349) (lf 1044940129259290680) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838921751) (lf 3440993) (lf 1062952873400696868) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 1134999474738790416) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294605) (lf 9298276022413756923988) (lf 51133398294605) (lf 51133398294605)) (node (lf 16577880247) (lf 1062977070374420584) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319067) (lf 954852740864573456) (lf 909834881834975280) (lf 1319067)) (node (lf 55531042086981) (lf 927827290380402716) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1004418175020449804) (lf 1990887) (lf 1990887)) (node (lf 141304224719069) (lf 9002893888271801679880) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 103358119837716) (lf 10134560903)) (node (lf 15772016811) (lf 1080959579020197934) (lf 8560280145480326545468) (lf 15772016811)) (node (lf 8781650092016033906830) (lf 1135023665605214292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 134155384815652) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3195205) (lf 1044946171204288532) (lf 9731956875)) (node (lf 31339772796951) (lf 963886881576763476) (lf 31339772796951) (lf 31339772796951)) (node (lf 134155184283844) (lf 8265096213702441074752) (lf 134155184283844) (lf 134155184283844)) (node (lf 16846332147) (lf 990899676537126980) (lf 16846332147) (lf 16846332147))) (node (node (lf 101165808402568) (lf 3244397) (lf 1098999263142838308) (lf 101165808402568)) (node (lf 12685107357) (lf 963849490866470928) (lf 12685107357) (lf 12685107357)) (node (lf 105181121531399715726983244) (lf 1004379691844468744) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 136905775554793) (lf 828737101985120264) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2214830097) (lf 819744752848519196) (lf 990907372917112880) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 9150539909450900865052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693605) (lf 105014769303572) (lf 7315693605) (lf 7315693605)) (node (lf 1056863) (lf 909804095509004300) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 155659) (lf 2105473) (lf 990868890009862156) (lf 155659)) (node (lf 1368227) (lf 1135014318951071772) (lf 8560181060790966075442) (lf 1368227)) (node (lf 58829174317131) (lf 1135002774884286510) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638257831) (lf 122609103093780) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907717) (lf 3195173) (lf 1062942977795899412) (lf 9731907717)) (node (lf 25841409253391) (lf 954870335869190202) (lf 8707908145663846449220) (lf 25841409253391)) (node (lf 102158438020455122562727954) (lf 864786791067549742) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1957999) (lf 1044940128319766570) (lf 1957999) (lf 1957999))) (node (node (lf 10035244966473436856328) (lf 3408207) (lf 103358119936036) (lf 10035244966473436856328)) (node (lf 171531867463734) (lf 1080987068958376032) (lf 171531867463734) (lf 171531867463734)) (node (lf 189124053745748) (lf 981902372551442508) (lf 189124053745748) (lf 189124053745748)) (node (lf 16712114419) (lf 1062958370959122502) (lf 16712114419) (lf 16712114419))) (node (node (lf 51129237069837) (lf 3375485) (lf 6936777505910978658346) (lf 51129237069837)) (node (lf 1581247) (lf 837761900137103388) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 1004418174752014344) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 990866690986606600) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597587) (lf 17249018081) (lf 8117414146134136815628) (lf 1597587)) (node (lf 96218610196615) (lf 116559507521571) (lf 8117450199120411656248) (lf 96218610196615)) (node (lf 1053962173196812426) (lf 105564391178304) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905372803303) (lf 105014769303588) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3522863) (lf 990889780730806292) (lf 13624254603)) (node (lf 62126769446929) (lf 1008911880586788928) (lf 9003056058540317540434) (lf 62126769446929)) (node (lf 5704933445) (lf 8855446057362144362542) (lf 5704933445) (lf 5704933445)) (node (lf 1974385) (lf 127556167467056) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 3391835) (lf 846777889042399268) (lf 14161436819)) (node (lf 1531963) (lf 783718703803252752) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 8855419053356566134862) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121147507) (lf 1062964968028889170) (lf 8121147507) (lf 8121147507))) (node (node (lf 846764701413228684) (lf 92369916657680) (lf 891813885987192880) (lf 846764701413228684)) (node (lf 1153027620231151776) (lf 9297942725255005323292) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 827459) (lf 1004393985764278284) (lf 827459) (lf 827459)) (node (lf 68727329235005) (lf 8560117987306438590472) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 107761535877253) (lf 3383707) (lf 8707773006888699510796) (lf 107761535877253)) (node (lf 127554691580040) (lf 837765199141748782) (lf 9002893916859104002108) (lf 127554691580040)) (node (lf 1695823) (lf 138549740404812) (lf 1695823) (lf 1695823)) (node (lf 7315742795) (lf 115461539381284) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940491) (lf 3178813) (lf 1062952873400696852) (lf 9731940491)) (node (lf 8929061901273685835922) (lf 138549404860492) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 1008908577555447866) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248952557) (lf 945860937725395004) (lf 17248952557) (lf 17248952557))) (node (node (lf 1761431) (lf 3539297) (lf 1044942872669356068) (lf 1761431)) (node (lf 1548349) (lf 8264925050528321617936) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 9298167937122211463254) (lf 51133398229021) (lf 51133398229021)) (node (lf 9150697582724241866934) (lf 1099008064269221996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1826977) (lf 981874338628845584) (lf 1062957271447273520) (lf 1826977)) (node (lf 11953940565910645915652) (lf 1116978477548535836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925315) (lf 1044912086343999500) (lf 1925315) (lf 1925315)) (node (lf 139104664527069) (lf 9002956938666584981512) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355835527) (lf 3391763) (lf 115454224138260) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 837769597188259894) (lf 7453376426261984362564) (lf 8633913991695749628042)) (node (lf 16175079631) (lf 1117010366607327318) (lf 16175079631) (lf 16175079631)) (node (lf 68727060930667) (lf 882810541465698342) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706443) (lf 3342661) (lf 1044950569250865172) (lf 13892706443)) (node (lf 65424633258007) (lf 1080980471888609364) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839151127) (lf 8265105220901695832128) (lf 5839151127) (lf 5839151127)) (node (lf 16577880243) (lf 1044942872669577284) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107144219) (lf 3375473) (lf 7231889380094826070054) (lf 6107144219)) (node (lf 139100906021021) (lf 7896134284241535614992) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218715) (lf 74773166325768) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956283577) (lf 1044909887320129544) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6509830161) (lf 878307490923020316) (lf 1062970465587003440) (lf 6509830161)) (node (lf 15503909063) (lf 8265123215508996046876) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 14965669908) (lf 15906709733) (lf 15906709733)) (node (lf 115457138689183988937637950) (lf 801717702841630732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1138821) (lf 8658067521) (lf 6936777489418304241676) (lf 1138821)) (node (lf 160535408844834) (lf 107214062026798) (lf 9002920932959310135346) (lf 160535408844834)) (node (lf 58829979639883) (lf 954863187835650102) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 120952655151124) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342585993) (lf 3326245) (lf 108856349163540) (lf 11342585993)) (node (lf 91277957943850287122137102) (lf 1008913531397734458) (lf 8707773038774536716358) (lf 91277957943850287122137102)) (node (lf 133605361361107) (lf 9150449847353957941294) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449927727) (lf 105015977410608) (lf 7449927727) (lf 7449927727))) (node (node (lf 720655664502898824) (lf 3162451) (lf 115454224236580) (lf 720655664502898824)) (node (lf 16711622839) (lf 1117024659922944112) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 1117012562409111628) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104933028069) (lf 990902975072010314) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 51129237020685) (lf 3506557) (lf 9002857878166480322602) (lf 51129237020685)) (node (lf 1581121) (lf 954855490448949276) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 1044909887320481800) (lf 1843423) (lf 1843423)) (node (lf 16846315739) (lf 6936777487219280986120) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1409359877) (lf 17248821441) (lf 7305793435686459179020) (lf 1409359877)) (node (lf 127005875364007) (lf 119858043052122) (lf 7453376419664914595896) (lf 127005875364007)) (node (lf 42336231399437) (lf 981890283158061120) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 122607492284452) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624369291) (lf 3162419) (lf 909828284765110292) (lf 13624369291)) (node (lf 1466419) (lf 1116999922857476160) (lf 9003074078436385194076) (lf 1466419)) (node (lf 64327672045651) (lf 9298023804341949300790) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129722695729) (lf 882810542271004722) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10182981046450943836164) (lf 3178845) (lf 1062950674377408548) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 92368641032208) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 9298122900026426048596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986896951) (lf 1044956066809110620) (lf 7986896951) (lf 7986896951))) (node (node (lf 990895282651873420) (lf 819744752043212816) (lf 891816085010481200) (lf 990895282651873420)) (node (lf 581699) (lf 7822257242551085383708) (lf 581699) (lf 581699)) (node (lf 942115) (lf 860288693293219852) (lf 942115) (lf 942115)) (node (lf 114852675792889672121417788) (lf 7305757404690416893960) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 8560280119092047478796) (lf 2617319431)) (node (lf 32438747488267) (lf 107214061273134) (lf 7748542341442337062972) (lf 32438747488267)) (node (lf 12322920488879339945998) (lf 1008919577503727694) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7181262891) (lf 120952655151140) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3375425) (lf 990899676335603732) (lf 10537246853)) (node (lf 16443220153) (lf 981897981551394894) (lf 16443220153) (lf 16443220153)) (node (lf 134705007206611) (lf 9298167921729048674362) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986913395) (lf 1004411581708681284) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642887) (lf 3309923) (lf 990902974870536228) (lf 14429642887)) (node (lf 68723839311901) (lf 9297996761853464100880) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767837) (lf 9298276029010826690656) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926621122665) (lf 630578717843881992) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1826971) (lf 1080953530431176720) (lf 990900775847247920) (lf 1826971)) (node (lf 15369543813) (lf 8043708243428550230044) (lf 15369543813) (lf 15369543813)) (node (lf 8929278100447367282850) (lf 1062972117002059788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131228) (lf 8707908112678497615880) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7305658333200028598407) (lf 3293461) (lf 134148203511828) (lf 7305658333200028598407)) (node (lf 15906349197) (lf 107214598144054) (lf 7748542345840383574084) (lf 15906349197)) (node (lf 1843345) (lf 1117012565630582874) (lf 1843345) (lf 1843345)) (node (lf 110016824881924623630630988) (lf 945860936248999974) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7600842263877932630150) (lf 3260743) (lf 1098999263142838292) (lf 7600842263877932630150)) (node (lf 101717107957927) (lf 1008923977362178134) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 9150593972437638709312) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 1062972120760156228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537361547) (lf 3506545) (lf 891803990382477350) (lf 10537361547)) (node (lf 12953559197) (lf 8265096187314162008080) (lf 12953559197) (lf 12953559197)) (node (lf 139103053766813) (lf 74773166424072) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445854497302812360888) (lf 828737101985251336) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12953329821) (lf 927848736091652124) (lf 1099008059235991600) (lf 12953329821)) (node (lf 1630405) (lf 9298167905236374257692) (lf 1630405) (lf 1630405)) (node (lf 15906676933) (lf 122607492284436) (lf 15906676933) (lf 15906676933)) (node (lf 2105567) (lf 909804095509135372) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1138823) (lf 8657969249) (lf 9002812825677532119052) (lf 1138823)) (node (lf 1368103) (lf 105564391079971) (lf 8560280139982768406578) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 864793394311331898) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 127558314950676) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3309863) (lf 127550328537108) (lf 1138699)) (node (lf 855780147877691534) (lf 105564055633984) (lf 8560235117180634153034) (lf 855780147877691534)) (node (lf 133605361344659) (lf 1080959575597350958) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194319) (lf 108864469516336) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3342675) (lf 134148203610148) (lf 3422724115)) (node (lf 12953526441) (lf 756690508969115664) (lf 12953526441) (lf 12953526441)) (node (lf 50033349713947) (lf 1135030259721961548) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114405) (lf 1062960575552520266) (lf 16712114405) (lf 16712114405))) (node (node (lf 85837127537679366701088780) (lf 3408255) (lf 8707746001783609655338) (lf 85837127537679366701088780)) (node (lf 96716463925156082222497824) (lf 1080956280015552540) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1843297) (lf 1099000913752653832) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 7748434226463977652232) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 8560172032700990390284) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 131952670957680) (lf 8707908139066776682552) (lf 8486285992611741450374)) (node (lf 59929625468997) (lf 1135012670488936512) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712016101) (lf 107758515421220) (lf 16712016101) (lf 16712016101))) (node (node (lf 15944059559947) (lf 3326259) (lf 1062950674377408532) (lf 15944059559947)) (node (lf 11289920813158002606098) (lf 116561319460940) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135158293) (lf 7600923351756606799930) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323242032) (lf 1004423675128807474) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1243039678521843716) (lf 3342685) (lf 909830483788398628) (lf 1243039678521843716)) (node (lf 102816351084699) (lf 981877087407915024) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817045) (lf 8855446078252865290324) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130791) (lf 1098999263142862940) (lf 16712130791) (lf 16712130791))) (node (node (lf 221199) (lf 89619861962768) (lf 1044938474622779440) (lf 221199)) (node (lf 1630403) (lf 7822284264148849655836) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 891789698409218060) (lf 1990885) (lf 1990885)) (node (lf 139105067180253) (lf 9002857859474782650376) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 91262015537172) (lf 2617434119)) (node (lf 10994736874783047434250) (lf 981880387217866798) (lf 9002920938456868274236) (lf 10994736874783047434250)) (node (lf 13893197967) (lf 963886879764824148) (lf 13893197967) (lf 13893197967)) (node (lf 15906726059) (lf 129755190755364) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 3506497) (lf 1044943972181000212) (lf 3154255887)) (node (lf 16376103090) (lf 1080977173353726030) (lf 16376103090) (lf 16376103090)) (node (lf 120960574963908) (lf 1008911876090331200) (lf 120960574963908) (lf 120960574963908)) (node (lf 7986896947) (lf 945863686705791044) (lf 7986896947) (lf 7986896947))) (node (node (lf 101165808402568) (lf 3309929) (lf 1044950569250865188) (lf 101165808402568)) (node (lf 12953559227) (lf 8265006115321614434320) (lf 12953559227) (lf 12953559227)) (node (lf 68725718556749) (lf 107764958093380) (lf 68725718556749) (lf 68725718556749)) (node (lf 8121131065) (lf 8559919828922833928200) (lf 8121131065) (lf 8121131065))) (node (node (lf 1564815) (lf 1135014318145765392) (lf 990902974870536240) (lf 1564815)) (node (lf 12027736550504854511682) (lf 7896161312436369653788) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258181) (lf 6375637012) (lf 7047258181) (lf 7047258181)) (node (lf 9335178535360133824700) (lf 76969035333644) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1188959098322862084) (lf 3490077) (lf 909818389160312852) (lf 1188959098322862084)) (node (lf 129754989936780) (lf 1080963977066709046) (lf 9002920942854914785348) (lf 129754989936780)) (node (lf 1728595) (lf 1135030262674980960) (lf 1728595) (lf 1728595)) (node (lf 13429788191944845590604) (lf 1098983323579875366) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 18143082815497) (lf 3195211) (lf 846767993437601828) (lf 18143082815497)) (node (lf 135801968418983) (lf 1008926174237950042) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 954876376337989708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727597867093) (lf 909835982755938374) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698111123) (lf 3277173) (lf 8117414160427787976742) (lf 14698111123)) (node (lf 2072765) (lf 8265123208911926280208) (lf 2072765) (lf 2072765)) (node (lf 139103053717661) (lf 882810539452432392) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410180968632) (lf 765686706665242632) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1843361) (lf 981891931620196380) (lf 7305793456577180106802) (lf 1843361)) (node (lf 15637995657) (lf 864786797241565230) (lf 15637995657) (lf 15637995657)) (node (lf 7047274567) (lf 122608163454996) (lf 7047274567) (lf 7047274567)) (node (lf 2056415) (lf 1098955282677268492) (lf 2056415) (lf 2056415)))))))
set_option maxRecDepth 524288 in
private def p35290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132c26390d4894b0f0c252507da0fa42042699180a0fb12fc25d907ca7fb053c8c453fb83d6253c0d0888191c622029fcc1730f1a120429253f78f2a0d1a9fac5090a0a31aa9f9c69d0d36175a9f8c393029a0c024c2c98713094fbe307864aa0a310d42219050a7db43742599286a7d71fcc3fd87d6a7d30ed4022813b12aa0f3a252c6f509494f9e1e183bd09c54f960bb80d1035d4f8e41386890fb146262cd874907de13fa842d085231212f48c351eba3a2428c25e91eaa7c307fc0b144a5825e12929efc3c10cd2175a9eec59703fe20a42d3434987220d229edc4a70942054c27f53d983fe169a9ebcceb27ab07cc0e881b2a7a74f349e8c06904814f3e2cc859b09414f3630b861310194f2e1318346857f083415f4ceb83e6057a64bc2ad192d334e5f38cd306a233aa9e4c79506910eb641583aca78f0f0c25253c58bfe016431493c38102257e4af88579282215a9e0c20f0c1e08f2976c38f03fa0dd41d648aba5da22aa9dfc0df052d212e30286df05da16e4115884b12b10d2e1c8834aa77b0e443ca834a854b0e5415253bb871e07dc1d453b98bbe18a29dbc6510cae49f29dac2a127631aa435285d6a75f13ac28743cb876a0f2a82cc20b01420982820c40908c20fd21d8c837076140f69d79041207a10d482c5041a75e4ec42199040a767177c1e753b188724ebe827904d087e40e29d6c7fb0fe21df29d5c8130f694ea60a784fca51710ec21b928aa74f01049cf53a5838e4e8e0e88160a743082c0538260a73f17941e848ed928223b29cec1c703a2059a9cdc121008612fc98692c9a60a04ea43bc94110ed2556477887991aa21e2453c619259122762f7860f26b921a61c7883704060eb20a1c1ef103e163c349838d01be0cbc4a18949133a25d444188ab133621a44b99397052e042c08686bf0d8209543008057014200d432885db04c222a44538941130621144aa889d002616e411581430e6e07143f7816b0f020d2a9ccc83704060eba9cbc693071a0ab406f8294a72b204c3c286750a9a1edc35f93939322264c4b8437b86f64e4641583aea71f205c1d1538d8b1e207c2d0538b84020eba9c4c5e3270f00e410c5385914622329c1c6dd0996047c09d82bf116e21c29c0d35d104a20329bfc3bf0b3a166c1fa537d8ed61dcc406537b899604ea9bcc0a704bd22de4c588b6a6ef4ddc2f585e725254dde8a885e322a505a62eb870b0d1905960b281c902d14dd609784a885e70e2c179537390a6239a9a3c387268d4dc601d83cca6df0bdc964536d815e10aa9b5c17b02ee10aa9b4c8d726cf267445553658b1e16840cf9363928a21f64c9887ca6c3053c0b3535fa5da24329aec7910f1e175a11fc20f047d4d6e057842ca593083c9645359871e0ec29abc5f10ee2192a9aac1bf02154d4e0b78526a6a302bc217534f8f2e125c29b534d87061f7a9a5c58f03e24d1c2d0934991be252e4a6894aa68f07c41d353458f1a05cc19c534387221e7434d880ca683165c2bd85a683731c643ed41b7836e071c0dc532b8b724cac33f533f89a6047c09e533d8c0e018c1f2533b83f6059a99cc219266f01fc99ac88f10a7263442953338226036210dc207111a086a3bfc79510191dee3bf87f30ef519f633e933192ce2242997c7ab088a19fa996c83d11c94cae4b1898b12a14ca63d584d10e0d4c9e255813aa64b081c01f821ca647193c33d532183e6058a98fc3cd0cfe4c7647489679306259a98dc7ad0e0d4c663a68159060923f647e898b11c94c5e0cb80cca62b23f44c5888ca62717a402284d307a14c462e985bf07b14c3e25f812102794c362f5821ca6171d340ac84fca61304344c8899310cd4c1e09e9305912621d64b68874a6070714497899311094c0606692ff91fa262c42d52fd8ece1db440652fb8d420a9297cc7930a6d4bd61e092f48d03183c12382fb00e2090233ec6810b5619f297bc64f087219fa97ac669017210b2979c5b30c514bc63ce8346a5c303f401c803720c122861ca82a28fc3167435584668fbf1f7c3f887e08013002400192e09097212c45048f9928223e2977c7ef0d82266c976c99d12dd23c64c588fc907b20f44784007800e00043008228921725d448551078ca2193c88348a39316228a975c8f311fd4ba632892dea5cf10e48e5519b829e078a48dc6510c9e466a421c84312354b962ff83e292bb18a441fc83f12b923ce41f88f2a5c71d6c80a52e18c9e107a45cc75b0c51226e44d898d11714b7e4b1867ea5bb19fc47e898b12c5240e4c6889a853f0e5414f4847908e240a96dc89b131a229244cc98b11314b664c188a6a5af180431452d5821e4b4e4a492d192ea21a20abc15302ae00c20aac15502a200c2967c14b029200c21d7c38f075d4b363c9817b0a6d4b2e06f82a902194b2603a8240909f23244ce898e874b0e1c1d2484d8d26207c2c880df03de16844a18949109e2134496886912e6149c085843d0d7d48e60bb817b085d48ae9649239088648aa964c43d086e48ca963c44324894b160e581d303690866103821894d326d455a89bd055a294a4dac9b514d20aa44ec49b585560abc4da52c380da01c40f14b5185560abc5a852c1809a0f62876c4af098243b295fc3b509920f2a7a9d2bd1ea600d401c8fdc9ea74af47b0803f1ea54af601b803d00863d5295dc1f10745) (ReplayFast.packedGroup 6 0x5156a2a947f92f21afaa2ec675102615940b78785081a1edca2e8526a8fb21f4442547b8f6e51e64408998a8ef05cc2935475a59e0582a39c26f04f951c612a827ca8df072c0ec8160a8db0534183546b80d208faa16d42d0b414d569aa81a2a8d3183c11f546782f614e2a32c4930a65518e0df94618d22115aa2fc7850a4d517646a8996a8b725dc3605459830a1e7c29c46c3900613fa35ec6c30fca1af2a2bc1eb0b4151560f4945390420e92a28c86b11bd513e07588a0a89b15f4a1e544b90460e92a24c823074a4d269a485a0a88f05340b1544581c2115aa21c9730d8151060d193630b4150fe3c9853892f323844bc543d83f2169aa1dc5a12873252c4bb54378d422282a1ac6ab114147ae84091eaa867210c47554318f0a1492a17c96d12ad50b63db896d128950aea1392d302190ec61c783b0a85323b4443542183ee4d62033c06500ce078aa0bc5ef0c954ffe0fe9358a5ab4b54a1353f9838a254a9f6c10b0d7e21b44bc53db8bd2504a9e9c5ef27dd4f2e1f484fea77f1e144c553b5a22217a488f53b381da0a7a9d3c6a105414e7e3da85e30f6d050e1c88142a7370f0c9ed41698bea05a298fc3b5263d21362a0884c8547083c151538f841e5082425c20910954e0e1ca93b4a6f7083c9e95379841a4e0a9b2c1eb26c94dc601c9338a6a742049f6534b806e4dea994c5e326514cfe2f5931aa65f178c997530d870e4d2a972c391282d4b2e2cb93fea57f16449fc528b887a4a2a95dc443274d268e01d93b293430e349df499f872a4f2a44ec20f113926761c3938e9337081c9cd4993876a4e7a4c8c3b526e1263632b9378931716449a94983876e4b924bfc043261925d6022933e837320940dc494d8bc2086215ec20d057908561038214874f0e1c1d34295871a0a5212ec20b04b90986105826084bf082c12f44238772108a4a0c1ed259516862c785a087bf0edc1ef43e5876e0f9217ac38b05e908ae104822a844f08241134229841208a2112c20904490a5e1c6829685270e34149441f8772107a10bc207042d096e105825a858308341604933870e4aea1d1c38707450e861c383a0873f0e1c1cf43cd876a0f32471c045257d0f261da83c887a30ed41e8448d877612321f0c3b707c10f8e1db83e287cf0edc1f3448987761222248c3bb0921122e1dd848a8a47164429145278b22149a22bc59508ad14862c8852090df238c43748e191c62382462c8e3118922be47188ae90db238c43641c5929a071243fc94d10fd244e4a6891291ab2534499486b929a21aa009c8d50025225e46a889690c72354431485991aa216245fc8d5117d21164a08844927b250449e4929928224a2430c94110c124764a0891c92e725d44b9491192ea2442092c993024925b64c98990925f264c497490993262422465c993119525464ce895090932674424492d933a24b2486c99d121923264ce88c892b325b44bf493b92da24ea493c96d124d23464b688d0918f25b44634939930624e2480c983120122ce4c188b290bf260c42f4923931a248a458c98d1161222e4c5888a9077262c41d49179316245a3f7c9a30fdd255e4cf87ee92a726843f7495193361fba2dcc9530b71222e4a885b8911325642dc488792ae16e20e2c8890389220e44381c490df222c0e2484991060712092c86f0249004e4248012908b211400948419082004a41dc83b0025087610385e304390cf61c4833c86730e2419c433b87120cea292c5910a4911562ca845488a7165422944598b2a116220ec3b9083910861dc842088370ee420d448f8776123a876c4c921d9502e1de940aa7ef0e449fb52f98b324be21d6c38f07590ec610183b0a7b3165c9ec53d1841e4f42960c3bd25814ea62cd93a8a7bf08449ef53c987224f22976c32125d94dbe30c936ea84f07bc9c6542590464d1a9d0c65727414dae1e0936aa6db0f049b653758dea4dd29a8c3c126a14c4e1da9312a847179c992534183f24d029a2c38926894d6e1e0935aa67b0edc99e5311809a4c429a7c599269d4bee1ca92faa5e30e4497852cd8aee4b32150c39505410a9e1ca82a688cf167423345338b3214ca1ecc3bd07b110c61e0843088570f042154429878210a2181c39306050c1e1c9830686130e4c18444a1878612821a6c39106990d1e1c88346868b0e441a24241841e090211ec20f0479090e107824289530f0c25444a38786128a11dc20f047514062cd850089ff166c27f44fd8b3613f2180c39306010c161c98304859f084c167426f842209ba1fac3bf07e910b61e0842c885f0f0421744a78786129a27cc59b09f113ee2cd84fa87570e3c1d543a9871e0ea22d3c5970b4d14ee2cc853a8a6f166429b45358b3214d229cc5990a7148e61e09238a80f0efca035401863a50029e7c3c3279d0dee0fb837aa617166c985531987264c62340c20f0d010a8e11d82410c260a8aa10c8a70482183c204541f8a5a078a442c8850389507602283cea83704f44c3c955079d23064c388c0a8331a84369541784c60d12a0ac179035d504e3829411879e23b44c05085823e4fa283ed07d2109503e0fe83aea81b21dc4c0540b8bee0f62a04c06900ea1022a03c0750c320fd2a02c2130f2a1e3c167540381e203b401843cf876a0f3aa00c3930e86053418253ff8af2169a8c0d09d237a065480750818962)) (q (ReplayFast.packedGroup 6 0x553e349954eab470e243c38950aa6b20840f682af290d527e1e4949f043154c6108820f0541538e41686450da5537e37994de999b1e1c3db4cc98062500ca984cc580860852426c2ad109932fe06281e7034532f645082a504ce08c42eb4bb583fe053c2d389478fe613fa043c6f9010e2ed43908ccb128e331c65e8475199132f62bc8ccd0ada33143c28811197a14f433a87b1132e23544c5840d08d232fa4a3c94719792a1e30e86b72a6a10224a3c721128e2a1c5a94cc381ca538a543cccb03f602640b0814f0a0e330a541c14f02c1251e0438bb50e42332c26b86f9095603144a38cc90e4e2ed40f5853d103616844a48973128a25b4484859f150e2a0c66685870cea1ec4225844d0f021fa432a878308161ae429d86210c3e05ac445936511ca50724a3c087176a07ac29e87211996206c2d0894512da2424062859f09ae1be43938ccd0b0e251c33687b108961e04205853b038e07440b18985864a307a4a3c087176a07ac26b853d0df22a14544881b0b42251c4a4898525a2568c185816500f2041c06d80e101be32fc644869f25f6228413387150e52175c1188c1eab47568c40d87650a0e187466193a92b4b1fcc40186d2ab471cb439893a91985021e0f9857b198e15fc6668575198a0d3c37c95a700f21e1440a853d150a2a24ad19591128a25244b692d10f62021c5a994fb017a069cad2810701b6038406f8cbf191216741ca81e2810f4f9406a9575010d569e0b0814f19861c842838ccaab4b4f9406b92ceab472a1454481e503de4f945a980d52aea06bc04393a4ab4307f41d4559f8102567699a8218ab3706143cf8536ab33039c0748030811f20bca1e4087811e021c0185597a8a20e9aacac16d0f0e0ce2ac9c36d2779564640a85430b41563e1bb83aeaa1b07bca86558d8e76051c17a558b8aca51ea100c321040155ee44b888884030804abd55898bda0f3aa3dc35528f5561e3c3942cab0b04b4018558382aa00c41628304ab030b241a4557f82ae13faaafc1eb2abd55f639982f4aaf70dc41d4524189ae14ea91fd241247e1d7c95c52418eb61d8c920557982b21402abbc785285955d60ba81aeaae740f4945927908864a9a096c12d0252078aab8c4990b0d52c66148c8329622e7a5f8c5590ab615045f8556f892613e2ab6cc4f184252c45c9556b8ab2156c2a98be8aad30dd49c8556782f20d9c0d75565872205e40f1556382f20d2aa9ec1472a79232e46588d8852b4da414a54f386de53caa25c1f1289551de3c69476aac307b49cb882126ce235c1d3555f82da1e342a2833b2a66068aaaec1e710260314a8454f592a253d29aac1e710d621fc9aa54bb818a079ca5d955ba5a6042a461c26306950bce0a3873b038a230c179555981e208d415254f9a9f2042aaabc49309f955063559540aaab20dc2d3555383d652eaaa8c7850f6d553e15686be97eb553c5fa85651a39553e2ae8559179d55364888948aa9723249a2554982b213faaa3c8c50fdd50b640a942caa8b500c152554387860f0429a554181ea0a92a9fc179036554f639d82f2aa7721bc48a5539828e1cec9fc553782fe078aa9ac079021951e6a3c81a2aa6721fc466547b82da1e1ca3d81a2aa630994450552f829e4f2aa96c3891192212419c8141056e0c12a95c16f0a4954a641f85b8908f116422b85ff108e1082a93c171067152ce1b094b2a86b03d4a1a55258196548e43188eeaa4320fc473551f809a502aa8ec79d04d60d2aa70c39129c1546e46a816f0f0a07142778524aa3321f40d1544983e25122a8bc5a125a652f2a8ac92f1289544e1d295118346543e43f88deaa1b0384085550ba93e0f3aa84c675298d52cea5b8263075e071c0e594b2aa0f1ff4a40550592961682a81c83527155136414944caa030954a57c16d295d53fe0ba8177006153f60a784fea9f719b414154af86aa52ba9c8c201272153e69688882a9ef24bc48754f592de1afaa79c179277953c63f987fb0fb953be066867f12d7218c4b554ed902e0d4ca4354eba01e401c219900aa9d310dc8e754e78e8a2032a72c40d29c71a6422b54e18f320d24a6fc6ef101953760fb94db906a0ebaa6cc6990529535e31494d5907e223aa5ac1792969211e4238886a9a7010406654d1a9a2110421d91c6a9a3472c21b91dea99f199c13754cd8f3a0d2aa65c7930ade1f72a64c83b0435531e06f869327d95316131948103a64ef2a61c16d06a2068aa60c357102e0e92a5fc1e7297606861aa81a0a97b037c154810aa9771574a5cc8150b4152de13187f10fea0d2c0e9948082870ab40a154b584c652cea4087fd069552c60b694af8f0e0cea8cdc59b233552b640b83a529571edca54c96d11b1529e489895290bb0334314883f10b9529624993a8a8ab2084a2a54a38f265192a50c1bf290d527e44b88eea93b4d9c432549b8ade169aa4cc78d081a149aa4bc2670cd552560aa8306a927039422c54918f3e14ea9cfc6870bad1ce606980cf00611a5e29d85390926162a0d0c78702da0e242ae881503d6163c4a18945119221f44b6833b067206840d187b70f6a4e7c05086510dba047c062867b12c6228c45b888b04be0afc39c869712a1523e0fd8116a91b0abca24548b829a0c12a22c6912889522615480df290f0e94a28810aa90b1a4c1559454a90703aca40c2631141) (q (ReplayFast.packedGroup 6 0x57542d78da71c7a08946ee839107260b3c08c8e4f09764fa2112d5d51c9e12ec36d85cd2ce638bc1128e5f123a1ebc383897b122e123c28a93511c92029c32b88b48f5f575472784bb0b9a59cc71782cd0ba635c41c883951c6609dc1438e3b0f5e395445480a71c92378cae6835306ae322c2ba8ba4ab9b0e441ca838f191232441aa8575174d22a66b88287076a084c1048391072a0e3c4548c8906aa2e9c06880d71bba00c4022813d00a220ec43848a99ae20a1c1a9835704b622a46ee8877008a04f245ac8a32ce638bc45a8d70844b089448ed64f1bb922d6b3b825e844b37742e695d51c9e12ec36d88b51302089438348b58db62472112c5cd2ce638bc16685d32baa393c1098d7103b607343d687ab1c76395416881ad1c7238cc14388b5044a01240af48b5ace638bc32886db013e097c48e88a8844b35c4b398e2f050e011425d86db0062014406c891d01f2227c45a82252b9a0ac248ec4bd123a23b424793130a2a10d49a88e48acef0a1c7194d6d913208a22d7c07b0b5e17a471e45af80f657541c883931c7a398c37582cf0232393c6ee84bd008a177c2f285ad0b5e35c41048e5b1b4e397cb338e2f027621c448b848f0a2a378c72480a71076015c0318d6d07fe390a03dd5d500f617b42f58edf1c02010c31a8cc5112a21dc708c4b3027501ee03d8e11099239b2b3ac019004e0362b15c3d1263a19eaad9c11927d14c6e99f95b3043938460238219112a23b4aea8e11095e0f3a798c00b044918d608c8f3080f758ac7768db91c0218d407c80431ae2086444a885700f6044c6bf407b80ae01ea31ac0432baa3b7c09083910726086444a88770c6a3a0c05696730b9a0b3c00c80d9031212cc09e4ec5897e1b6c98d46359ae23a6c02195d51dbe086444688a304120954143898d1db2266c05783c11d3657541098801072207541c98395071e3be416a85f10dd60b4c764827b059e3b146f1865d00320e6429b85d701b22ffc3e786350aea1caab39c391072a58a2b38c67527d959b63ae8704ac5758acaea966d1c2212bcb37c0472a162532b36d62b2cd7011c4a69665912a23b4b31c4c9079d58ae10b8db9111a224c447889912b220fcb328d7f2cd63bccb158ef31ae2180430e821f10161fe41c786252cc63be416a82d31d923b143698e9b049a0e6461d566bacce3a0c6b886011d360a1c114806307fa3b4ab32c88d113236e46b8860100ae08a4b328ef32cce3a0cb34c2871d35599e1c883950cbe58a2b32cd710c0201e4447883f11262564b32962b0c4959960ed81cd2cc63be4169815eacc7575476f875d0db63b141688ec91c0212fc99f5661a66219ea6b1cd63007600d46dc4d639afe01046b1565f9b62584c6e1565d8d6e1892b2dc5ff0c4d25ae066896b25ed59666bf80591da5595e45488612b8d595637493c6aca70e441ca9648aca317341374f3182420e441c995d5059e1bac798564f823e048471a95d51c9d593605080a31d06584c76c564b80760f3c9b9807eac930a0c13c865f04dd591eb2385e10bbe38f2b23ceed0bda396ab22c5c50d19590e1bf868cac8320fc3124e6d808e39b2b1fc5f50e56173434648ab855a553c45589a0ac7b0abc1568c90ac7719749ad56398bea1f3c395563791d61b744ac8704ac6b14a4250563389a64212b18c059010158be021959eac5b0914ad45429a8520f3ab15c6b71d3558a6056826eac4f06b413d56258142032ab11d60b042d56ee3b195baac4310d4b0fc0470432225447683ccac3b10d4991561b879a23bc42c8080ac330164b0bc0392b3d585601c888d1299584e1c883952c2319a405c826eac1f1adc3135603ac0623bab06c0592b3d54a636e95290c51582ea6a8626ac1317fc314960792c2581644b95f09ae335c41c983952c0a08ec04e95fcac0b35c403495fc991f0abc1568c8eac07225c4a6560180320f625a4cb5916920aac5b555ff8a2e2f2aafec1db039a0582afdc11f2bbe57e6a06934aabbf1774aef55f7823e04eaafac3e50b661232af9c84311ed535e2f094d7129921360b9878d109957c601c894cabdf178431495ed92c2225c10b5335a66a0202af5c5dd0eb64f12af4c59501ca0712af3c8570101578e08f95c4abbf1b74aee549f907621440404e7f8c3201d41214e7b8c861dd26f1c65d26a135c66b88de29cef007c06c4e73808e17b4a4f4e6f88b64bd2736d50b043139a62ff83de9ae3578c6b88e7e9c5714a49a84d71abc635c473d4dad814e195c2104d719cd238ac02195df112a21dc09a88572bc612ac3fc8807099212cc7378e772bb217e43748dad032a39b416b87d30e561df42028e731ae1579605180ccabc739a471580432592577aaf0c6d50581577e6628e2a9cff132c73f55dd8eb6132c38255d98bf2576273dc4c51cf5576e374872aabb3136c9604e698242047c73b95d51cd1575e021813aabab0e441c995d3825e1bd416755d18cba1a32a38c0bd28e1573e192824aab9b0c34ae5c13b281a1c12ae4c6b70cf5571e05080cca0b3194482c4e73810201641fb8e72ab6317dcad855c582764c144a655c38bfe01641f255c1813a059aadfc0432b7b04ec9828218ab7717fc9dc55b98dc6048c24655b7843256d638295b392b2224aad8c04b07b156be36e8704ab5b1fe44038774ab570ca40b155a987260e54ad3c0690475) (ReplayFast.packedGroup 6 0x56760ee81cf02c155e626984bd1e9a53547965443a8860e9aa90c81f284e50e6a1c86c0aa2720841d05443a8862372a87c0350202542eace80849b5737446d280450bbe13241e788ef112e0ae46d554eb8f9e1602a6ac6e9279d53460d78582a9430f0c9ba4daf9b82501c6d753b98b3216749d0c65d08514d662cb85990faa16029a8c565018a079c4098357055e5284a89530f8f3e06141a553078b520f3a96ec64f0bca58aa7aed4d129d53cc67ef9099086e4252772c1fd06564d62736c20f0499398e1b493c89c9f20b43be477f904e1dfa721d5210c4d38ee2ef8e398ec618a271ac5dd2bb938be03182289bf3183c5d54df3801a0f926f3c37d0b1136d623f853d1b69376623a858a9ba71d6c2854dc9832a4c3a6dbc7930a6536d629985170876341a6d8c5171a0d369e0ca93070431368632e842c9ab71c0465dc6750c4532de103897e996b171411f4cb38cd210ba653d4d5043132661c182829923028c21e80ca991b16040bd858a991316042c58c8782f614ea4c2c0a30c9e26125d9c5ff00b20f8a5d5c2f70481261621e841e91774b24a11489b88860f32422c7fb0fe616be39287d885831d34abc42578146193c21e92dd083d089e01f80391eb9088e13481810689021e023958880f7021c03d82230956322a03dc223010e01ec7008cc51d6e380408f804309564b22111c0870446095c1604225844a223410c85ad0b520afc44d8226844b226445b8224858336e41388e8300f63adc700811f069e35c41048395071e22ec42285af130a324416b8ef904ee0df41bf897f1de62eac653888d03d21eac45b82c0930b09c474196691ae1211670081db039a132c42248bb83b6073436e88459df21b8616b816284af088c043807b0dc23684264807b1b6a095c6d8965f0bda011c10c889511da09cc1e8864d886a374a12bc11f1ab617b402383b50992095c6db82d70c9a376212bcd7104120e441c28393072a0e3c1728cb3190e32d410c8335050e0a3c12b837d06fe22544228bb31976017c0f494c11092235a370cc8b1176322c37084c9130a131c71349858bda011c6b882d704ee08646fc8e211bd622341728651050e228c44c8f3104bd22260f495128dc309c42648de685830afc16082e5066a068ca87899c8c9b17b40238d710412542c4bf425d824609721acc5ed0573011c10c425d8dc6123a111c08704463b246fe825b808e17b4b3282188447021c03d825b1b7236d46d080470bda047c10c888d112a224c448888f112e22dc43b88ed11a2259c41f82d905be088c16085b30daa09746e982b90ea21dc49dc8dcc857317d4b1c872b1b921e8c0cc835a84bb22dc4518d5b04ba597c21a84c907a1088e08f8223099204f2111c3312cbe36c408f83b507260e541c7819906aa0d446e483591ba61f3c65b8c990572088a1acc4350c9e19fa111cd7104120e441ca82230442222441d864d013e09ba12dc08700f6096c70080431d6e357c6b882d905be0d643708ef30bce086444688951126224444788a3116e21dc4b3883f04ba3a0cb3985bd0b9a3a6c39587510ee23bb4300965c84bb234408f8331130a0972370d6670bea3a0c1988e9b023e35c41c88395050e33145fe888d064e22dcaf0872a86b338046b88391039a07541ca87a306b23bccb3387cf1d063b940d98331033259a45d243598086357c2f38219111a22544498891114622dc42b88d112ce097474196730c9a3a6c33c86b71dda0fec2039659010235fa12ec11f1ae20e14198865104ba0984160835906b60af433c8291051e029436f86e11042064417593f884b7011c2f682d905be086444a88ed04b6598c6f9425b808e17b410c889112ce223445b88a31916132412d8de72c26599cb398e0b1c4219342de85cd1bd610d433f95c90f46386c3b8872a84b70cc4644825d04b616d400782c0991332246b8498587220e3c09a83571309322e2f68e6c99130a1c6f548bb899237ca043c07b1c7a369c71c8ddd1c7638d416f88bb0312011408f84c9027a21c443a88b711d6021c7178331058222fe2d683ce9177132445d48bd903a0e9a45dc11f1c7635c41c88395010e38bc19888bb0dc6393c719828719162e9426b81991ca922ee71d811f010e38bc1988045076a35c4104839107260e5416088bd117622fc43b92d9191204f49d08e4f0332392472a852909ae378c9a88cb31916397c32682230bca2222043d6132cce59cc7248e5f0c9a10d42f28086991338ec477891f091a123c28a8c89191a397c2f283ce991b14543e78de31caa145c7244c899ae20e441ca838f1c86397cb338e2f1c660cc41438c8d174a0d5c6444e43932610d4724936d08b613ac7214e3980f638f431a8e391c6a573416b8ddd1cc601142f4967711de0f3ab3bc11f2c9f21e409d55cd85ae22d2a76c30b05b124762de85cd0e5522d62638e628f5f07b4a764635861616be0ed81cd02c5089611385b3057d01eeaea807b0b5e38f46d38e4f044a398c16982d51bba38e471d8635097a1ebc71788b51c6635c41c88395071e0a1c1cc8c8919222e9c1aa8727193122d66ee88a9808a0624a0d4087808a0e441c783d111de23a443c8967027a19fc0cc8357010d1ebe0228391071e584cb3396731c92397c719864d086a0e641e888ef11d221e44b3813d0cfe0664043c3551caa021c660422580f6)))) (q (q (ReplayFast.packedGroup 6 0x3892035ce09014614f405e80090b2e073c0eb859909ca06240d7834f179e38142ef8041086e01ac255857f07a2345468c88e511de23c443184210192193c32a81ef285901ae70481cf03ae02f427281af179e381400487f7100a34746b5806b0eae4dfc71485bb0b8e1f4c39582d70ef9347621b80410bbe16742cd8e09280e379402b961a979f0fe4ace44e59c1207740e78bcf09ca38125e7c0090146165c2cc85df008210dc1e688e511e210843278e250eae3b0c7144757886e00242ce859b1c12501c6f28d171aba16343ab83fd1ad51d5e2ee8057006a028c1e688e511ce2264478883f045608a4210841d0c52189c39980e50d2619543ab94a708b1097605e81cf03ae097470c8e0f03622f3a68bc59b0b3a18042ff8de5280e38225e7c43b1c5200243fb8597100a1dd43ad8d17179e151468e4d178b32345a789d53b08ad39c62cd859d0c0217fc73894071dad3a062cd859d1d02501c789530181f21abc23e4f4d8b36167430085ff1b6b39f4a038f0884bb09746da4f47a9aa12bc7944dff8b2e16642a58dfe9b6b535405e81cf03ae166470c8e0f0362385428b8db5095a2f826dace0f1c32535470a851708761ffc6da85970b3237fe2ab8d1484bb002470c8e0f014610ec2558f47122e37842f0803f1e72225443088ed019a0f440cd8e051bfe136416a8e1504ba37da7a3c88d1bc23ce62f0932484bb145c12e4f2dab9237ba78ec94d1ca53c362cc859d26d93bc641e8917091a122c2d9840d07bd3b0e3e785869c3f57642cb81cf03ae1664a684dd18fa61602420c0630c0e0f8a25bc8431081121648089848013387c0048ef1090a3ce47618f2d096a599c78e84b7086a01140908dd09d87121479c84b72cce3c740048ef1086a166c2cc83c326ea3b0c70f8045099e047c6e8d5e1132512160ee81cf1c3e12147968f0d02c112160048ef1008a37444778879090a12ac2cd859907864dd4afb8ec29e1b5994b154dd1890a12ac25b80091de21794b338f1d086a0f22439d3010841121625b96671e3a002477884350cda58ac3ff87f70b2e16642c08583031221cc6e881ad1c3e1f64022957929aa264c6838f2d11de121469ec879026d21ce2cc85970b06160425b80091de21794b338f1d0c9e19b4051804129dd0f763ff87f70b2e16642c08583035a1f62004c873096e34f47a685e3077a599c78e864f077258ac0ee859b039e16649ba8ec31c3e083436e811f1e8e12ac26a8f3902c210e499483f912f6260478688f1111621dc1ee800902753d1e2cc859b09464f3c2df96009a7b59fc796897589b25352272c3f902c112deb1581dd039e12dc27289752cd23bc24bac4e5096e12acb338f1d2c5607742cd81cf0b32387c0b0804512ea0f0c9ba84d71d863ce408f84332d0925d6b328f2c89cb3d342728f3912ea3bc42f484b70956166c2cc8e1f1a7a0f0c9ba90851d8534f62728f3912ea138c25b4975896e1354439d67f1e5913960ee81cf2bba14f425b96671e3a0f142198ef11e9a12ac2cd85991c3e1394022931307864dd447796771d8512de4398dd11e8e166c2cc84b71e5a0f0c9ba84a3279e53547618e1f0032046436a85bf1e9a25d479c84d107b23bc42f493e892eb165c2cc951f281616042c18ef10f4606242f48707281a25d225bc8731ba23d1c2cb8599262e3d3436d84b71e72547c2c085831de21e8c0c485e90976387c0229659027d12de98b8f4d2cce3c74b158517096e34f298bcf472cce3c74b15859929d63ce428b84ad09d63c341fb9316a9d7165c2cc94eaa62f341c2198ef090e73d1cb338f1d0b3221cc98b8f39087657fc778967929aa3cb428b84b51a0d59e6aff8ef10082599c78e93171e7210ec2cd8599095659e479683c326ea3b0c70f811f032e5a0409b5679a62e57fc23f84deabff58ac0ee81cf2bfe59a626c96691e5957fe98b85f52cce3c7479c843b017a166c0e781d70b320f6400c8e1f0362128c0cb95ff1e594c5e2cb85990f9e4c5c77884db0b014c5e70f803d262e1f3cb3c84ab09ae3cb4090968582765a0643a88eb079521ce7a388732d023ce2b41c43707a134f62cb85991a721fdc40287750a0e34f2b40cf4d0b36166470f803d262e502cb3e968107864dd426a8ec31de2047caf09312ad0359f479684e32cff58ac0ee81cf2cd359a40b0567d817a59ee2cb81cf03ae16642c19359035d502e2cd85990956134c25f8ef11e5a502c00c84a2a62f599c78e81dd039e10dcaee48739e9a599c78e931710e6387c01e819709a204fa98bc43b0146217c70f803d262d599eb338f2d2c9f166c2cc859d085610a401385cd09515786b2788eea9df1e8c7a381892bc253bab3cc5970b321602b39c861112a0862218c5990b3a02e43348430acd313ac1fc8f0caccf58ac0ee81cf02c2599627583fd1e19238e47588e2acbf0e043ec55e18b2e16642c085831e8e1ffc3fb95e11de2597c78e843d1ba206b4aec87d8acbf16642ce842b0852005c2de83d8abc3578421a8f1c8fcb1f942d0565d8b361664a505659a81a1c1aa6cc0e529b150e6a1c85a0a68f143449188e6852b208c9a380e50d320a52b15c59d03ba166c0e7962b02c20274629562bab3a166cb15809d188958ae2cd85992b3a02742018ef12bc23c742068c68abc316642ce936d277237442218f46abbb3bc4ae6c40302c1) (ReplayFast.packedGroup 6 0x369e01f8da6a5bb10d496e54d18bb6583aa61c5432aed530602195e291571a4c45554bd862a511aa42c821290952260f69488a6f756a49bd54b5898e4c3275ec1ef1d79529e0209682a933177ca0e477f87221dfa71dc6011c75372601e8dc8a91b0e34af45413855e5582a05c0e529c94e161b594b4a6eb05cca4c535983da52f2994c1ef291944062f691009c3f12ac70f4dff8ac237fa113c047044d4c961aa9594a5db07a4a6052bb876a4aea4d1c3b513452636105898c9267208c49952cd90564bb2881c5992599440602383cca0bf440c82f84d322014c5e00d801d27e54c362f483cea60314a421752d58e9a552292cc6090c1620327a6c1f72b1d3cd6131930e9e5b02b405488a088b31684aa684589e3b009c00c811503560362786c1f302c13b960e881c9036101be03781e288ab038422a4ec39d8610fc21a92589d87492421c92448d471a8c2eb4ebd855a037caad94269d77208c9864e8181c21a4422c4e798406555273ac8250ee939c62cc95369cd720c47724e2d8e421dea712c6912a41387e25984cb09923bf4a6a8ee29c2b07a4a614e0f8dba0afa071c41f01c535ce27595b881c718744438d730bbe038c02283cf11de225c707965d1c2a048478e4e1581c6177c9f44e0f9ae6038c2ef93e90232383c090811f1d79317e62f850718c1383e2cd85991b4b1ba42544d739b4a166c2cc8d731dc61ba42548e410232038c2f095be9ae7369472080430bc2048407195bc92ff00041e743f9840e25fc9c2898c87bb098cac940e381c60f7426484cb1df90f7625980e3095653542648ee281c7032c1fc84ab0b7e4f3c2fc8d730bee0f7420180e287f3100c25580cb0b3616641fc92c101c6580425140e39c1e363c25f80e31b3d383e7a98df30966394a6f9c5e12c1936be44782189ae735cc7a084bf1e5135ce26884b91e69345e47c889487f312ac1fc94d5098a132c7a043f9898a12cc79440cb87f2166c2ce80ca87f3187444383f91b5e35cc68b80392b8936ae2fc92c09a2f048408f8df31b561bd468b43f98956132c25983f89b5f187444383fd1b5e391a704c5e12c4537de02182189be7166c2cc8119024212a46d54def809202b49994de990ee37460908e109b6312f4b414daf8bc2100cb358ed69b4b18744434d178b3616746d743f99d0253546d5425d8bfe18046d28d171d020fe47388dd104b90fe62ff86011b6217f40ee81cf02c20c9418a83f927a239d26e8c75b0b5216cc6e84d179b4a17fc30085a90b3616646f48dab29aa13643748d171ce256cc2544de99b4a16a412e8d171bcb010c09095bc9bc31c642c34da58bfe18042558de11d0253546d28dab095e39c26f0c61d0996221a6d2c4ab0bfe180430e94d51b5612cc256805d1e9a57646d24dd1808e504a6d8c1dd039e058a6d7cebb280e39aa6d5c59b0b3a39e4a038f049ae7166c2ce8d87280e35ca6d2c59b0b3a36ba6b5c24527a1357644c885084bb166c2ce825c9a9720f46f94d1d90b223ea25ac4b5086636c2687c0572b3d2d9e2758d4a917336ac6de488780ba00246d28de11172389444385e1083e381402396030b32378c70783cd079e10cc25594eb1c31221e02e8da511723894004841f1c0a37840238e29110e16646f18e0f0bc2166c5b383cd079e10cc25584bb1c3238549ac8bcf87864dd416f4b678b32378c70783b90bc2081c68b88e51116195c13a8de8917301746d285990b3a2d9c6f082071a1e22e471488870012345c2f083b90b7220fc5e748b99172343e32786511c1e10c46f448b98012378445c8e1529aa19dc26c84ab1c0a386421f85e1079223a44b38f2c979f345c5e748b99bc201746d2800911723814aec8e191e1a383c21c85170b36166468784eb07ee382245cc5990b3a22e45b3d36d1c1d22e62f09620910f166c2cc86db0dba3854a508df690c71d6c380475783de4b5233bc4d729a9163633786228a3f015c9b8405d80ba4ee402e84310a3b02f413e44e5ac82239a241c60100ae08a212ec6010bfe032e71694071c8d032621b83cc80d7218c0664061aa460f3202ec25d1c1e01ac20f8e05008200242ef8437079a23a44b388ef10c6028c05e85970b32167402e85830b0259ec0c487a31c4a032432793010ced017620f8e05008200242ef8437079a239441e83db0146345c6ae85970b3616342cc859d01961d6c3aa87611c52135c70a84eb1a1e0f946808d110a3e147402e806108a210244a98099038a07bc5b340cb9c0a010400485df079a239c41f88ef10c6345c2cb859d0c461abc23e80f90195107e0ee81cf2b99038e2cb859909b6374470f406b9c1201ac1fb8e0480d70974707806b0b3a166c70494071bca08241dc80091a2e177c020843701c60f34476967d1c4a193c44386d5279e38542418d1c81c7002470784370082177c12e8d1709560f44473883f01c61e8c20f8e250f9e22e4714441f91d2259c21b85df0c9e1d5c33b40e384ba02f42cb81cf03ae166407181af0b0d038e7078437008200242ef84ab07a2239c41f88e511e223b4704825d00d616742cd94071bca082405183b91a2e35742c684e5110e107c3c486290c4e206434880e29a3b383c0048d17086e01042ef83d111ce20fc5e7c6270eaf1adc6f740e391ce20fc47288990c521cbc4a9891308b2038c072822889cb193c32b8de904e6)) (q (ReplayFast.packedGroup 6 0x2fe41a88cd8ada35b44b82571d892e162ab8dc5590b412d8e5908b62ae331fd42d3856f2ae55c5e2b893d8ae2b07440ec80bb259d55ce330845d08515106a5788cd1296554a945c1ef288140f681e957325161114220927ca88303142ad9440aa03084413c422b80c608aa5a9d61104f92c8e464950096432c84591835516a55c4e33a8cccae2307242d3570f8c221ab2b86c71305bd5bc63fe87f50e261f6c16596f0a8cf15c4a33570b859a0b7a67cc81d19f1328e07080df194558f602480d896430d4c1ab8b20994b58f467482a919492d2e5ad8b7905562d2ab82c6590d195b261b2834aad375b2406c52d382f25a6a811c65919f71a2c2eb4cf592da1ec2678d0230061338696985a099631ff4b6b868919264fca657c3e925a932ae09784a6993f02740b24c97ae0a09ea64ac37d05c1324e1bf85ae96fb275c15589ba96c3327c1548ce096bb0a1c1fc4b4d96fa2d745a64b4f96c22d3a5becb7d055a0aa46784b6196c20abc64a4b7d99260abc6554b4f969e2e025aecb5d05562df25b0ccf5055232ba5a8cb6116a233ec1548cb096a32d4464b4b6196c22e1a64ac2ad19292d3e5a782ab16bd2d865a88b60ae13124c2c3570784f60ebc05681c72dbd5c1605680d8ae07006c01480d880ef0fb403b4e77802a39dab80c37d035d5bfe1bf828299f3204467c56fd8f9e58fab7dc5f50d190b6e38982c705b5408e4058809024e408ab7cc36b04fd5bde1be8282adeb09a405d56f3903a0e8aacfc80b0ffa202413d959f2db5331e5e08cc706aa33e2b78c7cf05bd5bbe3fe87f50ae65bb639387daadd718441fa56e9886e436ab73c67529855b9633a942cadc717b428f56e181d201dab6fc7fd04e20d24b6d54d18bfe5342b6ec05926e14cde01c933704295b6e331826eadb307d406a8116aaf30724abc56d18b765b42b6bc37f0e264f8aabfd6972afd5b0e37596c2adab084413e56d3864a094a0b3c32502cd4106820861108115b462de86acad9f15942a88d14ab0b202c404880300ee14041e19584ad9b1ff440185d30dee126c01856ab8b925aaab65c66108595b2640588092d8f02ac05481e2acdf156c62153d7acde235a044c1f3064a4f5c0d98091011205d40bb803104260b62182c2c31cc6074418256c587860ef426e56c3ad2a138ab33c61d2ccd5b061ba9398aa770d9c165953aad7f0c2c12556bd8a0e30d2b5dc80302b25aec16083bf2762083c1098308ad771a94354880307865a549d8820f06115ae63fa88031cf55ade04e96b0ad6b0c841d8568d862a5a324abc59526ea1e344ab534f8ae64d3ab59d5f11a2e570ab58c32502c95abe0e892f8ad5b1c6c3bc56ab8b9e1ab2b54c3e909f15a9e2b685a68607083c1098302acbf1ff43fa965ead4b0f1420456a3ab461e1c1aa898f0f69255e49789568c13182432556a180724cdcaf846a38d4e1a8ab4fc6f909c55a761658348a0674974819924ca1e343c425790daad370d9c1a4569982f2398ab4bc3c3077e13e2b4ac21307861bd42eb56938c921df2b48c31529155a3e1948778a677053418e933aad1b0b1ca454777862e1ddab45c78d02e61492ac7d58f11c95a261fa8408ad0f08441079536a0db41a4836843520e9125624a930aad0b0d4c3c386ff0f695a0e1929681813a094ab3fc0f703c559f60f58b22acf7053c786415389fe054c27c554daa9a502ab3cd3752cef53dca0556738aee519ab37c7332b4559b61619318acd70dcca6e5669ac160d629ffc32127fd599e03c824ea7f74fec2d0558d90363202aa3c38b0e76551cac65665838e14daacfc17d2b3e0d220a9c153094d58ae116831304994d2629c853302fe4f1a499c823269224caabbc5ff29ad542eabb965aa4570f4c39485faa04b00e4a8550238256078a810d22b204a408421a9022ac4b1e944a84fd79fae3f2c21e8f5e932710d44c95623807257c402c9336994f329cb2d55edabda596a183c159060d35b66b6888cac431c942fd52d3a5a6041a717c6071c5d36be954905b086e4a3a458c8b11b5d583e0f483571339236649788d8ac1b00fcb399624a48349042c3555182de51e4aa85603925a4dd22d7c7fd0fea16bab00c4d31ce557fe00083ccabef350c674830d197157a661d830d18353ff68a88ffd086e456a8a5d14b22b64544219916480eb01d411f42fb80e20beaacac0ed2b29578e3fa88030ef957861fe84fe8d031a040f155dd85ae1dd2ae6c46d0d594b6ea04824091f310d44c84229a5b608a244fc89f11f24cf217dc2fb0481572621e8456ab8b1d7c8b555bd907a0f92ad9c0371ef5567e09381e2ab2b02b414f53b388ba4bd49d9558f91462632abcc1d9022d55de4af807eaac31aac23e55558af611f28a6c7f510061dd2648c8611921452eaaa914d0872452aaaac435087e455aaa4c1850a7554ee0bc8348aa6f03ac14f502b929225cc35c5027a05610d48134ff79fee452c21e8ff29fef110c21a8ff6a06710dc81952ab838e074c08b505da5264aac21b905ca7671ab49d9842caa4707d40d754ef8dba4f6a721ce430799383e08f8e0ea9d70ab43134bab8b7e16ec17b8bab00420b3aa63c175026122ee01f88ba999354c46644cbda76232f2179c59305e5521e15694c6a79f07b4a43539ba79e4e6a98fc5e5263d53962ee966c9b6301146d854d58bbe59ba064c0410191) (q (ReplayFast.packedGroup 6 0x29645180a504c205c441d57e58ec618b2bf1c82b07555f86327842080ff00d403f57df8072036499cc0f926715816b0288faafbb15741ab9328afb720bc9ec57d98f5a178c33c493383e224ca9cfc3930e862032659c683273d02e605c8cb2a5874b0c12157d78faa169abeac74909fd54ce0b694af2a6632faadbc5eb2b6d1a0634092faafa743d486d843321d15f4607882408de34bd4076842c8ddb1bc4376880c8a031d1440686f10a0103b607688a085673ce444888b3056522c645882b2af9f2044427c787295e213c3da57cd8dce1b9440657cb8e7e1cf42eb54e38d12538a67dc68519f55086418832328415f2634886beaf7f07b4bdf57c7829a07fc18e8162af8b0c74a3657c38e821dd2be0c6431c9d5efeacb810cae770abcb9d57bd8c6618fc9ae47d7904a1f5abddc70b1ce95ee60d897b7817a01ea24fc74109fd021624f853a810702140008082af6b5ec46058b43055230eabd9d1f1098247425a5cca5169504fe348813e8c2b185440657b1af620abc1558b2eaf632ffc1568b34af5f20bc2d357ad987a2d141578c80af57083c15357a983da5aaabd3c81319f936962738da509bd5e960f683a4af470df40db57a1ab2e042abcfc04304324c169828134af3b1ba4250579b85c20b6437582cea3cf472c8f384bd2139548e0e980d52a455e663328428af2f3e3c21c8f8aaf2b1ff43f886d2af2718c431d935caf2358a413d578f8fe21fec3ba547f86fe1f7a31cc6390c5e4d721d0d4d91986244c45640e381c6002209fc82128fe0e8209cc13f000a04e2bc6c5ef0b8a196c9be864aaa17016435b85db2a1550e640f81eb28715e2e2068691102619d42a687850d7225dc46a89130a4e5e260df8456af0f048408f9200971f0d4c5c7419b832e066c849577b877e5deabc2c0b92c2256040184cc7972230fc1aa8c1e97732ee4663578385363f1abc0cc7f0aa22e72bbfc4d3191547868e69011086e4782bb4c72705c1598e01b96628193177c0644ec58bc63b12aaec2ad2ab95d1e1349768a47717b491d56d78cda5d1a67cc81b19f11e3e3c796d6a59707fc96554938d32524aa5ac03b29695a363a3968caa771e64a9d56738f2659ca183c74d060d01d630c8074aa371644a8d4f138b2a3c4a820ccd720815df61558c00aef718442eb57798ebe1d8c8fa5777899622eabacd759098e13248515775abb20a0abb9cb9318420d44617577195f22c142408aeeaedf1984214572bae564ec29a9c15b03c503a604c80e8a1e74d4c84084c9095e43ca7e3c0691f8d5db60e88536aed7153c2ad8d38aed30604b6454118bd2011426994110e11305e1868c16aecf07a44bc576581d6045abb1c351199d5d86309823caebf098cb64543b903e50ec35f5753aea630e24bcc9792e755d1616193f6ae430ca4a0b502b903e40ac2d0570faeaa30ea074c0e92d7530566268c2f061a3052b78cc2f1d763122230c61108c21ab2b5dc1fb2af20582b55c97928a5567e61c8c19061a31f2ac2c1f103d62e42a77c75b29dd25e64bc9734a8eb301461982ab18c545869a99081095e4582811c5e922d503a623c80e8892b42cc86084bb217103a624a90232e7a324c074871b0c121c9c3898cd728e9552609084bd27d151d61bf827b0cc608443fa87fd0fba034c06a80cf27625d142eb826f2d961844088811508ee567cac28583278e552224ac7f506fe1ff481187dd2e7a324c074871b0c12034c39383d901aa1252811d73d192603a438d860901a61c9c1ec865904ea408ca9b96baa0475cf438d86090e26083c3098cd7204503a607487fd0fea0dfc3ec82752a6e5aac06780d305be084c0fd9474ad771024236970e81d31ff43fa837f0fb21f6c06a80cf01a6202c404820f0c265aec1de951f20465c842b996f1004203a40388187022a078ab5dc7f510065a3c3fe87f506fe1f6c06a8c932e7a182424a42f785c20bdc16f53b58bd647da985c5e125711256309847719ae50248208111022a09047e3930b2d7612542c1523b8bca177c8b44fcf8bc2179c2f6928e9f8f184c11f4fc38c02535a7b6d3b50bd617b48e84c938d16324a25fc4bf09a612f491d44bfa46a12fc9164f6b9f863dac7b684bb1ee13f0e7e184d3097a3f3a7e1cfc7097e3f0abaec6dd0e0d5d6e00693e8aeb347442659094896b426484e9095096a426ababc6db0e0d5d566148351173d5d4e63d82ab1811290e5218a17055628922d7c7fd0fea1f642d7871327e5507e1a8941eabd357a464057518e3639d2ac2c1572b094ac6958929309624a12958c4af098e4ac2678c21319e15d3e02284d327b545de02c805722ed32ae37a8caaae9b010c7b5574b8bce0862ba4c2d90fa60b72ba3c5e526ed255e1c48956ae8b1ff43fa87d90b5e1c4c35156ab88da5aaaba1c5451a0d507e0b68888a617202c404930b02b2507aba0c80b10125cfe09684a2ae7b025cb58573b90420e9ab9cc4372e6f17b4b0f573590421afab99c97928a55cc626394d499af0efc1de84089773335c1a983571771335e66b835117ed5cbe09784e2ae5b098c0bc836b06955cae1bf826305964fdab94c26306da09eab93c2cf05bd5c96131836504f55c7e354971f0e26408ab91c3130136092ab90c37f0062408c389970aae3f0dfc3fe87f50fb2324c38993b099b30b5c13d4bbb99b20d4c1ab8bba99b3) (ReplayFast.packedGroup 6 0x9e2779c4e72602138a776c6db0242572a774c17f093214d276fc4db1db317e41ec4ed3886e0f2a087c3651e69042608481bb021d3b2626284c321453ade1bf97049113205c0b7855111113ab607095349d3715042068e838b4254542934e3d886a4b9a700c835075537263cc969c9b730de4bf14d7f90265c4a6b1c1d1035d357e40f950499231c6c3bd44bf8e861df224ac4bf09292ec65508a9f00612ebe2f08216975b30bcbbe8c4a974f0884b6a4ba58bda178491849038bca177c2f492b8914b177c8114653895e131c82a46258bde1a3428ec5c50b7a192a1c2c5c90b82192a158c5cb0b86192a110c5d10b861a32104c5cf0b821a32081c2112f55031e96a8075060d017ea7f81ae80b74fcc369400780f6016c003851c80b738f474d97b71b72016c0808d7f018e0e541c896111db2001c779843d0c9e35c4a11805f111a1adc44c8eed1c5e3c22063c3950722584476c80071de65edc6dc843d0c9e3a6c02d82ad1c7a017e2f396612845016ebdb8db9072a0e44b088ed9000e3bcc71e9423007e324444a4007800e3a6c1c8839500b63ab432f827504de36e402f8e3d007e0854446889510ee21840818eb7072a0e4475696111db2028c1dc834f1ae208240e68393071e38049f28195023e031c41d82a904422ec2081c3910726574c1698edf1df23724700405f87220e5474d805b1d5a197c1378027000e0d3c1c9979a80b73a6c71e800707220e5402d8e832c22197c13a8ed904de36e4051803f069e0e440e68395071e38049f28195042a2e9c5d2835300be2ebc15786891759017e44888b3112a21841588351018d016e1a782552f6e09e2003ce9b1ae23b241398e831d5a001c6bf805704ee36e46b198431c79001e74d8ec9000e09cc7568e8304ee36e471e8ee9007e3b644c688a3111a0852003cec91ae2087c7768007049a09dc6dc964d1d3609cc7568e831c7a3ce416b888d11263be4451895904be16d471a8e00800f3b2400382771b71001e74d8d711dda3b241398ead1d06016c76c898d114a228c481888d1c7a001c4a6405bac9a3a6c6b88eed0c02357c1c8838507260e541c7840b2c263a0c7568bfd17f62ffc71e9647007e2534c21888d112a223c031805f00b6228c430883f1da6097c329810301f2031c22d81e902da3c4c601410397fe5ed459797b10d12040c3128c0f061a20749eb96f29dd3584c71e803f2c9a35c474d8ee900c63c261ff8ed29dd33a0c6b8983f1d5b35c41438e829d1b43c426484b3250939f618a946c9cb31c6cb474e198ca219fa0cdc19b1fbe06648024db5979234342ae8d08886310c472c4d958202542a218ce7d001238642188ee90b2e1674201847d1b2a03e46da96a09cfb10c47464e199c32179c2f08f3d0d9a002270cc6af08623ba470c84010011386612e862712c2225c10c80431c3110c621885ed1d5a39f4b0f85990b3a4db478c86cd086a3cf273ecead0d5e39f46ca85ed0012097475fd60b2be13ab673e8d951b6a17b402385970b3a4ce423e4e7d8bda011c21884070012097410c888f107e189c3578dcb8b2e1674089847c886310c46ca8dcb08063ba26e5cdcb007e17b410c889511da3ab4a538e7d1e313ab625584c71e8e3d0273ed2bb27723cf2218cdcb1d5a040473e8f092c4600242188f192e723a362008ee8886336d42cc859d08623afc746960d0bce4e8479e4e7d9b6a00fc2cd859d280e39f47948f1908623a3414398429e530fdcb9c8ee89b6b166c2ce805700b236d275fc03f0b3216749dc84292c9e10ac79e85c51e52027c00f844326fe0eec75f8ee91e1223ec2008009309713acae14ebf840e004c70c8121023e3afcb2e8f28b093011c0229062b08f17dcae85845809a0362c21c0a1307d61060bf8130b07f60fc2d585a9045308a412f583f843235b444685b11146097ab04c5e12c1135b66b68218b07b20d4369583b82f607e42b881b2aa57152ca95583981be53e238ec74109f11c3638e870d0bad60de1ca86a9101960d60fa80d50369608e37493a88307060cc11580180926002a3cd4790f6960ce41688270e5552a63da94a92de560c60628888a5933314021811f259160be0c2879f06910cae19583aab05b3cbc25e8ef4b0571d049e558298be21caac06c3c10bea6032c13d7cd0dd21b940ed84fcb04b132c70e582382fe00c2c10c32902c95a3e412968ea95752ac1d1581f898e3bbac0ec7930a7552460c29490b0371e5c3cd85d6b03357cc1f054338bd250ca05bc0b7085d605e33a8ef48e8b182c3a285d6b02b013405780d8800716542c88002aff339a4bfc841caff75fecc015813abe2395ac08c8971255603e2658d68b01b19742eb580b80825fbc47e83cc92471c14491897cb01357c471f58078b2a1644053865708455f0e2ca85910b26163c6a483e91a59374e41697c2883b164c2c78dd2800723d441e890111ca107400183ccafdf16542c897ee918b231417a58058b22163c2b3543389760f3ca1998038b22164c36d8488b00302bc01845678f56159abffc83d07c15ff62c9858f09661434bf497fb922e2482bfcc92711ed5fde2ca85910c9e106abfac0372fe7015c0404e698b2a164c73457f1924e1432bf7c0a308395fb602284bd079650ccbf457eb832e15a2bf4c5910b2604842454937883a23c449b57e78e824ea20b8c05907c1))))) (q (q (q (ReplayFast.packedGroup 6 0x3ff2bf2c56317993a0e0b98e82afc752bc465960eaf8b0c5cb3655ab829e56aabd5d16d0d6e45aab0ad6151895496e21b925aaf371f243df880caf3317d4b0652dd8e3e1dea724d2dd1c914ffe41a93feaf0b1bb42535657acae2cdabbec83328795dde60482a918715ce60d781792c915bd60c096f49e8707ac2a293fa9b9b3d0c2218dccae570d4c6664be18a82156c2a98be0ae27053c0b156cb8d2e161a78fc443086e3c7ab59c55d03d650b2b4ec82f0ef95a3e51f8a1305562882b3fc6590cb62032b38c5071889595e61782a91801593e05580d8ac9b28844d782a91425591eb63967eac8b1ba416f56338a122d02b0fc5bb2c89585661782af166d584e61e8c2b06a6321277cc2631df158369d885d70cbe2282ae5c7c50f92139aab8c8250ef9554632c865f289d5456aa096cb2a2954961be82deaa2b4bd4150550b84ce09eaa73d61106ca5e1291dc6e9094d3f3e7e7923b22a2176c8a7470b8e161c5c2eb53af86e20a0a9c1c1cb02c54aeeaa092f4a43f0abc619521d981a0ab45a24c6f8a12140c637521ba45a12c491a5219a1ba130c86b4b6b8992131c87d4b6196c22daa90ac4af20a5484e95d80412a49483e86c84cb252148362948586a30f1d6c8c3520b864242ba8d2c58b0b0e44e629484e2a25355c42c550b18bd258ca243c5cd090d337666f850719b942be1b895a0a1570dcc9dd5089a26a1d6c89c4fa186e238027cfcb35061a2cc260ccc39061a30627cec2831f3702b413d418b8316047409e4f998d1209ea7bac11b2bad3d9603a88a7286a4c64a034eed8f9e5bea71cc0eb054937c60f585450b41365641394188d771ec49c986ba930f261c09c4d5bacae4162243c267270503ee07d84432242468c2f380fb0886121ca878f98996b180471c49618bb61adcbf24487888603ec1fe840723fe480c2ff8487196a2582243c5db0c4e1adc8d143bb80b20eec41e883b090e570a65ac897196916de25985b6996b508c890491fa5ea09f245dc4d72a1519c62178cb50b7302e4a1a842a8b1b5fc447b40b38166117c21541458a5e5e62092c241278201b445040fb8ce210f407d90aa81ff1d6cb0440fb8806100445d867121623d9407d90ad3096581483140fb9176016401a8671088a42bc6fa8df1076e11fc29480b920c6422410380a10ca2588cb0a9605107603fc07d80a52b8605140928884802313ac2ff83b70eb612c436d8d5b002200341f288f7107a23cc4ac895b0b72163438048bb8ce20fdc8544671923e19c420083f7241d19c62228671123e3654255803d0bb60fdc45d8f749b2b365426a921e9b2b0fdc905491f8ce212ac01e891f09aa3bb47cd8f9d080636547cf4f9d8242356e36d85ff0bc613ac3ad848d1232245c41f897b1ab53e6e7cd85b70802100c7d14f9b8802486a776c671123e135426d84ab243a16dc65dc4031f49247e33884451976488426c8eed123e486265dc4451dda111433884ab00b244a42f18cba9b2b36548d245b782420eec01e85b6923f04841dd84ab007a0fdc7ba85b780b213ac48f85b70b660f9447d887910b2004c09b80bf00f93dd690684db2421247e090803d00b213ac2468f9d123d3bb62018fa0997732dc9b88895018a21dc09c48bb8eb63bb2338c43d088a3dd400c8119004e0f642de85f90ce222ecbbb92172602488245dd12926024492338cf75003219c41ec85f307ee046401e88bb09663e6a45dccbb117644aa7bad2151eea19c420083f71976486c8958121117532ee01e8cbb2246449c02c84eb2b86048447d8f9d90f2216409b80c500f93dd67ce8f750ce210f49e3950509d2484a7cecf750ce211149d79219278e13a47ce53af9f3a13ac90fc3f7241948567ba8671007a10f422284b31f364f1c2748f9d2a0a484e892840107ee4854b5992089f3b44a420083f7243e5acc9064f9ba24e10041fb921b1be6482a7bac671087a11142e685bf07b2005c7ba84cb09660fdc7ce8401085e3e6c90f852924353e7690986e9242d3e6e2e6842d085e113c7cd86e90a5248827cdd12724163e5eb028bb29eeb16fc1ec80170b9a1b54338843d088a3dd420083f7243e48549079301085a10bc02c921b089e145409084eb3032123a7bac6710b7e0f6400b85cd0daa10f42228cbb2252449421783f70a2a448c7ba9301224d3dd6090848f2be6612a65dc5db007a57c444a902510ee215c0628081001a04da338c43d088a539c2018f751f423e7420083f71f463e6c2ff8cbb0bf23b7c00b80192a163e7c09084eb0ce21b542e6848d085a246422788f307bd19c62228fa10bce10f47ce950b1f3e04846d38f970fa61cac3a89423111e20fc44a8929111a17fc1db85e7040e10f47ce84451f42188c338888b0daa54149d78f9e99773dd42f38fa528461d6c449888f12b220fc65d8708a9cf100c7d08f9d29ce3b7c00c84b31f3e542e37495058a52129aa73c4cb1f49529e0ff814d06365702a28c7432f894f5e2ab8ebaa6ff5144084533983ce0314a434b238aca51ec973866d10f62c8c13d52e782da0d540d150f18aa25542195c831065541565a382af187d408e0d995d9035d3d1e2f786cd0d193d0614384829e7b17342534f298b36539a78cd4df059d3c264099670992716fc3464931855e5aaa488cc932e5506ee206878d02e64dd474189310376244422b4ef986ca) (ReplayFast.packedGroup 6 0x26f2075caa101d611d455a40eb8186294caae84771379030e0618fc101d608044f78abb148e2ad422a81bb15121e1c55086752d6641320ddc45501d6030c7e082011576291c55a9819154a27bc0178025005600741e083c3292206ec5564455948e030c7e080eb04022aec4f785c106aa2a24a4197052e4906eea2e8bb081d7030c10080c308ee03aa0b3c56f08a103ae0178025005600745d88ab130322a947e089ef0ab6030c8278a8901d600942e483bf07820f0c23c8ab50d22207c0dd8aad08a21e4c2b9853b154e071c0e880e9054a059c12082c108a9059e04d8166a09f03a4a41504d88ee2ac27e0c0c303ea035404c9764948f11e406149a7ad2e2aa23f2c3bd078240f455047778a0e291a3a1c37306424eea17ec2fd0481030e90580c28dfb192466b4623877e0f0c27d45218a0e276a25dc32310d111461e083c31b6d0f1e1e385630aba2baa1e3c9f90aaa2812061c0c30d42413a159d46129ee262a061c0c3156211d482740c3937a60645528aa10ba617041de83bf07820f0c0f782b30a7a030c556949115120f1c25d8abb102a1e1c2d0894510fa25b429084510c462adc34a89ef0aea2a9c39586ff0f6210d493a4695818a4b9a311d04f0c86413cc0c8aa5056614f44de81ef09762aec40a85a1128a25b44a183c30782030c5569491151203842ca862314e65cd41e183c129222a241c481471092140c0b68aa70aea27ba311c7430d291486159853d137a606455281ef09762aec40a85a1128a25b44a183c30782030c55694911512413c2ca95a30e5a148455b862315521cec53986430d2b20b434a866d28311a563c387b10df21dda311c72d2d2d14861df985689770f0c1e080c3155a1664159853d137a07bcc0c8aa51542413c0708395104e440c3c9857313de203429d8aa7018a071c0e884bb156e206c670807902c112ee3a084558a062aa21e3c0c3155a0acc29e89bd03de60645528aa101c200ac00e83c107861f941e3844908aa205425d4455937a60645528aa1056614f407081ef0fca0f1c225866d0892030c556904f005600741e083c30b42251443e845509772aec881857301b22a9c257904a88ab0f0c1e09491151214f497389ef0aea321c55387f12832190c2848ab6878f606455289bd01c22a840f782b30a7a1f940618aad209e269c1de83c1078603144f796730aea321c55d8aa70f021fc440a85a112862514486896d08aa115c3018695078e19b42219419238e101c0808fc0878f1abc1d983c10786111c3d883c709761bfc37e888b2542256c3668623253d030e159853d137a07bc2cf9819154a2a8482780e1134e0ecc28a840d209a19b43f2844b088e030c3448abb0b022054ac887850956250c4a2890d125a25b422a84570a421ec430186950db617a4a1447e5920e242c48689490fca115a826d819154a2a84159853d137a07bc82780e1209a49e42d09157128549e6407881b2832190c55b5157b0322a94206890d125a115c9ba87e91512262c13196f913dd413615989bd03de2a8482783950056007406c81ab034e455ca0c840702c205940ee81d90d010ace4de81ef30322a94550904f050a00ac1de801d07820acc06c8bb5155a150420691df24f241348ab94190c862adcb01c50729ba2aa28abc54130322a9440787f10b425cb44a196031511413635786cd254a455c2ef804711610acec0c8aa50d5e0a141de83c1207a1b347ae985b155a1504206904d254a0acc8ab585b87820f0ca488bb52a8614cc54489ef03a61e4ca1b8abb04aa5102c28cbb515595e2e1318278a09f2894c0c847d154226f45528ab507820f0cbc5904f30b62ab43c9856f0a6549f627d8aa8a09f2a845528ab5077a0f0455d8209102619d4827985f30c22ab4206927ca09f2a844de802b003a0f041e189ef01b21594062947b209e2a242069850b0c32ad433a8813137a2a9407083c130be2ab43c2840d0a9a5184953890f2aaa25b455384c70f615e2e1de83bf03ce27bc04e8409289a187455d978b155a617e2b88bb4a6bf038421b844328c24d7cbe45735ae6a2aa2c2ec3551999616e4de802b077a00741e083c310524b2c9ee8aa70afa2a8406c89ef20731034062904b095e40e2b62c7192d8961660628756b0af1cb439894fd1551615633a8bb0b0331aacc0c585395121e14c28d491155960661df83c101ea119abd7c5d3005e0b8416f8317059d285e4d882a9142d5cd63a09696a9bb0efc1e18e9b829e13ea5dac17b2a851a7e34f89f894f30abcb9a469f8d3e06da3c6c3bd078240f455f469fb09e05ec5748179151e074c0b58a7915d62ed4553869f01aa272234fc82303e21e3434f8ad31d362afa34fc3bf0782119c355869f14b62bbc4268abe976b53745da549daa1a5274a6c4bb595de613c0e980d5139229e45758179151e05ec57483bf07822afc23e884d303129e606a984f017a05e454781d3038e0efc4e49399154e61445da97af15ce2bc40a3881d14f2614c1a9944d15e5614ec1f94892a6a296c57792fb045a28cac28c16b03da05e4547838903a660fc0bd8ae90b2202f4a7c82af2efa2bbac1fc3bf0782037c070983e8fc303d43f0584f83e606cac26c437157d60fe56998198fc2296a317c5bb0b8e18bc02d544782ea06ca6e9c6431ba50c7618e9446afe319d4a1d4ffd86e20c447004ff79fee)) (q (ReplayFast.packedGroup 6 0x7cc4e48aeb01d6161499485070a762bbc578864327592556167949106ce1622246ca4705aa0ef41e18a5314ae13ac4aa91212032429c01f97871ba221c448b848d0b5a56fa4aaca5330922554645906292ab0f046458fef224a37444aa8ed294af0ef41df83c1241247fc89190a9203661242f68db112aa3742529c3bd078648046459126948f0f0c52384af0992294c16a90ac94a70ef41e190f2948f0ef41e190f3077a0f0c16a90a709664802512c179068927be0d693328923164c2c88490937b081c01f80a32991269e10385e70c9e55ec10c48f987860ef426f484da9221622418ce6b01d51f9601f984287570d3c1cc80eb10620eaa311c5e511f113d60618a5689db1a4c348845594ae606455e43b38d261a44570981914d50e8699683ce86df2094b56422b8c0e08aa100c7fb0fb103ae100802f004a00ac00e846d17620dbc55680eb15760ecc0e884510ae62a9c22a8ab1077e0f0c281927c86df11545528ab1040203ac55d80c314a60efc1e18541081a502cb3c890f121a2a24497894309da27bca79836f02f20954c1a83a101aa15fc55384791486026c281957924f913b64c587e31be1115623b820181d62aec1008ab109da00ac00e944d01b108060758abb08aa114455684ed017a030c1008ab514a626f401780250056007475e85411761115627680bd04022ad44de80c314a614f422a8ebd156113b64de80eb157613b455886230fca15f427a47e58186080453483bd07821f92311c0eb157613b45588167155a030c1008a6907820f0c311900b0a2e40323f2cf5d1541188e2768ab108aa030c1008a69201d11560758abb02ce2ab42c880c3040229a455a8a53137a037c1c6853d0afa15e44f78aa703ce05bc08594f910ca219c22a9367125a21f4554939703464afc0a38255069e2a24ba28a7289db080455a89bd0186294c276853d1d7a26f40758abb0786188c556910309e9188e4de86230a2a030c5298201156a26f429e942712864d9c9cb82550b3e03ac55d8aa10b062134a798a888c4703ac55d857f09eb2a8406289ee89db080455a80eb15760ef41e184510fca2ab433684f50a7e580c55384dd0e322ada100c02f004a00ac00e8bb10402413a1d9c3c107866072100c9bd08ea2ac40f783b30a7a08040758abb104e030c529868909da2ab4a059679121a2a244a1879506da16843ec881b0e362ada276c0eb15761a24061802b0b9e0f041e1949128e50ece10080eb15761a243f2420181d62aec015801d01b20e0c3448201154e15fc13fc7270fbd08061e080eb157659cc5568689070608042a380eb1576209c0618a530fba1e54544846b2cf22a92100c201156e03ac55d857d0a122ac2100c0eb15761a2438d965f29c62892075c3c1078603ac4f784ed1562455c1008c870aea1fec4d38aa68403188c100827f154a11cc7e0427f8c4600bc012802b003a291c55680c314a64a9c5504201955a41342768ab1102a030c529802f004a00ac00e89bd03de16844a1890d04022a94a058bb084032ab4235904d09da2ac440a89bd03de16844a492d1128623249b380c314a6037c311827f0bc61eb42c780eb04020e341d98ab514d21a4c33a866f1d7a4e5c0868951134200d402b884b268a356a8abc62322ae41362768ab101d627bc29e854330a109fe311866d09da2ac440a80eb13de030c529904d24f2188c33684ed1562205410087a3018600ac2e783c1078609fc4de81ef0b4225144b687b5069e1604a48826f04f53f06017802500560074523427f8c4600bc012802b003a09fc523d855156909fe52392790c4619b42768ab1102a08043d180c30056173c1e083c315421604a488fc104de251413f896d069e1ed293cc62301d627bc0618a53253e15d45508aad0cea2ad493c89bd08e62a94953d54d1f8149e631180eb13de4a7c5508675156a15d455684ed156220540618a5303de49e42d0529f8c46455e33684ed1562205407589ef0186294c826cbb50fca2ab405e8a47137a07bc75e85a1156a250c48691571541269e28189a68c472a843118ab501d627bc0618a53209a2ed45568fc124f3250c4869157a816413e2358aa4a09b1e8c276904d0a2a16045508623156a413c7e0c4ed1562156440a8fc10b41413e2768ab10ab2205410083bd078625144b6969f0f6141362768ab11542156440a80eb13de08041e083c3155a52442ba8aa7209a1684a168945069e25b43d886f90dfe5ebc55b504d89da2ac43118ab51f8307bc23c89bc8c471e8c35782090c4603acb7b89ee8c4713b455886230a7a13d4523c0eb01aa27ba311c6af09da2ac407589ef0f462ed4556854309ea082406a87e489eb030c52986930d5e26f453481ef287513b623a80eb13de13b42bd8aa10f462ad41048675154e0ef41e18e8c89db2a8407589ef0f465df455a82090cea03ac4f7985f155a15341e092a7081a11a455244558282188a100c3c107861e1cc2941bb92a613b427a93030a4903ae3d180eb041211d43d180eb041211ac22a40eb81d6080422a81bb08e62ad222acab103d6205455085650186294c1e083c3154a16844a18945121a21f44b6940b19862ab4a488a8925ce10f4c2e420181d62ac40f58815154215940c487a300560ef400e83c1078626f406c903d0b42161c4a2949110fa1a5454441bb9542030c529955d08da) (q (ReplayFast.packedGroup 6 0xeb62068ad3303211b452d89c92a9e10f49ac43ab940a140c28389f914e6282a179c3bd07820f0c17983ab289a059c4fc89f313fe14142408a0b08ee11d4234832b135a28244fb80eb081a2084157927726be412a1d5c2f3077a0f041e183ab141e2bccc2f8b0b15a2120423a820908d22b9420692772096110c10143ab85e6108428289f930be11d45748abf04120eac23483ac8843108456689f309df07fc1948d6327c1123e1de83c32101108617985d30b820ef41e1842115e21cac879442189760bcc1e083c308421624195949101d60d4c4f54473865603ac1a99567151d1086c2f83bd078611d4234820907560eb45748b050cea3a321d6c3bd078610345698adf090219d4829843725090eae1de83c10786080c33a97712096110c93b4203877e0f041e1820285e70efc1e083c30af615e42b689f313fe283c23a8469141208244fb8675081a080e95084eb252d064e10182f30a0a00bc21084bb157e080c1798505005e0eb4239804109760f2c4778879032614f42bc856d15a22b0c408816f075510860c9820305e61414017848f032a1084062848d0af215b41de83c108ea08247fb8c8b08ee11a44e289d1081a434a246c4771391108655f857915a20d5c9f3848d01d60b4c434419384060bcc2838505005e14f45758523084212ec247816f032603144ea81fb08da0264bb28adb09de299225dc90f075a10dc23944218a0e2b1a1d5c78527ce291c37c87b5132e04ec46a81210a490bce10194dd05e62bdc284881b15ce062429e83c107860eac57e858729222a441aa93250f0e16d21d5c72727cd0bce1de83c107860bcc57e81670af22b0457a8ae708ee11a44e6903915a90bce56083ab08ea2be4aae935101862972101d4dd005e0bcc1018afb08422b9c2bc856d15822bf457a84bb0caa2b54a2e847515f11956c0c847108de29744e6955d15f112ee1ab84ba8843108441b84ba88430ef42108655218520de1ab8afd0e362b0455080c5075711dc4e6420385e600bc52b8203273203ac1ab883701d62a241d58abf091e11dc06289c887570d5c1a8818907820f0c1d5884d15390eae38d877b15422a941d5864914590eae1de83c3154e131c90d83ab23912a9e1de83c107864a8c21b9286954b0ef41df84af096213ac93a4aa1877a0f0c329903b0962410a544c0eb06ae0f041e18b1d15e2059c5668b0708d2120423b8ae113b61034062904a906f0ef41e18329163a2bc40b390f3159a2c1c3e782d309023a3407d901c8407295c179802f0af22a2406180eb10d220dc1018aa106462b3453594db27162c64aae89da95430c8c58e4a8989560d5c568848f08ee03144ef4a57805e243c1d68473086e295c540cacd14e71c849f34a47877e0f0c52344bb897603aa52bc4730caa61344874a47a18a13ac86446558786291a179d4dd005e0f0c17986550e02243c1d68473086e2afc523c421095e4322380c18907820f0c5238af1065603ac1a88701151d291e0c483c10786140c588832b01d60d443808a968cab062429e83c107862b9c57d8af7065603ac32a835115221c06a4885828cab0cac07588230842195457a816f1e8519560f583c107865244548816d27f510861de83c30966132492342f3a9ba14f41e083c305e6108457b8af5292215cc5488afd0f0e4c9440a83550b6b23244c793e70df21ed2210c2f3095600bc2918421091f0ef41e1848f09d63fe4645903a891f0ef41df903719163fd2210c48f084116ae93b84eb24dd123e0ca84ab077a0efc24784eb20d6322c868448f895606541de83c321aa322c837442183d612ac29e83bf0786243c0518473008210dc1e588e511d623c448b895908425f842d585b50caa123ca16870124ca2b3438c8ad0891f12ac275848f02424312239c3bd077e0f0c2394523877a0efc1e083c3160252442b98a97158e2c541aa890f075a10dc239d24709d6490a179d4dd005e148c1798b1115ee2b6c19580eb148e0eb42398a57161d11ce23989d5018a2b1a52bc3ad121e60645329485087a2b1a523d81914ca0d5c1a88b15152e1c644128795158e4f8c3ec8b0f0cda2084236933913a924be34982ab28750c66154944885e700bca6e851502de148c1798a470631232e1de83c3119624ba523c515031237849f343ad877e0f0c81484eb20590c6641181eb0a7a2b84236981913b629ac56680c52a2d0bce0f581890a7a030c0758a57065629ac570846d03fa0e3452380df05e60eb42c342f386160c641798a8094af030c52e8ad508da27342358ac115f2294e0628ebc948f0cac4ed492f86ae2c74390832905c1148e28a818929ba00bc29e85870a462c4457b8ac7125e255619580ea925f1034487816f03d20d4454b84ef2f162992487c3bf07820f0c92884eb24ad148e1de83c30a46232c566452383d605bc48780eb0a460cac2778afa921f10340f5816f104616844a1892d121e2434229490f877a0f0c57d88cb8e32138a291c0c301d60cac53544538a4e148c3f484eb08a513be206838d28161a64072890f1e2624bc27785228b0b10349df448d877e0f0c85684eb215100be2468a47069e4f9c01782dd06160df41bf836506e227e45798a8f01d607a44ce82c191964c92017d3e7148e0dfc168834f0ba600bc1e083c312aa14f41df83c107860b040a68ae702c6071c0fd81ff03fa) (ReplayFast.packedGroup 6 0x1156017802b003a11542bd85b488ab0c74a6e8471005e00ac00e847701b2617ca26846908aa13b61d58a3288ab08241de83c31d1a27ac22a8b0b0cea2c1222ac3c10786120420685230b550c76a6e84710b2600bc05e8701159613b42e781ad30be51345618ad10f0a204c18e832b14ee03ac23b982107161cec4e0807912a607b422a886b020d1c062e794dd08e215ec5668505157d1bf688697372359173e017802b003a16d623b80d8863b06ac18e44f583e606bc277c1d102c512ee281850715e11086573850915f50eae04e86fc82cf0cb464f402f82ce00bcb5b8a3a85e7205cbdf4167921e141c281816705e600bc29e85c10b9e0f0c277868d0faa12ec1d5857f084112ee0b3890f05e617042e784ef0d1a1f5425d87cf0a0e00bc1de83c309c61c02277c90f0a0e140c0b3853d077a0efc277840908d611e403c84f503d616d45788ae113b603840628ce1136a20542068b1d0ae62c1a2dac3bf077a102403c85b5106203140f5882319c2036c0df983f25160d3c46545b5813a26c227ac90f02ce0bcc36784790a0e140c27a85b514e627222dac3bd077e13bc20485b5013a278a2dac90f0a0e140c0b382f3005e14f41e185b50afe1f54210d103084116d60f7890f02ce0bcc1de83bf09de1b3c23584090a0619b429e8f4d01d6208c2d08943128a24b44b68823013a28cc0f9853d0aea4f9cab386f90b6a2c2c5729375153916d63d887870f0a2a4a27ac66d15e2276c50581ef0afe15d40f98b1d160e559c7a694c30b6a2a6a277c90f02ce1b34179448f869e0d5c4aa41bb90420aac36040c3855e0ab406180eb1cd629aa0b3c02f121e2b1c281850715022afa017c90f08ea059c10482f309ea059c487847504120bcc568802f056e11dc4e08acb09da204c3f18ac30f0a11542c9853d091e2afc2bd89f303ce05bca8d81ba891f059c487847504120bcc568802f056e11dc4e08acb09da204c3f18ac30f0a164c29e84ab0a0a16244d6848f280213bc53b834f0e7650bc9d547e388aa164c1e083c3292215b4c2f8a8d157e27cc1c4816d0f0e14140f38acd280254e453b445581c2037c22a42f3877a0efc1e182f313be16ac21e89f720750bce1df83c313b2080c21b905309d641220b3c90f08ee11d401782b70a7a51340b3857908d21f8c41b82f3091a27444e2840d0b5627ec22187cf040520de48783bd078626d44418ad7106e2b4a179c4e9018a0dfc1794883921e26d42068ae90a0a2a8438d8b068fc7164c56589c1158627cc55f8abd09da079c0b784810a0a0384566940114ee0e2c0a3888310de4b444b98935257e54ac54687e313fe03ac1b1832a93ff0ef41df8a79055e2a1c36049fb8b560f041e18481098e4a8a4fbc4eb206d27ae572867515bd16ae1de83bf07820f0c2d549df888610d44da49d9877a0efc1e1928509d649ca4e6cad30af627da41bc481154240ec3e78435242913d61c3838d09e911ce41b89f715be11cc5724837906e27444ec89df081a19d41014837906e103410189b5018a282433a8a0e936b0efc1e083c3208a13ac825483793fe2c2c41b8b04935b2b3458e8209163219d42348203081a2b82487d4dd08e120deaae935101862982239c9c52aba4d440618a5888e35adc51a4453886e497a0c9c32105b100be29e802f29ba064c22989fb106e2bf4238857b0aea2bdc57a88150f0a11cc57d81f3035e4f9c0e893a502f21be40b1809915220c2c19089cd01d607bc1a994a888e729cc238c83715fa11c4487942101d60d4c2398a90921f2b9c57e85d30b820ef41e18afb0e56142457b847510d32be41048ac10cea4ac2238cae7106e2bf42e985c1077a0f0c2388afb0e561bfc93284af249d11c619580eb15822b9c434883715fa14f4487985f15ea1e142068ad5303211c423789cd136a2be40f68675295921a61de83c1078621a2487c1f3106e32340d748378afe20dc5734869a4ae12bc9224837a89a2bdc2848afb077a0f0c38d90f288a7064ca6e802f05e6114c434883713e615fc5684837832600bca6e82f308a621a441b8a0514e6141c5054837805e064ca6e82f308a621a448787a3106e2a02487c86913e614f40f98575158e2b0c9f381af102a1e1437c81790f6a2a34aa5898e90d32b1c2818abe909b14145884655962a140c579447383e6559a229c02f29ba064c17983c1078612ec22984730956140c282858116222c54a48832b0b6a2a5a239c453005e064ca6e82f309760eac41b865515e62bc40f984728cab00bca6e819305e612ec1d58453106e29cc58e81f3035e07440bc81630caa2a6a41bc507162a07cc0d781d102f2058c54b8655864216d61a980ea88a700bc0c994dd05e60eac2bf84530a0a141c5754453878200bc0c994dd05e60eacb39857f0a7a0ef41e184210a062c445808481065603ac2298b0f0b6a103456d981908da29a44ea8655087a10d481d465583da0f04b398b01081a2b6cc0c8a6501be1a4c41083bd07864fb44bc843706164a143e78c948b6b0ef41e083c324ee148e26490e288a70ef41df86430812027451d4421877a0efc5788aeb15d20cac1d686430812027451943ad81d6208c0f88aef271a250c4a4890d125a4b444b983ad08422b4ca318452884303ac0f88aef271a25244b992d110460ef41df981908da296c5a589c90d26037caa78a872a41)))) (q (q (ReplayFast.packedGroup 6 0x29441b28a4f0f0e255405e8e15110220c24aac83713ca5b5433696b29263243c9058a51106e27940f489b32e0603144988a6d102e0d94527947b126b19b4b6a4931812e1a24b6a490f906e279404b855b0aca298c536847b11971a24b8196d4906f025c4658a63106e14f4bbe48cb906e14f404b88cb14aa15642a08a6d14be209c34487930fb9232e41b8383126a29b241bc37d1262293c04b920b14a2084447c89b303da11d453188230b4225144b6827b0cda1a24b958a6c8f670dfc16f4097812e243c10982dc812f482c528809714da1ecc1ab835313ca24c452747b394ce025c53686f9241629444108211106e2794498837d149e232c3c387b3133223844aa899d03da26cc06a827892ab084ca76483794ce025c53686f92416294441081e9106e297c0b785510f0a255241bd20b14a207a4533809714da1be4410834d149e05b43c3883712ab51e405e8ba6926b156452a4931842608441b58a24812f0dfc04b4911817a5b5204bc097142506762ad9448812f24c4533819d1366083c04b95ce833b2794109821127ee293c0b6920b14a207a4488882101f20abcbd288df11ba21fc4b98a552e06031465f82811fe2405c0ce85610cda530435e493194ce24449058a5110420e0c49889b3055e5e9446f88dd10d625cc509920b14a20abc107821104f609e433680bd0d7a599c0844931870623e2488c213069e0b64487c325142523e606a950091ab08447cc48cb8cea2952441c211109a5c0c13c4869841e45ca426c2112ad2540c110827a906f159452a483183d615744a794b8869b06141a647e3842608441b493f6854f1a94153478d8f1a12bc25990b28f1b42e4264922c8eef2074bdf4757803a244239dcb45167a141c5a04701803a1c643fd97bd1ce91a7e36386cf2f991a069fa8c5e8cab12cc88b45d38bda177c88d45cf808a506a2e4cec9213917065148a3f0cea292a2dac0d900922a0a2d5c4c709624a02256c4c3098212b4943419b83364602291c1eb03d2079c5af434d842608443cf834c8a4307a40f389ba89db5c0ca8044bb8a7614d43c9858a891f402c8e3844323c512366318481a43e2cea239c821288511c62f7868c88ab52040e992e488a320b473d44218ffa1f6a1e3c82f2d250f0e01d961a86bf0d7cad043c18f2a0db49f143bfa3de38f48ef43bd8ff61f6a1d9d05d20a249fc21e904287573b0c92e924d086649a21b3c37f05c10c760748e3884130764233420390524b2a075c1f501aa5d92061c3251929023e48988d5081a5e24a2f402b86ce54fa012ccf512890076a6e801d14e6023c0758025003a5f6c575802b162a0f1c061402b81d6009400e97db15d6023c5028471077a0f0c2288b010902152c94084c70e364ab200ec471011e0094015801d07820f0c101831d03fe169c9ee847708ea11a43f880d9041214cc239878d0a0a2b3218ec20301d611c44268aea81d711c401283bd0786140c28380eb09be2bc2075c4710a06023c0758a7313f103ae23885030b3e009418e834f091e0cac0758351075620941d98a8f0e361e543ed43ab88e229cc32a431d804a0f0c1de84df063a0efc0f584710a06167c32a83ab15de5b9c55f43bf88e2140c27683b3804a5b1218ec4710a0600941e083c314e60ca457495430a664e7420393ac818700941de83c30759023e01283bd07862ed410180c3011e0c7457a8ae715ee14fc1d6d0ed21ae12cc940431d804a023c5da83bd07860c7428190ed1602120486a84c525010c76012820303121a7c1c08203004a023c57581890d3e0d3c5da8ae90caa0c741d5c8150a8600941de83bf0c8611e420489c900f211ac0f794c315a619b4070878d017a338218ec203157e00945da8ae9011e2bac32a854328420eb2061c2030312009406184bb063a2bac34f848d27ba39e423a834f15e603ac2348abf15de07b45698675070b1a44498431d897600942e985c1077a0f0c28290f316224f743954203804a23e2061c0250ba617041de83c308422b9c57b93dd08ea2bf43958868805f12b486a40258406009418e96b70b55009622a94dd08e2140c283802515de29cc58c4025a9ba11c4283802f017a14f41de83bf004a030c1d58385081201e404c87570a410eae40f853d0756148c04c8cd70222187473583b301d61b040f88d5f12ed148e05e853d0056007406c81ad065603ac75d830b02ca01e43ab89b08187537423885070186148c29083ab1361148e017809919ae0e141d580d513c50e1622a8384804b5374238850708aa00bc05e853d005600740c481eb01b24e3404c894519ae21f4088861d076650e40128385ad6e0e12012c099004a17241d5933b1cd609040758a43053e38541318a1c8767026423680250b921a3c3488693076629641d5933b04820a92290c20329ba14842384455840600ac017801d08f2036422a81ad0356536c075853d034e148c04e8a730b55148629089d48b57080ca6e84710eee28ea291c4791e1a335cafe816503ba0764323830b0d02285c75d8a3a88ab080ca6e847108aa2bac27684ba88ab080ca6e84710a061414588831d875628ea101c4750a46115418e94dd08e200bc2e985c100560ef400e83c308ee03640c4857b289a1cac10490f315de2bcc33a8203081a11a44e6452388aa5374238802f0056007423b80d90af6617c583850515d1) (q (ReplayFast.packedGroup 6 0xdc04046118c22185200ec01d29cd283e00e960c94170074bcc470b803a1c2a504c01d19f518be00e862e940b0074aa249ff803a5c7a243c01d090d1c3600e870c93fb0074c0049fb803a606a3a2c01d0e89016e00e805a830700740c1405f803a017a4fcc01d29fd27de00e97bc8c73007431c49f3803a5f2a4f7c01d292927ae00e979293cf007465949e5803a33c22d7c01d0b5d278e00e971493bf00746584089803a0222351c01d0d45276e00e8cc893b30074acc49d5803a32f24e8c01d2b05273600e93b08e73007439c49c9803a4fca44ec01d1139271600e938082d300740b44997803a4d720aac01d02a9175e00e92ce82af00740ab4031803a00c22dcc01d0bad023e2a686910cea204c3c2808f132e1ec2076d2f50b725dbc07649b583261f8c1c189e89333010c36e95b692ab064c1b889ba879701041e5457d8b7e15f2276c81309d916ae26185aa8b0b15342c241bb8d2606ea497c04913dd23e61b694c491130d5c44448d5886e602a452c59b304d220e05696de90d317b4452417f83da5cea042c17f01091cf639e97ba909b0da4ba2484b803a0a1404b94028bab07bc67045c38baa5b322bec5c72d8513b6156950888f7164caa34335902e5a12199c5612ed50cc60ba970080ef03cc03b42ef86fa064a175c09705d60aa41568ab285d72df404b41a3a40a03ec80c4193832623e40d14193832623540d1819306f60cc417582ef14420c9473642ef85de068c0c9944d1042025c1088a39135e07c4a80827b017a212a198c2ef147d0bae109819305d61c6c16f42eb85de0ac20d1c4ed08ee068a174c16d197d0a3e41494ca8347220c4e28211012e068c5578ab313aa1a4c13d866d1442272481583250c3a39b20d1c2130422064c9fb81a313320a3c1a8892e851f084c108819327ee068c4cc882313aa163c4e2828f0b86025c1c6820f13d2281c19883330d260aac13d91710cda53d41748978851f0a3c0d182130422064c9fb888314e20bac4aa8a21041e5c8a175c0f909d90a3e147847b13cd0a3e109821103264fdc0d183511369068e108819308f627340d189e711063e64538809714fe0aac0ce8a7483472734109821103264fdc0d189e9051e220c542428f842608440c993f7012e271454c82ab033a2a2a0d1c213041e0a3c8bd85c3066a273410882eb04f627540c9868909da540442680bd13da272455981a326c64e32175c28f10d2025c15584ed138a5cf451f4291a8964da414b428f8b8627344ea857d012e0a3c148858f03260e34108833505d63e644e849d583e207bc0f589ed109a26aa4e8c8231036207c559832b162d27361088097140613b413d884d138a19b45579485161927264f6855b153d271646a81928b87064c2e1939109d9170e4e48a210326084413d86892a0202f44e489c5139a170c1a889e0939b27244e28097050a0844501975306a246324e4c9c50326025c10889c9155e280c1a8827b231a1a241558b0c939327142768193012e083c108950104f619b434489c913da2acc54f81eb0d26156c815861d0226093a4e4c66d017a025c10781f10b860d445038693055625e408996be8b87064c04b85c30422006c8c682ab140e2b24aaf855b160646543e78573232e2bb41ec84c723252716109821103264fdc4f48a95042608440c993f7150a24be0f582130422064c9fb809704f619b43448a8b1532156c4974831938a157441849c593fa150c50148318aa22bfa19dc8d726ce237c1c680df03da268417881c48673205cbd292ed1355096619c82590675064e17781928afb025c109820f0422463c8d0828722f50bbe109832505b1064e0c98a211062064c04b838d050a084c10782111496286c4e28817139259344d791731d3246348d080df03da15f4148833511be235c0e295a302820bbc396830914312726a8080bd102e035451489e103d22c8a4e2ca4b06a6286a4e0c1ef2ab616824dac47b14dd26ce46f8913198520c6525821304220d140bc8193106228841ab89e09063064c1098211068a05e41a68a21146e278440b81e91061212e336948684b30964425493582820c02081c0bd1269025e04b820f042254dc08149b1805217442168ac90a82156c2ac8b03140e59cc58d41938426064a23dc3150426083c9f8438b829e127a081c097020611ec4d8847c866f0df44d542e78f0e07c41c5858f02da554c2ae89431266232442482e706710bb627f8a7a85d70cdc17582ed27f126c61078211274d26b61c0984e933b0384bdf499994060d4454a4955937626e41a889aa92631574a24490f89521382440d4670ae21fc4a1e4837906e27d450689ed0cea0e160f68384906f03140f388370d2203847568f09157120de5719351154515f61a997a4820703d4355810288f708441078097053e54c40e587f5274e5a1c23d97030b4e15f42bc8ba68afb025cb43820f04224e9ca9887f5053e072c23d85a72e0615f42b78ba68afb025cb43820f04224e9ca9887f5053e072c23d85a72e061624b6a82110faa09e2159c40d056511ee3fa943d0afa08845d382112c4d025e9058a51042220dc4f281e908f6025c536881706ae09e441880bd14be29541a68b23149d025e04b847b11a920c6108827b04f219b405e90f088f7295404b8931106211ec531483190620dfc5364831921e0d3c41b89e52416) (ReplayFast.packedGroup 6 0x29c0c7944501ca025c156881f0d2601ac4568977272e553c36085db04b210e421e8ebc8633156c529418f831e064a035c097032601ac0c7cae306f22a8a035c1ef01be0ab4435810b021a00d440f894b0b42163c1c694451d02028c21d831909e6140c0e2818f0ad601ac49f431981be0ab4349831912de4d9c9cb82971b5a4bac99e4319855a1a4caa786c12fc24bacae142599b5a23c497440a785ce039440f858f012e1a4c0c9834f071a029c4e1895505565124a2581f12d5615542a187a711be235c4e389cf12a2244c396949307b613c4ab789ca814f0394173831903de207c04b80a7290e037c15686930d7e25dc435810d006a25bc9b38913287615740c9834f2986284c5348338814f029c33680970aba244475e40a7812e0ab434981ef1426037c40f83390676516c04b82ad01be1a4c0f78a13067622b414b93970cde19cc40f858f041e1874053891510da0434085807900ae096412789a4814f025c15680df0d2607bc509833b115a0a5c9cb866f0ce6207c2c7838d040a511474083b9014e018c1d282592a1a3af443285430f4e254442387370e6a08aa1d2c097115a4e5ca2280a707720ab406f8693052e1804337867303de284c40f858f071a081451985430f4e36b4423895311fe1cbc4ae4259919a064c1a78097071a081401a8d5b2b8e1e1c42d8953014a096219dc66f03de252c43589132b2204340858035288a028c4394339832627d41bb8aa2820719cc156869303de284c06f881f0b1e0e3446f88d7129621ac9b385a1021a042c9cb82970f4e00d405086010206254218cc09705ce0ab434980e503de284c06f881f0b1e064c1a7838d2fba5ea4a9a944928960a4433987a711be235c46e895110d64d9c4b9860512824e5c0dd80350142040e3aa885c81cb025c173869303260d3c17782ad01be0ce40728103155d039619c809705de037c17382ad01ca1a4c0c9834f0632040c4f6431986720c6417382ef0676025c06f82ad0d26064c1a78ae315722b3c41097a92a6a5e9421e89b2867717441738029085a064c19c809705de0ab4349834f005a008c00d833b17624e544408aaa86e7064c1bb8a0286730c64173819306e61abcb818ba68633064c1bc80e503260c641c189f48633025c17780df05ce0ab4072869303260d3c53589ed10425ea4a9a97a511be244ca22843d13e10bbe07282ef1355039604b82e70d5e1a4c19c8319138626e452589dd102629b4175816d012e03942ca8193069e084c107852113760e9446f88d7291a4d9cad18141052e1cb41788309136d0c660c9837f06310cee04b80df055a1a4c0c9834f02050c66532809705ce0ab40c48193069e00b40118029003620dc5d8819305ce0d3c04b82ad01be1a4c081d7a9020654d2173c19314ce0bbc173833b06320d9454a431983260c643d7837103260d9454247af83260d3c04b82a9289215742ad854515160d343f18b088633064c1a7809713d226d41a68361141a27b4418831886770b9c4dc833986ca064a173c2ef14ce064c1a78097071a0b9c19c89ab1386274c0f5816d14da165407289bb2896512446f853d0aba15142ab8913038a27744e789c71986524c2798793081651944e5433983260dc419c81ef012e037c173832f05de064c1a788cb126a512c19d88df10d6043403c8a1b0f5d24d610289ed135224d2465c2ef119626c219dc09703260d3c411891129110ce6533819306720dfc589433994ce26c41738ad905de280c5328aaf02da025c34c859503260d3c19c8a39102e235c19d95a285cf0bbc533809703260b9c1548a29135e0dc45574a2983260dc44f649af83260dc404b82e705520bbc4d882051352232c49ad4bf15710b9e17789b114ce025c014801b1386274c2ca80e514da26bc1738a2913b90b9e4dd89ab02da07ac0c9834f012e0e34109820f2aa60b9c4a189b7062624d44244a6d872e2552535c383032528e60c9834f012e2abc40b97a511be21ac4a0820f14fa01e451c864706260942534ccc3292653646d6890510b258c24d8ca67032629a450389b106ee0baa4d8c19313620dcc55949b1961a064c1a789b094d3299c5868193069e29a45358b1b14da2acc4d8c9b1289129b61bc819294d7064c1a7855d289229aa534ca690325299e0c982ef08ea2b745258a6714d30dc41754a679636281c0c98a6716060d3454c878702da29a4535c371156529a64eb8a0703ce025c34c859503260d3c1c68213041e205c19c88df11ae52344a881410e5a0cec1848a7e94cf275c50381e703260d3c3c2855114ca2acc4448103295929961b8819294970dfc0c94a298d120364b6a4a1b8ba2083c7a3824e8f5f025c06f8a1b1496278451087af018a28a2531d6770b0929860ea81cd2f71297e2eb816080df01cc0374a5d8c7e18cc2dc4a5b903e515a52cc0c526a9295e0c2879f2b3612941a444978e22125c26e4a558ab24e321bac82b0e4e0dd43ed4a5193f206c2527c1f3273a06ba523c0f3006106e638081b894870e040bd8577309d28ee18696f286d30da4504826b108a16e251bc57502f6613a51ac4932aae15ccb5748d982de50c446c960e946707bca154a2d8002003409d4a1d808e4cd41ac4a198f261f6250bc56d0b4e0724aab4a138ab25fc244fc383036d08ae44f822a8c5b1ba426c93c68c5718b42d4862a8c2b))) (q (ReplayFast.packedGroup 6 0x19dc2928e528a87073c1e28e1f008a177c06584310b2e16642c38189130d107e2b580090a92107c2a1454987fa56722a1ce470a4b53540e7441f839e0f1406584310a4a12bc2a1425d8ad6002444381cf0bbe09741e28e1f29324fa46a588e486e70d5c499405d839e0f1406584310a4a12bc70f867700b9073e20f81ce83bb4cc499141cfab3a101c0e785251dfa0dcc004825d0bba1d6c382895d12f9073e0ee81cf02c6032c2188677083e3b8c7208e050242387c02195d710ea224c2a4841f2b3a381470f8e41019610c433b8ee30242575c438891707fe3b5c6b982d31d7115ae203959c8a932534004434d869a5d3a2a1c6771e0914fe447883f2cb5149e2df864a8a4b387c7148e1f098e3812290c0391a1d146e42c86148a33110cb9b44f3808a0e82278c4af1915112601c97f28833091c6fc4417a6e61852209cc6f18f90eee27583bb2be656e2207c54317350f960228986877713ac99e43a58bd65d721a6c6db0dba394cb2e8e3686732f8c5ef850717cd017602e8dc683c3010ca6b41d78a0e351a065c0cb06fe0df419c40cb819614f40e781d703c206cc19c41e18ffe1fdcb7640cb8a7a075c0f089ad01950cee6278543188d032e06585970b320cec68a8d1f0a92342219dc33b0aaa14fc68c433b9a1a150c68343398196165c2cc83371a3e34542a88bcc866f0bc45e8854317950bc62a2855d1a310786065859905e2038e07185572e85038e5e5853f1791032e2cb859d06760cdc06581e101c63b7423e83fb080e03e47808d8b00b200ec260807d10b223bcac48e4c83c3032c203843301960cec2cb859d01c6360c23e83fb01f23b5c02c93371c81038e20080cb866e0cec2cb859d069a10ec219833901c622e423e8dcb01f2360c0048e9d04ea3a1c0658e4081c70ce419b834d08760cec07180090b2e167423e83f7080603e46c38dc11d4209d474480cb1c8d038e19c8337069a10ec40481e10b3616641d284031ace35e41dd80e312ea087c6c782a50a2e13ac13a8ca9050e35d21ddc3b9001209743fb88050b3216746cf87750bba1d6c1dd8d8f2cba221c6bd820d0dba577c4bd888b081e104c69843bb8b36166428b8b66874b01e4ace4339866e0cec19c8dcb2b390cde9dc8336869b0cec2cb859d074a0d3476e8f230882371423e8dcb01f2362c75283bb04ea3a2a1ddc009019639321d2c0090676165c2ce847d07ee100c7808d8b01f2588c726433b874a0eec2ce8599067610a435784171dba100c6c5800904ba16742cc842907ca393220bc3bb06760e9400485df0b3a1664214825d0d5e59a472643a5877616742cc833b085210041a686cd1e45032e01c894d2c4622341d280ca87770eec219843910121fdc77b84010da50f962f08ebe87771b34004825d08661abcace84031c12390219dc5c50b9a17444f3833a805b016401643a591323d021b9c6db0dba3b8cb2e8eb886771fdc19b833b069a3c8c2198ef6869b10fc21c8edc867716f42e885cd0802016a19cc3391bae10ec7914339888a10e46e243378b3216749b6841f066e3bdc2228dbc866f10fc2208dd685e3165c2cc82f117c62f342a38bee85e3165c2cc8dff06663422177c16f081a1124483890d125a115c3f4852685db156475d42eb939a2812102c0b502ba4d4a081c5591265039638f870f0b7100b627581210a1a248441e89172be9008e16782d1261d00060c9802300020dfc4ee40018046064c1be837f005a28340728001163503961028ace805b064c1b8837f1571008e011819306e20bac000c46b000100a646e897310261a4cbee954f02061b02011c7a3000211ac23482ef004600a40728b0c8053025c40a81ef0ab216844a4897304560bb2011c193005a008c014801b15922b141be837113e25f745d842ef83260d3c04b89bf05de275c34988130cea4e5435f89cf12e20d344b689b91afe159419b42ef937e00040c9834f08de274c2ac944912a90bb60c9834f06fa0dc4503893115650b9e22291ce84b31564a24422b902619d4aa742059042064c1a78097018a52220c7c1ef0215043640f86c081cb025c3498193069e2c4c33a955d2f520dcc55740a78cea25e2052c55111b101ae0f385650d2900060c9834f012e0b9c34980e5014e0bbc15680df014a0004bd495352892512c148844511be235c46e886b26ce25cc4a09397037600d402b806a814b07bc06f82ad103e1a4c48a890d115e21b44a1896f272e0a5c086810b0b42553c3608057006a1114035c6510bb619fcaf3896880030b9c05382ef031e03940f78097055a207c2c78693288a3a04035940b000250ec28c851b05d9000604b82f1082e10641dc80df055a0814000942714663af47128943006a01642ed85ff125a19fc99589630f1202941dd85248003025c17885450a32146c11581ef012e037c15683db103e163c04b8693071a084c10780010d824bbc4bb896f0e5a13c4a4693670282096414b40018bb617fc97b896312d2259441e8861107e571c31480010a0e0f92178c41903de037c156881f0d264e5ca4e88ad26ce252c435896f0b4237c4086954f0d8200d42ed896a85db0f6c04b82ad0d260e34109820f11561afca7a89770e5a13c4a46814104b30bc418482ec845707bc04b80df055a207c2c78693071a5434a7c886509e64d9c4a8829705e208aa035c2ef05ce) (q (ReplayFast.packedGroup 6 0x186a573c55515ce2f8a539c4c114e526fe4df9218961f07cc9f288aa961b574c1359694950311e40008a8096173374671420581620812539c4c714e52c2627184e70aea12a2583cb07186526668e891a32222266484a4b0796760aa46024a0394063122560c6eb15812c16672855d177914e629d853909aa162a581c58b0b0e14b42714b01ac92039cb6c4aff902252a24f7c30313dd21ce29d84d510e52bf65738bf70abe2f8a57dcc65182e30ca57cc0b703c52bde09581e29407280c6274af59d62110c6d94af382fa292a578cfa708863ec2575c14f29fa201c2804ae995d62ba2577cc1f18220c346154aeb998e0d5c1a88c2c95d32e8c5c78b9095cf15842b28d4095cb0b2c1a34ae383d22b8640b94aa94331f7c50c858295bf01ec4b44add8b9a199c549841295232a44b084a8193922a0256dc1a92d96139a31cc1930c721dc49f14ad9816a09ba56bcb9906ae31c22aac59f2ad6155256ac4df025a3692569c71513cd2b462c5852b09c5282e4168a0a8aab36d42aa855717a12b3eae982de959b15642ad8bc495975b641be95229417282c3694025902a00942d04ac9856e4c924eec9dd082518be416862e958f0c5411d4ac3904e1f72560c6e90261077621a81dc883f107c1674abf8c7616e255ec1e9074d2aee3c9841295731ff43ee4a0b8d361a74505456b9ae215aa4d3c3b9134d28369b58a0c913b075444e4ab78a82156c5cd4aa38ab22a8a558c4a521e51da63b48ab086870d0c09582ce956b00c46d08084816f060c05b4ab385be559c1674ab18eea03920d4c4e709c606a42968586955f0b0cb48454b81c63454684854b1799038e5f080e28aa72ab45c98553172d2ab62ab966e955730e463e8c27173a2aa640e941e954f31cc2a78b9c954b19cc3954aa38aca2e72280c5012faa16e2550c0451fb92a7e3508fc682a30b140a84a9d97422e341868b9080e701cc0a783f4953704b42714a998b76171c395415582ae05545494295985e3124620829518012a5e813843d258d2a5660e8c3f061a3212549c60b0e9d2a466e493de83c318040f04a8f808a4182546cd091d76336a545c5e7276903ee80080fb23512a263a3948a83b307649c14a87864a0b72542c04902c92a0633585b88cdf19bc1254a7fae3a161a53ec79d0f32297253dc5d126ad29e6613878718fd29de40d88111aa929d62f485ed2dae45b2539c9bf21ed19be307866e94e31d041b74a6f90061fd43bc49e98c1a5f5220fc3910826107c4f44a6d900e076c27f4a6b85ae139a534c8270da5299e4f984508e1b1a6c38696b8801300241fa41df8cee4f1a08bc1cd03be045a1a6c68106992016402823a830f292c34a818694cb07d40d84a538ad619ba4d2c24f04a60c4c4d24a4b822a04440f14a398e8e104a514c3950542228403689f49437550423e4a0d835240f2505c0e52299281e453840894072e4ca208c2093eb15ac12049f183d6079c5a042ef8a9e0bba4f6c65b13d31e642dc49dd9e521d242dc49d79aba02024e9c40908d6501a4e7c3e90811272e09693c6938f5ba487449c59fca3fa421a8fe69387270c26784d12469270e91784d32479133626690ba937f132426584c525191d1e3a587470b7126f63328412937709b42dc49b98cbe16e24dbd5d309c51f2e8a9875b229d1f063e087cb082526d605880f6936707cc0d749b18ff2202c36949afacb204f24d6c193104e27ac3ec49ab83a6072c0d742fd8c2e0bf22d7c193104e16bc36949a989923da22cdc21f1ae2166c17f87750b71269673f8408930f1c6c4bec8250fb125ee12089f902aa078a4bac1d3039606ca4b8d6bd187925be0d581a703c525ae12393ee8a371324b3185cf11de003428d49698ce6166c16f4965906a503a488c5ff1221211ea5a875b108e239a4b1c9f30a4925563e2867292a7119c23e493f808e17b46534935ac0e596a48ac24528d524462ef8e42920f05740ad869491ff05740ad81e291b30c4c73f48cb9c9e1dec2fa89f291730b2401848af93f2078a456c39105921a5401848ab8bae4c8205dc0bb006122764008538910f249c28548818552301a439c9fb0a7121b63c9818690c30b44141485d876e018c4de485b825a00c20c0c18102fa00c2423c83f0c5520de2f795d082a305440984831a61e32aa3a2c7452afd2036414949a901307fcb89480580e201b40f147ff8bba4b5a3fbc5e928390d8e3ca83630fb51ebe38a8a0a8f4f02d40f1442d885a10ac33285368f132274238429b85365b6a1a5c18506960d2497a9695292101be2f3821680130024037461180121842102c00904091a7e004869e8eff0024b234775801259fa39bc0092f091cd6004979a8e5f002478c471f801260da376c0092e7d140600485008d2b0024b63467780121bb2339c0092f9919be00492c28c530024bc6460580124e7a2e8c00924b11676004877e8b370024a6f459980125592096c0090259165e00494e080cf0024033456b80124f322a4c00926f5150e004937c8a4b00244e2443180124bf220fc0092685104e004880c83c700240f1434d8826319219bc16d0f0e51e212ec9f30ef1073e5f8833680bb398c3954009ab3a101cace88090fee002402e88870a86372c065c6890da5017644381cf083e0974275805d019600242188e670eb60d32218cc8b039d032e00480cb0862) (ReplayFast.packedGroup 6 0x346c64e948517992d563dc8713141217444024b278ad62822329c653095e131c21b92a288a7114c81a413f96b62de409f8b6c95532c9c5548be5177e07b44bc4b2796b62c9c1a88b549c13587cae88dc481770fb4231845b017538165c98c2f2ece312a314c6291ffd37fe8c391829bc3148483e4dd783da37823edc1930d16265c3ed4cc1832a415a2d5c8690bd61784948455f9bae33022a5c54b0ac61584627454b9746157c5c944ad895a16aa199c0e30666152a27ec14f09fa372e3f98dca9bf3450c64592488b5716ac94684af2559378634989789baf4a2482b84372549151e2a585470ac22fba6dac17b0a692b9e5738db4900b20142044dcb8ff6200c4ee4dc7a81208ea402c3eb08f90d0e11e8805068615aa6d0c38d30712f4e062810895532cec0628aa88ccb2efc5f28b270cca2f4a314c43722b911c631484709b171fec401880713b92be61ca847d08be1f82418c8312ba5117e32e845f15f1075e69b81d71a81337e6559645094d0d1e1618aaf0ff60d1a527ccdf2ec62f323bfc1ab034e1dfa33dcd8b0cf521b611e856b0f2a087c6b8823d047620142b5801f004221b2518cda1149d28be23c86af172e28c459d8a2f18c2319ca5f8c229b8b27ec29d472380ae18043914dc19722031459a4dbd8aaa5f9468f4d5f8b2e357c3074db18e8e51b26d6d7371c65368606b80d10bae33aa3d3c0b10f4d183e2cb860e95532e5c6328c23155230ca6cfc88f0bc259026c7c4792cad270e57483aa899b270c85984cd21812bc65788f589b174c741e64d8799622a92628cc6116765274628440f8aba103a6c1d74711720d1a6bfce77047d35ee154830d17f51c8e9e186268e231c4439185b89af32cd44998b40955b2e5c6198c61155a3aea61ac57904fd27a66248c2f1726311c2a28eba91031a5406c41c9910230d20a9c60d0c1627a40a984f914da072429585a69aeb179cb3082189ae719dc2504bc98d422f226b3c26b2d91358e3b78bb90a1229ca6afc26b0b71357661e82a9181912ee62496711899077e2c181df097529ce5dd8a729ab710cc8f14d559916489a280c14f13ba140440198232ef5352e9d4834c833b2e8461e819d1899351e0a792d52faa0902698c3fb08cd34666248c450a06310a687cf9f1689341e2e885b88be717cc9f7460fa99a16e2092c60f024933b620986110e9d335601d80451ecd332e26384c921810dbe4c387fb06dd2c5e09382ce910f23ac3ad88868e13574c27047038e1216b43814a73962e332c1aa8cfc854f02e415343ad8766132c4e2402fa1da0eb4262802e937f29cc4df4cc1a51239cc8b1476f99aa1dbc6768355198133563b7835706a233525f1cbe3255e12cc87c4be38962132c8774bc39786453a3bac77508e10cce1998be299f717ac95c42a78b8a4f4415341e18eb6078267acc67186609646304bc3a52249ec8ce83f921b12c5e5dd8bc2858f0b1cb864af78d565baa41cd6fb10721dd24ccc1d1162d0f464cc83d11ce62a3a4e3c1830a751b0e88990fd0d86442a093c12715ed12fe41784be938b27144e3843d0886434a678c6751a81339698085cd2a09336e58e875b23c132ce2738579174e2df2173ccb3200e0b9c8e54cb3996610fc2209012996747bc221900e96cb2d946858cdb19fe1996410899c891f32cc2474661a21e322c8da45438cc219942a1851c99c746b42649090957720ac55d4ce1a272139a4dec66113792f460258ede93eb2f4402280411fbd181603497830c091ef63de978e8c0b18144fa45258a4a1f040c94a7f94fe138a361c3bb222d0f467b683d08a031b0c2804cddac8609e2649c0471925335e3ba868c999320943ed4cc787fa254a536ca6d13b928e61c98a38996732cca7490128e7b1cf45044cc386b2324c10a4cb3886a32ca65ec819267132ce21e900699630e44574433f867e32a6b2882ce994f510460f423784ce08da64ac74b28d52a860208aa0992700fc0218fe487a3266473983d1223e58dc8854c6f90061ff437b86a28a4f171c2934c5f83a62282616cc2318660d4c6334c2181365a3a5f4cbe92f65305e108812f2ba6301e134803097d3131c26191ca8cab19548304bb7a0f212cc8bc476f976e2fa41a98bbe8b933b242e484cb23e11da63b7876897e35de48d8875b23652f9e5d08c7d190a51046154be1a43a32025efc9cd05492f46803803d21292f2eaa8944f01d21a325e4d55913b52f16887973723692ed62dd85c52c8508de11b85b897635bec32f8278974f17346494b8f8b9a16fcb214b7d89ce138c2b684a8956312ac5584a0b88f200045054b6785ae0a0a5afcef110e12c6e58d84371ff52c768e891e5086e405258dd27b19164562272c5df09ca0f3a58cc4e305be04bc01184a8962f07240d74029855e00a2507c09b141d017e0c9805e8e1b1a7438647898cb61e22572c5e71c310bc62ad82f0892f15cc24b47578fc61d5a53bc47700012816a988a0493ff026c4ff44878b7a121a4e8c56513a115f62e6857c93ab026c4ea47998f322b923cbc81914ed0d8e415836286871bcc1a140858f2e021204dd6870001025629484d50b7a10bc01385bf094d023604a808d01360004018456b843e15aa35dc8130d7500462ee8010962b0abcbd44b1386aa5f3a4e8c3552a6518a632c862886070c0c4e84b118d0e11e400089e71392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ac1c780210f7e1744191941681a71a1401085ef100a034c1c180eb01aa5b640c981172556039c96296490f7e1f2407440d381a62f2c40240d3810a201434280210bde0c2c08b95792556034c3f1836d0f2a564c9e4826301d21fcc3b987c90f8a505c306846d25ea13fca1f94a109ba0882074c5d12b9a357a069c805022e021401085ef01a61dac31980e90a49034e08b85ef27a6505c30482b10c1638e43e089d8819f51d47ae8a8c810b20140108247010a033c1b687e304ea4ef40e8817d0e720fecb7040cf810a00841b6880525561f8c31b8dc9141102164028085070603ac06a8b00810b02140108637063a09dc0c98a090bde265c123880504ea54dc342846d022a04441fd86ad019e125c38884dd0fb6126c3fc81870e71033e067814b2dc1033e13b819301a6033c07c8739156a038c0ef8d71000e3954b718d9083bf25540968127077a1bda042c31d100a0214236963a810b1f240108637063a09dc0c98a090bde265c123880504ea54dc06980cf0d0a295c3a2846d0d5a20e404241878296061a042c583010a2ad4b7081d103b6077a52bc3fb00410c761bf8021048e064c402831d13b3592400b802713b120163428021000220141c18a570f2a558cb4c827516aa39341658a5c9c9b0e442f794170c12182c39a81b696ab295c4028001004218dca9d8a0894af2014010832507060ca400085ef27a6505c304860d08fa151c058d54104f259245a880b0900b2d54010880500021a147268a5c900b398c5aa80210bde18241b683910f2a505c2e887c50c161cd4306847d100a09d49d293bc900b0db413c88f9100a119c9fe84e714ae02e2731c02116aa000431b8a091c9b0db4165970c9c83001c6458e3296ab0c5419280211c820ca4b3a837f0002149c16795fd05be1f145aa4e41864a008423e83fb06520dfc13c85ef27a618245a89541100a119a5a8d2bb2c212d3e5a78b510a122d2a058c0b108cd375e3f4943a9aff212c14f4d198596592266bcc8518fa15745d0402186420082659d2f504f10cc61508275066130b65c580c518012efe87e8c8b22e92c2654d8b08969b206435f4a07989a0c6460640bb977e3122010c021017607fc20484691636587c5034b1b8f9e4f72010c0bb0042185cb0f81ff081211a4503c07302c121b65d080c51689185e0ff88292fad008605d84770176281c010824f2f6a07fc336830b02c22a0cbac81491966301459d8c331bae318a229c4530eb640c492d924a86872d445a68505169508f6bda8e0518961a4c6004021940e02ec11e821f1ae207fc1928315004220a41a182de847b281c05d821f1ae207fc1928315047a5d84b0f861710521cd4bd1886c940f281c58d82751c8d2c6e0c980bb03fe09e41328b1a940f5b4c18a8a069637013c52f4629991618a43ad8b1a96b740148da84372371114e229924e8b33587c6bf4021ac3e2e9c121802100da01c473b81f90b325c9a58cc5a319ad1d5e26b8e411c5112b63ab88f888c700ec0228f60844308842569474817702ec13a96bb08c520e62be970c8e7b30b433044638176118c737840888c7118c05d8273081209d439e865f2df611f41f683151071118e05d8275064a2d6cbda840900ea1cf432f830b08c5272e6028c3318c6504c59d446388122e9cb7d847d1c9a0fa42318b191a3256b4bc781f31eba272c6444b5b88120c9450d8315114d20e602782df182e138a402c21103a602c4b248e630592013c523473d88fa20e405d8211081220141f4873d16320c9423e83ed062a4e3a58cc24f069920e605d82110cbe2d6c1398805141215f416f4769974e587c2fa980d2e0a119a199cde308cd02ee1998bcb0175118606880d700610cce05d80bd00f6399c127846104ee064c204961f066611f45d397b507d22c643b48839062a1d3a58cc19306162c642a38e4c9ccf102423e943511b1118605d84611797034c06782770326045452f446181762f2c127827703261024402833308fa1cf41f48277032602f403d846106992f2e3458bca964f1ee43e28713164d2b1eb698ac69797102446c9435179611f246cc8d900e9151e06b80d103e6297a199d4352a6e11f2071c0e30a8e0cca582d10f1f0a00e45824df3a21e46fc7c28f97236d2c1688791bf1f0a37cc8db4acd959a2c12729cc8b2395337650489970ded27d6116824e913f15fc44f49e993ea470c8df91b529de468209ec9f51e62478458e813d0bba21d443b88eb13020f3caef91a284433d744f440bb864a02ec13c946f291e33741be82d7062a281c14f8e532f6a5d6205dc279009e51bca4793a519ba08841be82d709ce138c20480bb08f9394e6338c6118c62cec61997dd172d39362c58be915592c2e42588a08cef4464b9b91ca88c3572c342880516b6102450484e308c219da4ecc9d9291d293e5278b0a9c8f51bc14f4cdd8d0a1a2c66e4e438c52454a71bce3722893906720913b20ce45042ef95489c83322c8fd94c1218538de3ad91489c534514645924a9c3f01d411d976100da119a58cc31509ce2c64271967b2e112e265238466817744a405d4ab38aba2e22198c331156532f63cb8815103e3562523c0ef148d2d6e4028710949f3aec5278b5a88431fd42104c9d824e1cba5dfcbbf17392a9e55b8aa6977f2d0463d8c09197a31f25b6c7f50c350ef63f983bc96b7) (ReplayFast.packedGroup 6 0x9e4243837d05625ed49d2805f094e4f1c29c842183fe2a0a199c325004217dc1ec804b0066006400b80152a3e0004336830b06fe0b7c13c84212f6a2b1c199833f141226cc15893fd278e017e32a8215112a2edc5f188571f86112402f44218bee0f6400b951f06fe594c13c82df0d0a006400a866d095a0b3c2e3824116a25504210944d08f910861ec801500320b7c16785c70482012cae994050066550400093a501a613f429d868f08422bdc29e8453160a3814b878aa90caa2edc5f18fc30c42148402f4453af5a1234b0a8be30a0a1d843aa8c53184a255c63443bda0aa320a1d7c3f725a90cc600083f7171211f2184d2e320210a8614c823a853b0fdc4a9423da36e45cc8dd83bb2341017e7ca875b1f210086010840700bd061e2d5886922a617748a740b19caa065c6ee401d84f202c42338341003903be9248e732285017e905805e81d3000410289b510b5033e0008031040a35fa02fc1870cb2202c3fe87f51006008404c800101d203bc185961f174e5bec02f823d2da224540ad815d0116027404994fd27b2139cbda93b308ca4d240f189f92c9e033a11ec05f030e1fd40108099000203a40ad815d0116024c9ec8af880bf03bc0c386592df6453407781870cb25becb0f8021013200040ad815d01160274049823d0d5a017c19893b2847b202c234846503c627e4581405f81d200840c3880329fa024c04e808b02ba056c07797050bb21964b7d8ba710161fd404c8001050a2be4198805f09564d04271856d16fa528408c9675025a0c2414e813d2f5a0a84b0a405f804203bc04c8187174e1964b7d815b02ba022c04e809301d2200c0008af906621ff43fa805f04ee565406c972d2e2e4e6c879848d0e7904fe645906080bf00840778099030e1964b7d970502b60574045809d012603a400083310d560a142ec80790cda017c14f827901b60d3c185823d2eb230cc6328777027d08f6b0a823d0919017e405827304ca0a7402f80311ce21622198c7fd0fea0c542a442a18c5237fc5e1875b1c8649fc821885d24e908f611e8bc306620a8486984cb24fd0cc6446895b042e417c721875b0ffd0a864518899131a4664717916e83c356a411d8299025a276a0c3c32901de587c010809902b60574045809d01260784139800124160c5416b8241030e04f20f0c0210126022c0ae815b013203bc0f08021013a022c077961f062a0904905809302ba056c5d38099000204f4bd697b52c2a5504150848704c60cc4378827515d2114a1b1c00102a659d45c44343a39a322c88d433385a2346218ec2651afd078616980012c7e5bec32f8279017a01ec34a803101b227e4c2784d7026104f6bac8f6d177e04f4645911f20c2446c3ad974f216255249f486d52216445c08c82cf05a2305c4568278827b47348e8911103c24252077c329004204f4a26809901de202c0ad815d0126220409e96c10042026458d861701de0574b8c8203013a11a4a2687a300f20c2c18e97b52eb219941998b64863b04f49ee80210132185c077815d101a03a440194fd0116024c10182790d5200044058205053a200c34587cf0b4a5d044f28cdc827b008404c800101de202c40180e90d1611f423286ab08ba1a9c351815b013a05749668093011653f40f197b5030627e4b4d86d501de202c34287a30cda0c2c06784ab0e2215f456a85c30a7a1f54b7a89e9149e04f47988b1d19b6047cba791a2819f160c37680e323ce033a077c021013200041bf80ef289a5b0441480e90d0a1a2c3d18079061611a40ad809d02ba2c6c101809315d620349d0831d2eb219945b28333017a036403d869486672d6c1b18f30863b0c742468d7321e50c760008395100229b41a140ef8042026400080e908fa113c18e815b02ba024c04580ef08be35c40038e9f1d5e37ac2ef8841099213ca077c02101320004074847d013a022c0ae809302b62be423381d301de0ccc523413daeb23cc409e8363963a336c0ca9411200d0cce010815d013200041bf86850d160cccb3a81b30f7e1f242bf8a6d06990cceb2487952b010c7607480210132000404e815b02ba4b34049808b15f25ed20a9c0012cea27f2074c3fd004102161c88af28043008423b808481cf135caed40218042054c07387712d621892073c15300420c7432480e708e20e3c00397b501d1039e010864902a6039a18ec02102a60c94312422180b24dc403f85a92b7a21420a9c085289a021423b808516360ca40a9967504ea0c9404296c1004217bca0b93d30c12149c305822105425ed418e8e410e6a4f7218ec4ab17d2129c39a8ea7095e001a158d7b5180a318c5cb8b3b18661a4c0f38978847b131c26490eb086e3faa110c829101a1e4c0e685d082a70ca41bf808500420c94a0b84690a4e17bc30496c10d0a0c2c13c93dd25ea09543058a77105217bc33685790f9e1efc2b7873502a61c7c00384a1047a194c4e541df86a23342042c0852c3e00841929720830f0a84bda417d9ca64462075cd1f0a9e354a074ce41098e3aca073c39508e1034ea3782a4810b034c1bc882b075e02149c881cb00420c7c191838f0bde505c304860d0c162aec199847c810b034c415838f0042021407387b914f5039e01080d3010a039c41583790fb6183421080e906c64e44058847c81d317bc9f787890ee23322073c08501a6)) (q (ReplayFast.packedGroup 6 0x27e49f2984f0062039c09840cf82f2022c049896508ea013c19482d30d0617d436786c708d6100c1fe8213019e2a94aed858b072258b444e80eb1ac600bc1dd40cf8d0600042fa86c70d9e2bac109815b02ba0c5416987150336033c1c8982f0446115407b8ad4819f137c25586830426056c0ae8965062a00040e78b11100e220413c80e9019e046424c80eb0abe0784574924883c3322c2ef93e920e1073e36395a7105607847748b0a8337161c26b9841138e276c3fd88012b4e1f020bcc475009e0b4c0cd81cf144a05e413a89b2839f066c02785f500021b3c36381cf08a65e8c05e951f00f60ca45524453809e17d40cd80010d0611ac10981cf0b02323419483419532576c6e241cf8d9e1a0c390871513ce073c9ea8f0c839f1dcc2ba84090f4257f4308419b809e0d041c880010d3e279c0cd83291531066e00083410722013c34f89e705a61b1c22a982f0e420c849fe93a5068a09d42c380eb05fa1cec0cd97771aba1ebc4b8850715ad03ae07581cf179a2fdc2a68bee86830c8402782d30bea1b3c36383290682162c55295db196237f47688ecf097228ba1a0c68308d6084c363804f000212ac38a93a513ce4ff41a080d315d2114c27e83f709b22c1429a83bb154e595a27ecdf90cc20bf442d873a88a712ac3b98756868320ac4e9877309b214d2109d35b1965013e02786890b55013e027809d05c2013c0458093000205740ad82df0682084c1648c0704f10d0602782df02ba0c5404580930b56259423a80012ba6114c31884050d8a279c166803113b64f941a04453809e0c5416f95d30116024c2d584750f3a13f4229410583da565c08244fd80021a0c343839509fa100c271834c88a70c5416f95d302b605744b295a70806000409e90f309c62c1a1f8c1d9286d0d0687984e3160e2b9c3b7858b237909a64df8b0681c729fc2c5404f8b5611d417085ab0f3a00040718325009e09d43cc930f13ce4ff400082df0a8e114a027c32501c616ac3ce800104f209a416f93a505960d044d989e70c624ff422986f307e20fac402804e8de71024235880488a7161ca5084e10699038e2d5879d064a0c5407186830d0e000416f93a52bfa574c27e85472ba60004b3a82cf0b8e0d3427084e30b0e60546e240e3862a0c9418585ab12ca1a0c343800105be4e94afe946f2ba626cc27e85ab0d0e038c16f827904aa1e7433686cf0d8e32740f28ae905fa280c5f3873b1072031467c8c2728f631fa071c2df2ba614f427080e315ce14dc87986f308a60f6242dd6570ab65dda420c839187231fc53c9777295920e649989709057087c6b886830d9e1b1c4b489e70f4215aa402d2f50a711f8e5fa8bf90ab6355a3dbc44d0f6e1f6e48589948f8b156c566850702062fb23e0c4130c3627ea1ddd1fd24c2494c1dd917e8f7f156c63f47af9f720404817479d80021e743cfc6870d06299a3cec2e11cd60f8a3c4c40702c91dce26d963885e30034040402d896600b20a9ce7702a503ae17880ea867f083c59340b5816a0cfa3b5c09b17bd0a8603682a087df1d241f747618b3e32f2317c79d1acd172e2e5862e890f026c24347558a7a40f23a2c21113711cf6000847915d91cd60008479147d1c263c98ad08def083c4bd46f18cc62b720d2c1a51419084e10988ac8b37084c2cd46ed81361eba1a5c79f06950da63f183688dab0c2c91f46ad98ee151463e46a98bde1a9e31b85b88ccb27b4ab1404f85be013c45c4659a9662f82254c1b302ea05ec2544009abfa00221c2d773185e31046258385166d00269d284091506002232ad1611bc23daa329c22d060d18a64e688a0811b02341254235aab208d440189ee8c2707cc3094621a7ca035c4554617a7ca5ce2309ca3127ca024c455460b812617de04580308be71fcc6c545aba41616aa2e1c54b15cd16ae1f182e08af3156cc2c45258dfe5eb2279cd55225d13760f7967c89371fccb884497a7c2059404989e288cb0c841f140ebad9e03aa1f7c3ef09f1117e5b18b2116ae0d44596445380325c9a224cf2d114225d406c4331809a0a7419881d3039606ccb3a43e38652007203bc2af2ea9017e346961f174e121cbe88a0e803b0084201801d064a00842fb831506fe590c5c78bb51d6e189432d805f308e00042fb93a510e651bcafe98470bee0a740ff8a8302c21d3c0a48b19121d01a60138131093210ba00ec02108060084200805f00d20b7c18a8325004217dc18583d507ee57f4a3793a5003a09d472397b5160a01dcc2397050d1a2e9c233865b1ace0b3c23e81ff024d01de05e80010cda080cac9847d2ba6138429e857f0f922aacb3a83e30e5d0076000866d04f226cc32f868d040611f4aa097b501762c141f1801d029601da1f1d5850d1e5bbc3518e05154e3724a1d970e85fb2e745d08507173101a618a8021064a17cc02f821f1ae20b7c1f180691ad6569c17e86132c3e23e439a870887c70c5410f8d7100020f8c13a946f0a8e39dc15143e3804217dc13c865f0d1a080c3d18315114e12ac00083d5274a11f4227833301724d3c2b992f91412305cae985fd00a208e419797b5033637cc1ad88cf11a620f443b83e30272425a199c8a70fc2387a02fc31500bd0ac60ff816080bf0c9401085f707b2012c0198019002a547c000866d06160cccc23868d2c3e2e9c32d865f0482) (q (ReplayFast.packedGroup 6 0xb7c1418f9d0afa574c6f78e7701b2098c1e0826b271e00cc2c38493030e18c431d834a830f00042fd81870b7217f439d81cf0446086444a888f10ae20fc3138fc521b25fd48c14223a2221f2c6ae41cf830e322c1e7826911de239c1118859107e003430a86271ef906a600e823d08ea139c29e84e3000209f413d80bd069e0dfc1b882d106fa06a403d80e30b0e124c11685fb00b6203c54381cf125e05740ad80a903c5073e00e95a508a211ac23a830b28de50dc0e742699ec241cc4239076845b18c431d822c847b338423592f526da09f2116c0e30b0e1c24540422392064fa20e7cd7905fa20e419841cb887e10d4872419d8ba644442f091cc82f308b4aa040bba48e145c922401d82f2007405d8327039d05e605d801d0c9205e40109680803b02ec0bc804f193e0dc416b801c82f302ec3239681064a02ea067c58f0b26165469440bb8176101c11140bb809e0dfc06780bb04461decaf181790bea013c13b82732ba2024c00089e30dc2125c0e58cc6817708f41118403009e022c0bc80cf04ee09cc336800106ca0df405d81ff08d22e9cb0f8385033a58fc134839503b20a7ca5e82a284d35ed45f88c85168a32045d0955d1819067624b865d301a338421440bb809e0df411e822307fa05e40678273069e19b4000847d286a02ec0ec876881775ed405d8bf10339088e067816482f3013c1be80cf009e05e416a86830d0e0004544847506ca0dc43448273069e19b436786c708d6059420183fd07e2232c575873b04d2335c67c82fd06622b34111855b0552305437e42698e760bf44f888412b3e2a54ac38aee84272fd43f18d2082f3013c06782dd08ea00041b286830d121a1c36786c702ca100c1fe8aeb156228bc273972f0afa161c3848a39059d033e067804f02f209a416b821284d31b34067c04f02f20df406741798d1205e2067c04f05ae033a0ebc031027b022c52f40cf88ca013c16b80010f3e08f436386cf08ea1a0c343830b009e09cc1a7866d00020c54067815d02b6022c049840307fa2bac19f84e7027a28a43c089bf03ae2b9c19c8ae32d66339a09ec0012b4e09a409e433f8616000429e85870e1228a42a4813d1af209e641c9776819f013c18a8365047a11ac36386cf08ea1a0c343830b04e60d3c336800128de50dc06783f715d60bf439d89f11082335c67c833104f215746274331987231246519777018a4f3a13cc7c50fc5033eafe8475069e102413c84e7019d09e62c3858b234a038c3848adb19d908f61b8804e8447088c65085071935088e3f185590a0e32b2109c3e3071e11c20bcc3790fa20f8a067c9bf15ce2c1c67a867680bf1c2c4f9871e809f013c02f8689019e2c6c19f8a1a819f017c342804f0bea000410981790002013c02f8213019e017c000804f0e2628249fe822316360d32111c04f0e4e017a109c32900be013c34480210bea0b4c39387132a3e0f6400b804b2c924e9402e41798e1627cc3199570819f1a1419f87130d52093202fc213009e17d40678ba72c3e1d1402f951f04f1017e10980cf009e58fc0b380cf009e17d4b82868d0cb6084cb1f8ba72c3e1d1413c80bd00f610c40bc805f04f20b6400098210c26022c049946b2cea360ca2882ce80bf2e9cb0f87450002017ca1a84bf08f9084eb5b8212839f10040e74213809e05e406782130446066c2fa87152c3e1d1413c93992e0a000416c84df047a07e406b86650952112406395d2847b17d438a961f0e8a1a34255823d03b21bb211ec2791cee196c000823c8447084c2349399009e17d4067868d0cb61c54b0f87450e421894b8284ab02f20004aaa87730b4609e416c8e770446121c11ed7b50cc22ba45428d828447166c96d4213809e17d406787152c3e1d1439095d12e0a05e4000847d286a084c13c82230662137c16c812f08c217d4b82800108fa084c0b2809307fa0d8a111c04f0bea033c255817900021dcc26b82232f6a1984309858715d206147044223a1560ea42c381c71c11084e07983ed0ed107863f98b6c82f3033c010804f02f2547c5d84179864a033c010804f07aa17d438a961f0e8a136cb82827908920b4c34692f109b212acc23833108060fdc9cc817903f24f540b04179af6a1664574823c819f013c0bc80cf0c8e190c36586c53052229423a834c819f07840bc80cf0d06013c2fa8001049a087c6b888cb0d3e1caa0f0c179019e1a0c02785f50002232c39595db0dca11d46a541cf8806094a0bcc0cf02f2066e201816482f305e40678c9e82f3000402781790c622b4a0bcc001009e033c0b2871513ce4ff430986831196022c049847500f212ac700846b07fa0b64109817909be5284a2c819b039e2ba4714876319ad073e57484f283372ba46fc41798d06084c38a8001119612ac70086f90cda14f426b85872922271c3fd87811622066c12a817915d238a43b18be682f313cc5dc845f14e607bc012850702f2344c0628bec833738041f88279047602f4a5e81e502f22ba4714876305fa31f4b598c8482f313cc5dc845f14e6009467c85070baa038469540cf864a033a074caa30f7e2e8a067c04f0bea000406787710c621b2c36289e70ce61ba43738715072a07540e6847501d2185c81180bd15bd03a60ea838f0b1614dc0758d871da1033e02782d30bea00040bc83290126022c0ae815b019e) (ReplayFast.packedGroup 6 0xd6444688991c5e128215ad12d042a45f4243920724460ad428fc60106b2223c41f888d113217b424194eb0a3d121e10a917d225a100420192231f4a0fdc2f086010072015c908851f1ada0ab43544465842a45f4896901f090e481c2018fa502021192243d01f225a17b41ff950f1f49119602b84012d42488a15ac3ff1f4908568d5807f24460ad435b8214856b0ad410ad2250d5a085215ac2b5225a01fc911846524221aa465d446587ee0ad6896807f24461784903804706b22254448888f11da259c41f961d2cb6485c90894d5079a146421f901f2442116c9b6852921e5085689691ab00fe488c10a920706b2224445986b10d8a3e94b1196a12422014430c8075114e0a1415a84870d5e489400e846500424c62362d12d235601fc9118215240e0d64447883f0bc20ff404c9211003a596c35b92248d63085490386b11f4a09148fc912d00fe488c1ac888f107e0ff4add92108d6344b410a920706b2225442b8082842b32ec896807f2446588c1fb921080ff44b4358901f007e01fc44a821480ff46ac358901f080e3e9408088570942016403f46b18d62101c7d246b185be0fec9088059225a09dc91285e72c2d1ab607c801c8d53178449a453f8bc214fc6fb467b8bc2586233bc5e50cf519260a5801c897314a405c44a187f648421ffc0990039033605092d910be259c82c80cd06aa38621f6c2af26fe05fa17fc45b08110b163c8949681ab03543bf415582aa007406a83831356227cad896d882ab055464c85f90e4e19da0aac38302aa0a0a151c45f14d105a63f08d9508f905561c187df0356034406b81930806297a046c16901860a8c1c18169011205a40d595d9034e1f1c2bb857f01a2035c05e85f10706064c31b89970c92080413d807b09421734331841302aa0c94133974919560fb416282ff01190fb632483ed0de20ffc27d44a1870605a431b85f103261c4c2dc42a3adfe08061518383009d05a61c1816901ae064c06885d7080e3c320fac7f3040105a61c181690bde0a0a0dac01d050505a61c18283094205a428e84010706152402781b51dda0b820dac099097105a664c801d0706064c64c868513e610042a48825094207d43bc882503261f3c3dc8169036a07542e8436f809e0dba34fc7c70f761c6c2e8864a8d37064c4fb89868d0f1f1c3dd86731a0d1a0e027827e8cef035c1ec44a18706064c413868913d61f749f19775080e059420386430706064c4f586310c761a0c34d85cd104e19dc18a84a108251a0e1c181930f1e16e2250d67b152505463a784a102a119de0ea807b017a26ca0e5d7d30396435c21c90d28cdf20d4a0c4665a1121d8cae240e388f2038a330d69d25ba27ca32dc40d10ca2434a2242f585ea087caa0464d881a5112319c7411cb1189e00e86d28c4b1b7408f89ae814f1a44053461792f2237c43589132b92042a309c613103e5632309cc7b103231f22e9c65104c10186020806129a5172e6498aa085830b0497645ab85565ccc0dd45a79e3e19346e140638c0e018a1f8c7f51571088e1f88b9d18fe31ac249822287e30fc42ae854518e2124c63c43f197322e8c249840e814b11e405285ab168902961f884790b962cec2d38b3d029e5694aab8b3f275211fca7e847516824ffc59a83fd1e1a2c7c2a280a51af22d1c1a785ae87e3569423c85a7167a053c3a8847516820c2c7d08d0f2916031c161941907e22ccc990882704aa2c7ca208b468b9711e423a96328b830dfc2d745ab88f2169c59e8001105a172c369869b01ca374a2d3c5a708f220b4369800108ea2d0438685031675169e23c84e908ea1cea267c4cf087e39ca2cdc12d117516662b68493142e169c3fd96648afb4f1c09481628abf11e400e45498d120082032c06501ed14de5d48b2505522ef228bcd9f04290fce1f984fe833f079c062819e89fb2e446538c3e89e7309c62b8c092cf231ca25cc1f5255606d2254d015088647421ddc64f0775126626a83d8892f004488b44878d6e0ad2238c6b71fa1055e273896f02ae2c22114cce10171018e143806304511196236968885470354151445f8fea1ff43ec44558292058a229c301192a522a228c0b904f511263ca88290fb110c63568ba088535e7409843ed8cde094a1eaca7526ed0eee2f1867f263a4c4a1d4c2390b710e16380897c86c72a5c819434b869640fc82d843f20ad0d2e1a5928f08824aca1a5c44508864a220a5c09902ca0264565814a867f17744314339866245a42f1916a866317842ee85db22d907ee545911d0bb6446a0a5c09903f605840a483310326052c39c957886630dfc1908325069e07ec04c81610296052423c82a30e72025c610873513c228842e0869328a90a8e04c96ba84f30864ba58cfa84d71ac4b124269a39e322c88e423d98f6312433a8c7e845b2cdc5a18675168d088e2a8855d18e508165598b82839f09ac13d41a993d65e520c3c15d02b6012444040e389c6007400081a9062a038c0f9837d2dee034416f80d714be022c60b40e3862a0c8419283290352007411e847509ce14f42718187069e0dfc1b2827101c6161c89487090926073c20386c90da22a4cafe8412839f095400e80011362073c0458205012600c20e7c01d061651bc4e992fb140635e413c848e830f0c541908325065206a4235847509c6139c35784ab003a)))) (q (q (ReplayFast.packedGroup 6 0x259c42b888d11e204d40c4835b065e002c30a435ba1b2086444a8877035a59542d28a8285e30034b17406f84861efc21a802302760124037889510ae03e40418fc4835b12acaeb41599c224a0a09dc7bf086a008c12181ad252210440ac85e705e20d6c86c866d0bce0bc4089827b0fa659d40218219112a21dc16a9203023e0d7400385b5027612ac6e8965525050d762d293270b150d6e336962685e3044c0008007015a37bc0c481a70356436403380430062086408c930482b31efc21a824321b20bc401185e70f7e10d41218fc5007208644488967112a215c44681ad252210441ae85e71f8a00e410c889112ce225443b888d11e220f445195d702424a0c26b835b02b10d76478883d11461efc21a82431f8a06b494884110046179c25584b32506056407c808282b31f14003864f01b259d404f80ab015a595491d832f233a13a429585a504be2204142815909ee294c938933d23050bc601185e70f7e10d41218fc50072086486c8fc5007222540c4885705e25e7a1adc0f90f8106b63df8435048643640118411035a132c86c8cb7112a21dc2f38a2d1f8a58bc86c432f8c9e162c2c187a30a2a19e421186af0ef106b686c84cb022643641ad86db0dba4a0c90181ad1bde58f48ce809f196e223444988a3118e174c19795d305c60c54918875f061d06b609781130002001c0d381ab035a019c9f2803086b7010c1ad81ad2636492a1adc0431bde46741fc95b7134e0a142fe91cd16ba460c48a875f2461090e20895d90046179c12184031fb20fdcb0c929c8487100c12180230bce10443df864f07ee0d6c65b889112ce0d7433c814b07490d7665b88951252132c2f387a30f5a12647e68fbb06ba13540d6858b0b3e144a1aec7ad1f761e943d484cb196e225443b8f75111a22dc021875f0ea61bec1ae89a68933132c23dccb7081b225443b8a2d2c2d0d767e48d991b2e0d7430186070fde231470743a58046090c2658cb7112a21dc449895910ae19b433a8703074a1d7c0268a2d0272062406c8f9d0c2a0d767d182d11f5d0d6e4cd802284870fdc12184031edd090e01185e70822437c02687bf00b20d6c12184ab09aa1034877435b8072179c3278027213e4dc410c97df112622440c481ad11a2259c86697d90f5a0abc1ae424388224c4401185e72bb2090c0c481ad219a4e243d6889312b2234434a835b21de0cbc9e392d5159d090e20892c10b764c4401185e721be0134aec87bf0c9e11ec27492d500b200e410c97df111a027c00f80ad114620f4846825f267a0a14121908288f7016401185e70f7e4f1c8778be3081b1b6c275840d111a4e1a208c7bf087210d494484031fa21efc21c84352512008c2f383f72c324a62011c7bf0872008c8b1440d907a245c1f0840d0911008e3df84350046453a1d7c57f0aee32aa106c1212bf23b12011c02308063df2011c7bf20e6008c1fb9154810b0214b3a4023887a3fecaec849922d601e42df85d90f92457c26a820d0dba008c895420d80f245ac26581650616016401b864f0772143c3ac80232256083408f9379269621c443b883d111620ec4c086070c06104438383e10f4a11ea011c165009a04bc2528cab075e008c0a580ad2cf60362287c4cb0e0a129427489230a1d1c16265912b0e0a047cafc47c9a2d6132c3e44499887a3fec02683d909320fdc255915f22aa1f26090803709d62d7c09d469589625d5a2dac14f0d2a16d23e2c5a30f8e162a3dfc7bf24f6439c12d91588f8328b49b847bfa2b21efc2018fca8f7f179c1fb961925291ee644a80431bd11ebe2f2961c8b970524a6343f38e920fca095c3c50b9502d609580b48c5309042e3820f0b7618a411d44dd83e2052c26e460f8326183a302c1931abd16d60a585b4846f56a43024211842208da3d0c4c90bca5d6cb25479f88ee00723cec7190fad1e663af87b48f1707fcb53445781c205bc206819f10f6243449684570fd2262a353c6410d4d1dce9d695e30cd51ab683b877321f61ab486e8e270a325cdc6458feb086a12ac87989bf21d61dfe71585290b9a02cc2538f1d02591de6227847c8ee71ab486e90770bda007407c8099204a3dc2356c4010d5a100c7b84737996a257cbf946ada14643e435690fb0d6e0fdc87086a920ed1ab635683f721c2588c83b46cf88b658ea038c65d0a524c04ab98027094e1cdc2df87c90d9e5742036c21f1ae239dc036807112dd1da6b2d91328eaf1eac572474798de119a352c43f1ab50b1635282c48e8b2d246478b608e77157c36947398c4e5ed215dc78b0576549a346c4790d1908ce1198db08e2b04e4a0695ae8a8f052c00085468e1b0ca40b1470b8992130484e470983e6052c00089b32aea182c9d245f783e6052c00081b3036e4e940558175009217da0b1c165029607cc0b180010126175c37ec37d27c91bce779848e8ddb07cc19481630dc307cc0a5800106d6559c9f280d70bad1b2e2e7911086770cec63f854d18910cee2a0833a8d8f21143a346c5aa0e267a358c9df14d11866b5b9772894351f465f44879b9613e2232c00d2f3d0ad626987f680a303e439c805126e108562628199027101fe8d582b5244a01fc91186b7042a45f4300912d0bce582c89682b500de48920eec5e703ba0d6215ac21522fa119415a828704ea464215ac21522fa0ad48968487240e) (ReplayFast.packedGroup 6 0xfec1fe8008891b052c2464323864636e2010c02105051b6696084088d8b5adc60246b386fe5a341a38369155d11c67e984711f1d1a7e392871313a91a5681e809a86b7204cac542ab855605649b4835a8d0f2e5c6308c3306e6319a13cc94d04f116d612788d904a5001e00385b48cfb001c4834679800e1dfa1aec00706b9055e00381568cef001c47f4673800e2c5a038c00700e1035600380d48c8b001c343463d800e1a7a243c007090d166e003859a8c6b001c4b74627800e1dd2280c0070a01185e0038cec8c23001c54d4127800e049a2a1c0070a85183e00389bc8c0f001c3784603800e27722ecc00712d117460038a4a8b4f001c4b14597800e1bda2c1c0070c2115ae003872e8a6f001c3394531800e466a295c0070ba104b6003812c80cf001c0334413800e104a0f1c00703c51496aab84932ed9143e4ce8c40894309cc8de91b5221e133c8e04499800e1e9c137441183da0abc34880e10c2e05fa1ecd55d26a22ffa1cece7d18290dae35085970c7618c44dd860e830f001c0c3431d802e0c72172c36b0399026e04d832505c90e560f381e902962d621c9c71307231c942dc438f800e07cc457431d804e0c72172cc9f0137026c0a5920b2c290afe131827a8137026c23a82bf0d420b943f98c49071e141c622839129f90e3e18a838f02c90e461fe88a701a50e3e15f86a12ab2024c04d8bc90fe6009c181409b88f2007404d43738aba0dca04dc2bf0d421b4c2038165000e0afc35086d30c6218ec04d838f0ce616e41338cd8871f0afc35086d308d6100423c847505ca090c624850918850d1635080d285cb3134172864306890b96626814b05ca0afc41686a10c4d032e41380ca868b31340a582e59cd6585215fd20b057e052c3a242dd90661e2a15fc2b3057b191cb4142b39b1e2eb209ac135213d0a360a58001161d04d609a86ac850f131c26486ac84e70a34866828704e50a3632490cf051a0acc7b49067050e430c1fb86a921890ace143840321850a3635b9092850f419c0038649219e5cdc2788c8b0a3210fc21a90c909563f8c865877f218d09ce20090c2849b1e1c40b824d06162b82126cccd131e08964648ac905b9085615792ec83bb41d483086b720e5076e2a782b2839b098c1a281d30d8900ce0199168836b001c026888083233e74b1e8282831f179c2f091f283170ab406f818e822f1a84ab040b188ee11d4bda40079ae2087c08b8007013a093a003c1170296001c40587f9072a0e3c39c40078c6a3a540588eb305ae3a5c0588eb3000e38cc6f586351d2a0b4c7498043022e3abc4a6889510ee178408f979f042a062c75495d91b65045e00381db039a10140b040b19c6637ac2f584cb196e1ee475395d51d26047cadf407b829606d2003c07b000e01040588d71022e064474a8e33129a223c41f8e3a8323077423c80212f6e06420eec0b10c3a202c3fc97b70322189c0104191822e001c57a8dac822f5edc08b8099072a0e440ea9611000e00742d3801d016218741ca880b0ff20e3c3698744822f02c430e8d71043e0e541c781170322093cbda41d58296007413e41918162187440587f90e7502c6bdb824d016206d20c5c18b1bd502c6112819104e60e541c7807b017a0934058855f0e8902c603d80bd049a0e541c78745072a01ec05e824d071e595c3578395072201ec05e827d2c22093400080070082075431e864506fe02c414384ab03ba0d046f342879ce6392472f41dd916a0f640ee8e0b09a63c92058c07b000e0e541c78a610a6e02c41ac85ed1ce622442558967005e576c14383d90ac64c8c78a428786b219f41ec427380f602f4126801d000e0e441ca8b530b4d0646112819100f6001c05e8af50d9a09ca0c8cdeb000e38cc0c88e7284e7001c22084371d523a8c3ea8836849b026408b42259ae2001c7578e5b06b2225443b888d116e386c03d8041017a0df41bf82251e92134cb008dcd04e63a3c1438a2d0fc908966b88eaf1cb6358410f8393071e1be416a82d71d820934763811f05ca0af411282bf171a304c60e828d0dbe065c1ce96a287f3194433b43d99e9e580471043a58f761f1c2b5435d8ba21df21adc82115790cbe02b86150eb6257c3ff42f1814a2d0a144c45b26b5090e071847c82af06ac05785291c561dfc05985cd02ad06661218199032e40c2121ccc124cd09060f488bc835b05d42988f3d2471064626480068317065474b41598d260a5a09fc5c72d1a090209ac13f026a425209fc5f90d5a1d6c83083f70806425cb048f62826b0f1437c9759027d04762468525077903f603783f708063f248aa85e72a1e4762037c06f1ff5025604a84d507b2005c00c8ce480471efc21a843d006640fc011806f8bce100c1fb8f5f2c32411a019c13b0066008c3df84350486436403792910092047492585e7043222444b3864f2fb21eb44498959112a21dc26581391eea062c99f870303221b6436b87591f8a3bbc77585e7239a1acc3e080fd27f1047609d80330046179c3df84350486436410c889510ee01bc94880491f8a3bbc7758439069e09c48e6919d07f20a24265934b02723dd408e87c103ce1282037c7bf086a008c2f38243027600cc86c80491f8a0864178889510ee05643df843500461044121813b00920064019806f21b23f142f38219112a21dc17881ad1122)) (q (ReplayFast.packedGroup 6 0x35941588dbe80e701cc0898401083a100c1fb980f304a1d6c2658ddf2c12381a20ec0730802044c20183f7083a3664bfc8d84883b0ac47858e45083a6044af842b18b26163c2c6841a851310fc04d421d912e0d64730407380e638fc08980731c06132c2c9858f196e2254494850c82e300ec0228d6880e7044c10e86490e0a366c0398435013635da039c1130bd2131c37d821d0e0a36140b885950b1e362422d828926da171467080730562348a382c4c70b26163c9a394b48df716542c9858f0a1a2484493883d11d61bea10ec113098e101c1fe8c8b1c8a5fe472e417182e208746dd46078cbe23f44c9421d82e236a40b880470c92375408986071aca0874a5a460782e2044c02384c70c0e101c6e747038b1e1c0c39d421d91de225c10e470388d2342236fcd0d0926344a2d8c4851a1114462ca858f019e124c69144858b22164c2c78d110926345212bc43d08863b6a051c0a30b2a164421d89370dbd05c6324817104ae3bd402087391e1e192408984c70e0a4c347a288e5080e20f43a242578c92044c1fb840108063c3c7a28d9b0eb658247304171822616542c9858f0b620fdc200840302e2095c288875b0a162484492883d11e224e47348985090a1dd2288c5950b263c2c6cc805907c223ec47b88f5112e24ec48089850e5e1216222980484af16542c9825711ee12143818f0a890b164c2c7875b1cd2142cbfd8f0284af164c2c78843124e600c285875b1e5505c625881711e063634795875b2c1239420b8c595098612140b88257130a240449244858b2a36146cc8d931cd2025447a84851b11095e26185e30b2a164c2c7817104ae1bfc28841718b2a164c397888d107a05c43baceff012a3c1a397c72f30263cda397c0951e3657c472545b18226178c2ca85930eea101c1fd85b11b023b5402c83e111f6225c01a82191c7d16c63ba83fb0226178c2c8858f00821cbc221821b11aa23ac49d85b11dfe131c39d980508d23c1c2948d148b63010410d88e912ce239441e81130bc62354221872f0eea101c2ca859307c20f7c20d800b0b623624030931f265e131c0c487a31b261cec234920c8eeb044c2f185950b22164c2c787751dde010439787390886086c46a8f0b11ca23a478d883d12ce0f7c2d8932f1e6e607c294873b08d234523bac1130eea010438247758226164c2c787751b020ff476a8e690eb623dc49385108eeb044cc0485930b1e2254494875b0a16132c701475987ee0fec77747539c96395c04a8e508e8b106c6cd473b8b2a16442c98d011a06124c67f47398e5e044c2f488d5008219242ca859107f61d14986873b11d63d1478d893b0886601422d87391e6d1d1626381128e77044c02086068e7314a4681472f82260104a1986491e5e086c472883d0e1a3c0c1fd87051e551c36734841b0e0f3cac2038d8c8e0b131c303470387c201646cc46fb92fe0f82303c5930b1e181a36fc5910b1e10ecbf546cf8bd24c349ed88e70b6625722f9c5f32add1a469968e688c0f221c98644b7afd2048425b411382263d4430383ff1b39181e3038f271cca044c7a886911e221b3c1fb8ddb1df65cdc64584f1088212ac79980711e7d1a463488f4b0dbe3992348ce65080e10041fd8d9d1df63c442f696188c0f39943818efb0bda1a447a5840707f636743038f108d231a446ed81131ea21bec6ce83fd04ea3c447488e6925d6601a37dce650e0a1bec74847058d22376c08982751ea11c0e3488ddb1cca044c7a8840304ea10046ce8e911e961bee01c894d262a601a348ce650d223bec20183f7080236747888f4b0dbf581473446918bda2352089c1131cc9086e2f2889a8227044c6ed821b0a323bea089c1131d69106e2ca859302e1044e10d8efb08362234478865f1e4e044c2f386071e22116c04d936d087e3cfc29486908cbf10d4bfb441b822600e4ba5421b822600e42f3821b08023d2c2ca883d17660fdc78841139b3a044c6ed841b1df6110c32f441b8226376c2028f4b07ee3c440abcf39111a20f473441138226100c77d41138092044c00083c508363c9c0a9865f087e3cfc0ab86918d5a3ccc1ac84bd111a245cbf4465f81363ad220dc5950b22193c21a841b11e223948804607808e16542c980590432345c1f0457b8d6e24fa1f6c46d00390cd62de85cd0cbe181c02d408f86fa023a09ec015003e04f2179cfd522ce19ec94d410783e6052c00093e514bd023e0f981af0dfa4e642fb983b01261c24146830b0dbe07cc37e81af0126052c00085d70c6a036c05e857b0a7a027403c84750e1a513400e808f07da07b4083886712da0bcc24697ad077a5ed4b92833518510bce17987771ab1023e23a944d013a02f42bd8079187611d40a58691013604741de97b501ea30dc0478c308d230424432886b121a25dc2348c310d2230bc326867519e51a4634897c9169a5e9a36fc1af012607cc37e8709029600042eb85f70c6a0274c1d939908ea1c3437d857b289a007404d811d077a5ed436f82992a822d0c59f808f16711bee0f986fd035e024c0a58001011600c408c809d08ea513400e8189080e052c116911d2142063cbcf46f7886a263484746f183da5e820f1c14b0002212c13281e282ef26cc0bb87088dbf589c13e46d390661b4a0f1c5d703c506be9d281f306fa151c0d746dd829e57849b0400988d2) (q (ReplayFast.packedGroup 6 0x4c22180a300c20f1403985930b1e052c000813316f600741f481571c463c3c2948425305a131c5bb8f450be217ca060c0610b2a163c5ec80c108da2ca2060c1130026163c0308bcd088616545ec8a010b262fac0518041078a0ed407c80c102ae00741f485291c463cbc787982d096e131c02c8f45080e366a099c5950b1e2f6468280c516e1028e0a5813300c2163c00e810101462f32099c0610226004c2c7844301362f3409981971d5504ce04d8dec8147044c71181971e750186bd1813307da004c08985910b1e018468a84431c46028c2bf84c91a71028ebe1858f0b22164c6a480730b02135c74d4061826611ac236853d0312004c08980730df21fb43f585930b1e15dc0d281571a22026c68d8d1f07d2018479086bb0bbe2352030c113002601042ca85930bca086c46a88e500c2028c77f41a58aee15d4099846b0a7a06240898013008216542c9845b0a5206942f284430436239441e806100160f8470397ed1e05069600983c500e61be43f687eb0fce163c7118f0f305a131c69f8d410d724e4c3d8413380260f1408985950b22163c69681a51a0a110c0d685290aea15dc6918133305a388a099c13300e506b62ca858f1a0a1644696817b020229942af847c834b16442c785951a5a004c0898d05086e065470685750992348a0cac013022610dc2208f1682af004c08984370886007479040178b2a16440ab845b1a0616643f9801682af13e424d84fa826719742af96fa8203004c089844308823cea051c00b2ffd006e0628b7e802f1fc4292401380260654236801d1dea044c0098e03003604040ab819508d6028c09985910b1e005c2ba857f1aa619d46a840178226004c701801b0202055c0ca846b014604cc12b85910b1e005c69c8d3f0aee33c200bc1130026380c00d810102ae065423680a3026600041f48073002e12cc2c08ee10fa606b44d94133831200f42c8858f1a2a15d468484b31dc204cc2948eda8147004c00d819507d211b400081570226040470180730b1e3b9c77293cb07e613ec26286e501463b6cc068ef5088a16c20cac1570226004c00d81011c0616542c7814b1a0a163c2ca85911a5a11f42af8ef5088a095c77385290aea3b842598d2282af044c009801b020216542c8846908ea51343cf8ef502ae34bc68186751a65040670180730b2a0694234847708ea06c45e3819502023b2a0d8c5950b2206c45eb8bdb003a3bd422286751dce15bc5ee41b180e616540cb8195018a3b9c7658b730fa60074c0b8b74834b01cc2ca85910b1e06946968bd9032e06547738ecb0fa6162c24997fd1dc1069603986f90fd606f40e187e70b1e11b41f48ed5034a2da404d8bcd032e06547738ecb0fa6162c68f84ab0f6a0ac498441a588da000423580730b22163c0d28bef17e60fb477a844504ae19d4773845d084a14bc5fb87c70fa6104c4228602834b11ac23680730b1e065c0ca80c51dce3b2c5c087d307da605c5c2401b8226164c2c7801b034a2fac067846d1a2203145bd41a58b2a164c23b846917aa34040628b6e8037004c2ca85910b26006c0d284690ae2349a0d2c5910b26163c6a480cf0aee11b42358d111a9e0074c0b8d4c8037004c773801b036e16542c9847708d207e400e8d01034a06c20abc57102f607e40d8410185ae202200bc07309663b84374852904ae3bd42fa96390d46082424f40138026005c29e810100263b942ca85910b2607e40d8817b07ee11a4a1e89471a4d04061fb853d1dca06dc03985f9003613ec24f84d90702576a00dc53d036e0d3c08987ed0b22164c2c78d491a22033c0bd844508d611b40d88d4d16f607dc58a8cee802f004c03985f90202136c2008edf07ee005400b801b02ae081c20581550476088423485710855088603986f90fd61f9c2c9858f0e12353c1a787b50fb6088211dc4870e3a2472110c5930b1e3444067844708d619d46a6420780e616442c9858f040e1f4cb39944d133213ec6a4420780e616542c88593040e1cac48e86e7090e32246438690840f16542c885930e3a081c3488580840f1c742b8817b190e371406787fb0ffa4eb430d87e1064e0c5c11d415780e63b7c00d801907ee136c2fc923b0c5a025429685770682127c1be89988203044c72b85930806364c755810104420fdc7834133afde4bfcaf240bfaffa3c0a03ec2d31bf5004e009840107ee100c7a986e308020fdc089807d017e04cc78585e108ca585a099c41b11f6216402c8614817f0fdc20e8e4480fb10041fb84031b3235bc0ab8d848027044c20083f700e6100c38284db1ea61b8c0ca80131b3235bc6c28d7d1cd21f4c47d858b112e1e7ca118d9a802706540398edf0036006426d853d0bf25ff40098f031d9a025491d862d0a5a1f4c1a0858b0e820b5cb4e4013affa0edc158841b00b204cc47d88f510b2240403e80c5017e5fbc00982070ea51c1620083f70806044c37181971cae364c783867b1e6d1b8e6b48e071c3a19ec6ef469188d2349a2f4c3f71c0d1246734841b1b31044e0898da2883b107420d41238dc6048c2484485890a11a439d458d8bbe0f3a089c1131b76100c20083f71aca4af46e78dbf1cd2107668e9630822713240898dbb083a35941fe8dbf080e373c263c691293110760898dbb0b26163c1588dbf0a1a249c47589a307f6373a089c40307ee) (ReplayFast.packedGroup 6 0x5ed2018cac10721006e01781550a920e0c14181ab01ae09ec7ce801302960e94036803105321a7c00d4031ad6e08fa017c1550a9202341c183f114d200ac009814b06f65134389871b0e4a1c9c4ba802f0ed62d3a017c1550a920e0c14180d700264f544ba827b0e4a1c4c04683f114d200ac0a5800106f602241c797b504ce0ea2015c20107060a0c100838304f6052c000838303e64f9406b85d7040201840468013289a00ac2e285bd0b9a199c331866914d259cc017853d0afe1f1c0d38635082601cc01881510e9a04640468155033a08041c1837b289a062403e8b0d05b20c2c19296f101465e7c04886ca8147425484c843521410246264979f222101f61c181f327ca004c0a580010b960b4c455407381e611f2017d673070608040468155033a07cc0098189036605d4039923b011200bc25a813910ea224c6218df7229501ce1c1820104fd00ae0a58001070607cc9f280d70bae080400987130e4a16e403983f112ea06cca23802b071e2b6411c8a0480e7052c00080130e261c942dc8201148602e4046838303e64f9406b85d7289a1f1c3dd858300e60b4cb4c8169093101ce0a58001070607cc31040618e36004e061801280370a642cb40138702004c27a8381003601844d682a280c31a2400dc14b06f60f8c1c082830027035c0a58013003a0e0404682a280270e0416f80610356069c00d801302960deca2683e301a209ec039807d12fa1e5433994cf0542286a03ec37b0702006c16f806102960f8ca26857f03ea0ebc6a540738b9a372416681e32c51018600d814b06f64d3434483e280370e04146401387020c5417040098eb61b3a002c5f10a6e16e2001c009000a004c00184c900c100260098003099201142c9858f268e1632001c01300060024039801b1daa013476c84d9017d006e1fb801307fa3604bfe8ee10eb200242c9858f0122006c76d845b26da14a477384c50a1a01f44954091920a01f644b980880370024c038e85003609d477a401b802616542c8864f0846002c30a8853111e6022009c003002617a470140138026000c00480731c0e006c08a8111025a11dc03e84ab0146595491d852d09ee174203ec46d0a225f0a00dc01300e601f46b4801d1c4602cc29e84d70122006a059c0b3003a388c23480130146385c21f873a816702cc00e8e228167000c70397c3002616542c780b3019e144424984c1003610d468240b38006381c2c9858f08b60fa470684351a21024631188fd0cbd004e0018e0707fa004a03ec00307fa381a009c1710026384a030c5930b1e4d1c04340138b26163c25780130a1900160028e5c802716442c98921124e245c47588bf0911001600183fb1c89000e001800500263872002c0131bbe001473488fb112e177c15c4013800a000c26484c71cba001426485ed0df500160018013000a00240398ee11dde39a447d88f5112e240403084d70cf2380c76d98071d0a09d471f8fcf1bed01860098ee70026000c7778e6911ee249c2c9858f1c06131428640038006004c20386491b363bd420d821d11f5000e20380028037002470686791c2d000e00980030956006c1588d80803712ac00285e5003610fc1e488e5107a1214386401b895600140398171079e239441e841b1b1a135c6c940038026000c6c08059083623ec42c86151c05000e002800300c2363400d84c1087e1c0a030c0030bca001420d883d11ca264421f80612cc6384a030c41b107a239402c80092cc6385c33c8a1d1c95006e0048d8d1b2619e46c440178866026a001c5950b26179421a865f000623c41f088e52bfd004e20180730bf2001400492c1095613641588d8c800b001400b84ab0966004a00bc005002e2464479801b0562360473484071ddd006e00b891911e610042018490802f00142ca85910b265fa4091848b091200342d983e711ee249c03985930b1e142c7018df5080238743b1807c802700240398dab1c0500162ca85910b2612bc009848b0912001403040138b2a164c48c884311e623ac1ef83e10b5225fa004c017001202440898013008216542c88593095e006c245848900c300342d683a107c1006e00980090122005c2578113008216542c98919108623cc475930707bd005e004809100e6018400b801b0b4a02cc0098e1309920ac426387068013018400b801b0b4a168c00983c508b605142c18008816714a4059859a8123004c70384c90036044c2348477003a3c3cbfe84430e763c0a00bc09100c2006c2ca859308d211dc00e810119fe1cec00b8d008123028c00940618026018404880a38992130470b4091822601840ca80912fde23c447283cb0025024603081950026044c2c8858f1e2e383404881970ad224ec4714061803601842b7856d0a7a004c08980a3086e5fbc04d88f111ca032406084c91bd903060898013086e026c00d804100e61be43f687eb0b2a181c67f8d0d0d7611bc68540a3803601842b680130226165404880a31e42110c2348cfe80c3044c0098061086e110c79080a38f3e006a030c01b0b2a1644030409180261324706406188d2340a00dc5910b1e01840488bef0b2a34b4089846d00363452048c0a30b26163c0608d11026614a424e858f0b2634442ca8d0507d22b14a7e880308ce291ca378091189104ce2c9858f1a22165468283e91d35030608980c1018a))))) (q (q (q (ReplayFast.packedGroup 6 0x97c314828505c605342299469061e0b5436a40cf8132061c0d684070276055c12b85e7013258f400e80ad030e054c0008079017a5cdc48d80cf008608646ba889112ce19fc3d186af166e0424968894911ba554c10a823d076230ba067d73721b21d8c62695ef0ef617f4067413b8132054c73b96750092101c09d81c506b2223c41f8c8b086a179c255825b09e20a1c65a907f21c60ff46a3965484af02640a98256838b0ff4024809902a604ec12b801b038a4712135c099003a064212bc5e70092026c10b888f107e2584203813a835b02640a98049002e010c0d6809b07fa101c09d894d0d6e224429f8967246e1ebc91441ad99c606b2124c143284d042e34980df09da042c435897703761b0440c8cfc846708cc13e42399666307c1578c2884674bd434a405f8e2e017a113c631157d08865b590db09964a4a0b8c171044e3dec01a8ff2843b324c7f9803d20d1086e04d8f82841712ac76c85c88413252cac842078fea5c1a100c44502ad07e604d91be83ef03fc14141e382ca064c27a8049115507163b195768267132c09941818116024c0c041c389ba148c5e041bd979e138a0d9c1d310962b04b8541b180b610220d6cc8b23590656afb8c63032a529c69f4195abee350c674814d18c60c2c5bc81ed103a06b469a966d0e9a194c1838cd10d8a329410f824901be33ac5f2835102da065414888d70fd201ca0d6c5071a85069e0238462834b011402195b2833b46e48da84352381065615497a482f7207440b8d58824f00044e38c871ced044e19d8c47022631e208ac023256504466428c7d187a040c62640ff809a036400e8f9a80e3157ca0c405186ae24c2025c5872f2a14e200bc04b217e41942f380172166100c0ce404ba0ca0ffc7b3817b002f419407f90bd2122044402590bf00a23f8400b809b086e42dc32e8eed00e253548324071802e012c85f83c5095601c424a41118096157c85f4051a0ca012c85f83ff1ece065485e85ed04ee064c84882530a3e41ec13a801d01f2045408880512dba049c7b290b4832b419407fc04b217e1b3400b8c8b0956332cb7e87cf0eda1d9c313404b8bca03fc66a804b11de225c10c906481ff03fc20390bc81ff19b430e81a6802f03fc7b39065002e3f8485d9091013611040bdd0b3080206542f090bc81ff41941ff840307fa101c85f90b3216a069485e4017a17605ec85980ff02f642cc85d83ed2c76424400b90b681ff42fc21f80fe82f7100485e817b0d5a1d6c1fb90b508063d9c20081b3217905ee85d817b216e06c402685f91db213642998db71b6a14d43cd81c703a206b40da868d217d06c62018f670772100485e81ad217e547c13a908b0416195c0d888fb112e57c483241b187ee42d42ff84031ece612cae190b909d21364a5086ad214a17743ad9528835b10e407f417b880242f41fb80af216a05ec6f1842b217e113c2018f67035a2eca0bdc3f7216a100485e84031ece01640d8801d217e05ec2278983035b20f40d6417b815e06c4c0a817b08063d9c1fb90b5080242f49ad842d0b7a4b0426c86ad0eb606ceb0490648363100c7b383f7216a100485e80f92c4641920d6c95b29a242420d5c31d2a2906a60a580010b76171411941a787fa42d420190b3217e42f483281a58af64242025c5e5079a012c1e740ff81364242025c0ff0956012c8598443086a10fc7f090b7217619e43c6404b8d5a3b64832804b0bce06767b3819587ee586485a40ff8df20654832840108060fdc85e8f6701fe42d20cac4ab216612542668443086a3f8433c90b682eb0d4c0814171808200ec0238f5482d31eec3e3841280db54640364157ad6e2e4a0aac0c50de105468e78e3d238d05160e384ee82735ddc5a041338bba11ea096c75b008632dca6b88930b66256471a41238c222df2089c55918e504069b5842c81e7190c068c55f1415033e194877301c9030e393824280b7016c1b883fb08f2007400086b10185032638584c52129030e23c80c300b6030423a846b07ee0fec1fe80c90b160b5c12140c984e203242da830b05ae038c4df868681931a84a3788a080b70fec1fe96d307fa4e9423c80c307ee007413d8e6f04aa3e741fd97951cee11d4235805b0b8e0fd4064866f1b2a098c34b85871386280a064c5cd1b9209ba02dc47901860fdc060801d04f63e7406c83fb08ea032402d866f307a0b4c441405b87f60fdc23a80c1018611e400e8f9d01b2032413d8e6f04aa5e54ad296751cee11ac02d85bb07ea48ac9d484a72c421a5a02dd79508f2000498b805b14d260cc169834914062ba492083aa819311e400e830b01c617ec151858b262e26fcc1e868681870ff42a340c187fa059205fc56b05bd02e623c80011392107a059c0392e99028e15f97b4812f0a1404b89cc812306a45614003800609aa044c0031b4101f600194f880e7000ca96406d80062212030c003038900c60018848805f000c437402b8006254200dc01b151e444200dc04700864252009c14b003a0e0c14180d7051a004c01787bb0f8e15fc2bb81550a9200ac0468383029600041bd82831f3a035c0d3801b2d6e00c42dd85c700b65ed438f82eb0bae0b4c3a48428806300bc0aa854907060a0c0d380d704f63e74009814b0002175c31a806104ce00c4425406182aa15241c1837b2d6e052c015808d0b5e) (ReplayFast.packedGroup 6 0x30e0f380c50215001618a8401080e11ac23a86c90abe191c23c93ff035e067400282d706fe090c2c5811d046609c409240058abe067404d8407274a06bc18a846b08ea1b2436886430c7618c418584790002191c30e82831f3a09ec00280c30c0a59d497a94cf2c5232a4209833505be1cb434b86f901d6073a0cec407035e4ffc200846b08ea1b24368863b0c62157c23c8647274a079413d80050c0a4bd40d98ae90339079616b837f05a2090cbac8ae70b16472c8d3909d216247c20d9c09b0c322f12061c6d10d9a1a8423c800104f6099c2ec82268123035c0d98634800b11e40008689104e18c44d6827b01221a8413380048123004c344828308f226b407f80910c72191c23580c302124ffc09c8509160d073e08484f310361d944c4894b0b420794a6d84dc812311e4000864901221dc441387bb0a5614f415c80bd08f20004323864907261c9c2358475039e09ec12a8267057e314436242bf8026042428493ff15550ae63248b66856345b420382b108064a4a158d2b916d65352150c5e7261501be037905a82a7155457e8152837305b403640cf83ce03140674193832606e2074c0a70a7a09d2053c14b05720a84074853d05622e8c2a680a717350ac615c82a10aca153c1588c7885730a842a58b970aca319a158c2a101d214f41588ba3014f39e458f8b9103da5f6c0ff82dd173e0abca5e8a9d014e11a45ca42b1854203a4b5a82a10aca2d1c074853d187e5f6c0ff82dd297a320c54a841108d23172151c01d28fd0a861bf82a305420ac429e856118c2052c34142b185422e74151c53d27b90a8629e8ab70ab6154c2cf82a10c921c9c9f594a505f90a863c986490f39047618a83250542047416f814b000200741ea827b0caa1bd425295d3029e46240e780a3161a089c2fd411d85420c94194814b05a20d941be837f003a0f54084814b137e51bc29e82a32f6a047411c83bd053e1ab403f8255023e0a1c589979f22a50a8e6ec89be85430c940a58b07068a1232032c14b0002175c0458065071d0a5620381ae851f0df40bb428d8aca583c1ab951084ff1d8c084427586fa17da135c093035d04f60a58001027908d60f98161020e035c4cc421d85e64ad202fc82500bd061e1358aae802b005411a40998132061a0bdc73f06b904ae095821c816720840bd4047808e02ca12cc685058906a618d81a884af026c14a42238446170a001c6b5000508262a7845683e3064c36341eb8be219120e9c37f06dd07460a6845282bf0b0c1804111a0b601bc1a54109822231f4b5a815f04ea31340af8109022231f404782568213044463e8477022231f4a268ba103a20d3c61e801d051e31dc1a88c2b10da2d143ca815f190211a4084865b18b5074661e811118fa51340af8c8103a22d144368ead08d2316a0e8c11108ee31f2084d3590212303403c93a52ebd057e088847518f904460888ba102be32140e88c2b03a632043c3835503d609fa0e9c11117420744615816d02be32141aa881508f208245a241d1989a0744606815f190a04445d0814b168a0c6406f8c8129764ffc6ae41d182be3214088859f19ae2e84a598c3d04ae0d5c23c8b4503a651220afc1111742167c12c861303e20db40a58b45051a0a8461e82a307ba3cd40e381d118ee10c46f88ebb12920c2c9688c4d17a601e40af42a384b2052c6408b450222281c5d042a182962d140f88259190204445d094b3140d0a3632c97ac83e331340888ba103e231942ab8c2b04b232040f5938d128a21f40a5886d1c2a4b3461e41f19856313412c8c81051a30f4ab48b4502222e8418c855b181a296c4a18db9125a0c440f88c7728ee4dd42058c5b05230cccaa0428d82222e841a88c4d0ab624cc185837f2ed109660888ba108f22d149ff8c3d10460a3412c8727078109669ff8c3d04b230ac1e088270b3e29143c789df0b3a1c941bf8795069a4ff4280836905220b4c978425982222e84411847904b22d12148c1810c090a36615825986a209620c0c181273909ae3a586b284b305b4104d28b189907c63c9857306e9049e10488cc8223482c61e8127002632140888c0d04d609646264111a41630f40f88127022232040098c850d26284c6264127822232040098c8504ea0ddc7a690ab0fe2052c5a28be103de52cc61583110f0e007403d827b017a035c12a8c4d0ab219d452a80251286251437c88c91212549422582b72ba6102c19e812702e631da13fcc4d04ef1564b72427582965eb2088c11102c509be1be86fd03c509ae522834f2c2607349c282c901e211844d5425f902a5c6a088d66b08f22d140098c85189a167c1858c3d02220bb41a796131aba073413186a11df20b2406b8b0a83a703e4bd68a45003a098ca1b81d306ca5d7ca5b836b2f29095e6428ba104be11dc12b425f990230f45a293511899095e6408ba1187a321463e97dd02962d1210ac37f05b60c14426874b06d1072e32496fe838b20941c28a18835b17143078dc482a736f457340cf8cea0d6a063c09902a5018e20180992c7a0074056818702a659d406780632e6e322c1ac84ab04423a3444696551146202426490e903961bdc2c582850fa6031c41882d88277132400b40638132054c0c3963d0152033c00e80ad013e39dc919919f21b64edc13591cf07fa3314939888d1126018c45188c7230a)) (q (ReplayFast.packedGroup 6 0xa0c13e82d721e626fc25c83ac825704ac04d864906160a0c9d796f72dfe0d9413e82d725ea2d44114814b030a091412382fe830b2e5c6198c6718462cec0f4817982da057a095c09b0c923fdc4e2812b1986225447686491fee56243248ff70c924b2443081a28253037c1568a3281cf110c90940d9808e0862042c0f51a61017602e85f10ee20014192863d0a4e1cac26d84ab0c961834073860906420b4c4b5814b0c92021404980d32f6a05e2042c2d300ba17c43b88005064a18f4073864905ae3e74042828302960362042c14b000207cc13585cb03ad017613a82b900ba17c43b8800512d6052c32482d705a60c9407f864b0a3a18249fe827b080e034c042962880bb04a43b885f105a600144b58649080e4e9419282d70a4e1474141876b00ba5e42094c40728dd021626f982f1b4a04a4042417980361b0c0bacc8b239e425403b8f8682c30694834415189ae19e2046c37f011a091c170408d811a0b845d582de811b16fc1b685ef0b7a083c046972905061a9ca34814f829639da098d3310431001e0ff800680e729f49d6406b80f22a0a00ec01d009d01862ad89c0803b054400e816700d500761cb814b16f2053c69a81671a861cc40b088db1182018400e80df02621b12030c5071a7d00760b38d4302c2236c46088df029e34d41c3814b16f200745f281e7294e32e40a3953d00c20adc0b6816f19a201cc69d414f829e0cb43a0817502f20f1c69f41799a8a00741b98be482eb0cb4538414f82962de400e8be503ce350c40e816111be252c0a781ff1a7e16842ad8124829f053c19295c082c320741cb814b16f200745f281e70482583c1d18b4b02f2351200ec185011e34fc1cb812502960074674814b022605845a580132e4a35140ba8cd0830b1d0c674406b829601aa098c14b16f2070407081311a4a32e408582f482f312b40ef416185da004c6a2415f818a0a320a8d20b19d104c606f80e10d8a05e4692407386ca60ba035c11317ca0e5c1858d43032a57dc40e962b029a2de41cb86c5169601cc6a2806b27e2057c15b813080d7351497688d726ce237c43f80df043e0a4c12a815106ca01aa0a8cd4525da237c43f834700d73344035812480e7037cb4681a903da1cf41bf8187141233441a8816d2f4a237c46b887f26ce054410f8293052e09543f4828100e602f4a78853d1c29054604e825082630b046684125824a0c946214125993e310a089c30b02c503de0a5832903a503c60a4813081931c2c06491ca80ef179c206974a80cf0efc3528150809f013c6318067173e023c63d807700ce2e7c0478c7b03e6013c63185032b5631b203bc5090211019e0278c6300ce31b403b8505021101de0338c6d009e318c03b850318f501de03b830b2d6a5f6c0338c6d02962d0c23497c718b2306c070814701e2074c64140f182962d0c62580c518760e1c29e81e70312013c3d1881706ae16249e780f100d901deb5a8c3b2fb607fc033814b1686079c0c4804f18c60ca42348c5918960384062845500ee320c2c4881706ae0a349e780f182da5ed40878c2880ef203438d8c910946100424a406780ee07fcad5810902962d0c0f380772d6a30ec0788c83009e318c2b186ff022631d41ab81ff029e20240b0830b15fe1e043c38c29030a14c403384692e8e043c07b411386ae1e1457f830b101103c603b81ff009e318c0a58b43101a312c63a80c508d23164070820909920bba03bc077190631ec0278c630a1218cc084407798f620540278c630aae053c0a58b4303ce290451e8509021260acbf3838b18b20f6c0708459297e1a646148c0b06ca5f1413188310399013e0ce8c7b00ee0424027850718da07f4b898321009f03c40278c8318760d5c0ce8c7b0aba51240ce8c7b01e2013c641814b003a554c0a580f1009e320c0ce8c7b1686290451e81a118520d9405140f986ca098c1a340f1973e07cc027819d06fa1bf451b8c4b022603c418581e281e31d0c61d804f1906067463d814b0e6a24cc17683532f6a30a417293852ace0b24078846080ef013c641814b1686067463d81ef189603a412f8945129e21f44708077173e01ac6148e6b187603e49768c75021e5ed2081c361065501de0ce8c7b009e320c6259421187607cc3768c2906a6040c185826e809f067463d80771876208c0a58b43009e0d3c1c1836d03662e7a03bc379009f013c0c98076809f067463d80770e3215fc0a58b9f0ae631d40b781250e6a0de402781c4824b2e7c625814b168630ec411928b069e5c3c3ca804f12f901de0a58b43033a31ec0f7861300262e7c9668c3b039e14f409285a118965c3c4a4894f018a061c96888e12bd24d64a1280771815073e393814b054506ce614816d2516312a0cec19d011e080c0d98b9e80ef06240a58b43095a01da0d9d6b501f231d42b68c832d6a03e40d98c7481f3052c5a18c4b1876320c1ab818902de03e465f887b119224b42c28c5901ea1aaca1a948104aa52c20d9c14b18965ad461d8357168606cc0e78c29021e5ed48de41cf818a205c0f38b228367052c5a18c4b018a30ec1ab881703ce0d94614816d00d60cdc146887b0df20c2c112419d81d2312a092c82303d20e5c0a58b4328921684bda8945095a21f462582e9185103e607c97b51876312c40b80e93061047629e834f2891042e57d830b193d) (q (ReplayFast.packedGroup 6 0x322c86c4009809e069404180092efe132c096928f00ee3f12004c185006645a4004915080670614027809b0d6e08b433a8033055a303c63380af035633843384083834a0f54bd58279112a23b40418221079e4a4a041c6b7035201dc7ec404b801601d404c837f00960dc4027837f013614f41a780bd06ca0c3c11c867510261e1cb5287b680971924235847500961022005c00b0106027c04c8649031e006c10c889511da0b5c04340a79f0e14848ba4087aeb20d0c0438f87212a04cc8e8409f87ee01d40268edf063619240058083031e02640a7809f258216ec09a8df7112a215c05380a9047e0bec79681b50b4a045a054d1770c29029e7ca812d1f21027e0418075069e19241b282d106e20dfc26a831b0152013476f82c5078a14f405e83d3060e012c2b684750366013c0e081091032027c1228243283e094204fcead01c22e4461782ef186d012e18d80ab058a012c0fe40838802002c324805d1516006c10c889511da01d404c828d01065d640438f8700ba1924545801b043222544769759010e01dc8e7408380ba19247b190a1212a188c6459099013e47aa005c099029e4184005805d223e1004888808321fa1064858910a810744447b9805700ba447c20b82b4801702647b99061006e09c48828075017a446c005804d1dbe447c19795fb2bd643f4885936f2225002e7b9911109924444324911d2236176c3288e310a7a0d3c4d188ef10b22394451851b0c2a020c005805300aa079c0dc8260813f38ac2e6854301c65412044d7971f2501d603a8089019205f406480a714d6310a044c075013209c432482c506360344053815705ae027c88e8f73223e418488385e30f5600dc04492de813f2a2c04f8f951f263dfc7b187ab008604c204fca8b00720864446889112ce022485086ad0eae421a044c26b03ce289c51580a9013e02f40c6811b01123004a1a8f2d286e07f43fa93d881a301d4026820b213a446496482d1234d01d604c82710c92026c19582d702f20b1418d80a90802045419881d3009e0344a1b81090eb61ab47ea916700861c8c354918b00ea4a6a0e9c6b708e2074c8b2813321e905e616b809b09ce26fc5cb822903ce1924185836506e251fc6118c3302f2319a195c0a70135074e05392b680030004305414b8296074a0fbc14b03ed0c760a58c968637052cc22418180020602039c00100e506b600081ac8473052c11c41c38296070a12ec00104b903fe0a580fe8147052c05143178002118209cc14b027108ee000823a8323052c0c8431180020e3a08bc14b022d06d60a581b485e3052c178430f82960ef2183c0010e8d07ae00081ea860b0004330420582960812116c14b0459017e000805e853b052c14e4301829658f217fc14b1b810bf60a58d0e85eb000438842f38002371205bc001016d0bb60008a5085d700042d340e580020392174c00114b90b960008a5e85c7000438042dd8296148a16dc14b09010b660a59054858b052cc0a41838002060a160c00113f10afe00089f68547052cbd842a182965ed214bc14b16950a4e00086a2851b052cb3a42898002265a143c0010bad0a060a58b3c84df052c597426b82962cda12dc14b166109460a58b1e848b052c59a424382962cca120c0010b7108ce0a58b828453052c59d422782962d02112c14b168d087e0a58b2a841f052c594420982962e1a0fec14b08f900060a58000826304c457241b398aa2e5462e8889186106860d08c79081e31ca0c9c1fd041e06642ed82091f6a064c7ad8f850d6e3de479c888f107e0fdcb2d8fb683273de40c98fb506b2225447689a9010d064e0d98fb90c923ef410781991f0a1adc7bc95d91f7e09cc265875b0086145c2d98192836719247de820f03323e1435b8f79043e3ed41fb81b31f6d087e7c2864905123ef2107c4011f6a08267bc825b04e508069e3814b16fa11f20fec6491f7907e64a18a5a83cb079432485c083cb00143c440a58c9202920f1c31502c506de32495a4826f176c01a8736820f041c3249146820f53ec20081990bb6100c026814b07ee44f40f19143026e4b040db8439227e041cc0a41378956450c0cc84031ef209cc01b81e5229213648a0812109d6612c01688fb11ee21e442181370a8a122a0f2c19908063de413980372bd5078eaec8e370332100c7bc8273006e4f120dbc5f907a6452426181248333192493581e303ca192493581b7033209cc2018fbb03c60fdc92a809503f2498c93684db0b6e12cc092419984e6078c05e864924d6066493341f9812a498c4cd914483c7052c81881f903c6100c11a981483c7078c81841f98c9249ac0dbc02303f106660cc81b7040107960f2924a83c7078c92541e5888607e20f1c27303ca078c93641e5aefe45120f1c14b237e026c0f1843f24ce008c0578273008a17940a89263024212f41e788ef112e22a4b1e8fbb270e45120f1c64924d5077e61c8e83186d046e02a811b1075075e30e830b0ec6393c08441d3966a51245a041cf8aba1e62020d003235a01048d791b1122246b20e6c329033507162f582a083830ca40e0840502c907063bd8bd102c906ce29f827283530a1c90740259bae00920d1c68b2c41068628a9781081e15145d1419d804636ba0cac2530211064e2ee95b5175d061e192834c830b0a1c83484cb22a504ae04d86490256) (ReplayFast.packedGroup 6 0x1e42018407036e010481081d701a9010615e8407036e5f049ff83fd0806058c23a80490d5e026c0508c49018e032c54f839d0081031e0ab809b00a2313a055c46b009202aa048c157289202449eb95530a7a03ac0a985070dbe1382048cbbb04265122043cb9d044e31fc4e88c2680cb04ec08a404981e603b40248163057a19243578403018e018c6f781d9286e00ac888801b223a4454882843507f1012623580ed0cfa058423a840300120c0404585f700ca03b415e804907fa19f4180828700e21fcc27f800906221924048808704ce0a640f08241021217ec394868082c3101c076c165000a03b20afd11d221e1eb488f40ed82ca19240d8800901d905460288156829f065c3d5862482731c6c09c4141846a03fa08ac0cd080e045406691ad226248c432492330d6e2e9491883fd2bda48a208ac403019b03340cd8fa6819b03343248fb0819b0f140668f771f4e005c08a84cf1f5904567bb8fa7022a5dfc7d941159f4e086c21a8fa902a23eac7bb84f11f4d03363368af1043501be011806f022a10ec95440a1ad6e30ba040c3291c5900d632880a1006a0204a4f885110aa228c44580cd0576174a09cc64901ca1f5c15f87bc82670b8c3ce412781c2076a072c0e50e365d4432481f480cb024c032411b86ca0502083c32106bd0396324869a81c7192443040858d560212003c08f000d02362f8808c802b007c00a40c98c923652060c2b11fb502f6324979481730d5c12640b18b7a06b2056c4d307c901d616e84dd00ea070a052c4d30d9d01b69b281bf138101ae083913a80b7447c80a91f7284600fc28c889523a2215c1fb840323ba58c47ca402b81ca0c5408d81331b8e04cc058802b0c9201ac34e82832b4a016c30d406b81ca00ac08d8133016202e432485af2f2a01b405280c90552030409392d3305e0d240718c37038e02b40358138815b01b409980b1014a0aa42378c3114c6026a035c02b01ca192405881330b5e046c05c80c90aa2029409a881100da037c14180bd0a0e175403580ac824f00ac072811b026602c405c81350c9216bc064881100da029406f82a9050602f413d82551f3a5b6c369813909fa026c2ac85070baa02b403c967a818301b409980b1014a0aa401580e50c9216bc08d80b9019209ec12a8f9d2f2a0adc16980b50bf62c34548853b186e1e140a096db01821b4c0b98139067a07bc09341419b9218bc12040b98c920a0c7ce827b2b4a20d4c1e8ffd0d3a081cb6d82d305920b2c2fd80b8826704cc058413580be0422099c00501c904c617b93c08237100c324802b01db0a0c0268f9d050e3c3407f40e580da0394156804f0056380402f810908ea0acc09c80e91036192406f8283017a175403c816481cb1e24072802b2b420912072c397014a0a8206acfd708060672058d20b054101b690580b101922ffc0368c0900be042413781ef0566097c4a788e1054211ac0728b8b005607cc0f18bfb14760d4c5fe8275282a1b8409e80d481cb02c40648bff054601b46048a15142209bc02f8109005652fc1b98bfd061635ec55782c30ff60d240e8939c81630794150406d80564e64058402b869e03b408d818902da00ac1c4826f03ce0dc41bf82a117fe03240728c0908de300c070809b185a03a40af806d061605049f040e580560dc41bf80c905462854508826f023652fc076402b86e203b408d80e500560aa41bf8c3e82370dc41be80e281db0dc41b280c081cb00ac156804f05524ffc5118a1f01ca52fc09c40e580560ab423a804e8057017c084834f06e20df41b2837f01c6091406080c9103a1e1c0728227005607a440e88d7131e073cb7940e586e202c2015c05f0212232401593250e5a1ccc15b969104b500ae3c3838d119200ac14594ae81c72e2c5c882a904a1032661f8c0f05520892060cc1f17fa0aa412140ad83920a0202fc0f300be39ac15040ab8c92247a02fc32900bd02a6054804e80bf02b405595e3275a017c41784bf02f628a413380e480bf0764079816301564eb4af18e6b015a1be4152948111420954133805f0182032411b880f0e420346574830f009e08e42e1884f015103260e68408815b1dec055c407304102a612882af1721029e35781fc813f03a46174087801209ea017c38d01be00ba041d6b7044901de14c89d480eb07b4107406780ce51340a788290e4e36ac38d87130e4a01d402e93dd062a01dc3dd90410c2e1b62033c7271b560b4c38d87130e4a01d402e81e50012192419292cd062a01dc9d293c9081207f422d88a707d60a24120874f05260794009866b02d2019a03bc013013101d60098074808f069c023816080eb0024324827b0e4e36ac02e81e5015a0c0400389cf03f9019e1278b512a820a84033861909410166a9781fc80130df4004404b80b2063cb0b4033aeb2322c053400b87ee444a004c325001210041bf837104e2002c03b82a1286a0a1418786490012017404d807501320d3c05e804b03fa1234271856d01da020c043906d006645b48a8910922b6563c15a40878ea2026c02e830f009614f43248047009e322c33a88130f6e4a4c3c195b6810707f4004805d051a149c003820080ef002403a847500ba038c2c5404b8c920884019c675009d00260058099029e012c1bf82d700b6013c32483f700121ab40ee80332e621adc86d40338352)))) (q (q (ReplayFast.packedGroup 6 0xdfc10193dd024a019418a92cd065219242b785a51052513422487d908be02fc3c88019004e0a34217808706c606741d9875b19a502468798cab0f6501961b393dd0fa61f3ca26816501260c74b7f404580ce072a001c0170c920114bbc804103f60244bac80030037322c8e891cd025a4252001c01b20c238c488d911f22225d3c9869411015a16cc36b88eb0f561394493800303f2144a022c0450cca027409a40458c920114032840300fb06a435b822080cb027402740458c92071400b8217111e20fc449895919160114032807d08064a4203ec75f002d01963bd809d02110116022875d25e65392022c64900f22584060401780f204540328c8b00f2045400b804500ca192489b85e5079e239c41f910d080e44d41fe86b70ed1019603c806480e71094037406d8bc6053a006c5e527d2003408f83c31f0100d646b88c911be21ac4a09359006a5212017c81f1be225244b992d1128623249b3894f02de15140f786930632037c0178159272e062c094954f2a42015430085db0069009600582e68003013c02f8163000201b403a8025103e01cc38d813901ca1f0c3e68c9114de14f41a7817b0c3a18fc175814b26523894a908c310fd21a4c5ff825906da102c21281df183d01ce000807301d2313a039c001187e058c0368025009e08945248a4d103e01d402f85a128920d3c5748143030201cc4618c0e80db00040b197c7018e11a407b822518e2317460e8c4f01c2051c5d1804f187e20841c3822500be07a406293cf00fa0d3c574816b2a3a3724064402580be013c03a822718722e7463f813901ca14f41a7945311be2964624400182c600040588b908003058c0008075009e204c02f8751019601442ae9553048a25144a4890925a225cc05082ff0cea52ec5e9806d089a1af401292e10149032e0008c39016300040b1805f0162054462440b180be013c32480818cea0102000c82f000217342df870f04b9000606387a32fb6058c0408589105e07fc2be80c900021df4058840727450326174830480031cfc0ff845502c61e8cbed80810b1216f4c1081450002109c17940c783fe1d0436e4081b042101c0404005800a034200ec0050039013e002804e817b001411c4021800a0082059c0050165028e00280a2815f001418740ab800a184a054c00504790256002822c8113001414e405b800a1d82026c0050a4d012e002848c808700143cb403f800a147201cc005052d00b600293ee804700141044011800a008c0fe845b002600443e987cf03ee09ec0c8866903d61022011c7cf0fa615bc2284011800a1174ab9856f03f9002e00586490081002e025802d0802010c00580231fda010c184801108063d5a008c03907ee55dc804400b809600b42008043004610f4005803f002257c444a8893111e215c4ac883f2c62013404a83f723aa47743ad86db096218ac33a833e809b0fdc8e94011887a00b4008804d080602547c540118022100c1fb8f888023012c01684010086008c336801100b501362018f8c801710f4200804b005a010c011804d223e125c005404d812a4452025c02d17a210040218023009641847ef8f63087a57c484c888d07ee025441e90973096426a025c02d1dbe00645e884010086008c2ed804d0112012c21e80a901560254b0c8f8c815710f4b0c8f8a8153445c45d9114811300b4200804301120fdc8044089805a3b7c00c843d07ee475445d91d2809b00142fc802d09b62f4420080430046176c33681210966007433a83f7009a444c8048da7236e4b2416a80fa809b12cc090847f09d6012c2db8f731b4e064c3e9823b1a6d012e7ab867b1fd9010eaec80a88047010c200802d01fa4044011809523d22f4484f85b71f21010e200911b005a008c04a91e923ea266c84f402d880219b41fb8403005a3e4488d804b23b100b605580a9009a0fdc76c84d90956176c0169113212e37948ea402d815602a402684031db2136425580431ee6446483091170242612c01684eb11ee1504421848a808719b405580a9009a100c76c84ab09b2010c33d8088808717fc05782c5020206242278f971ec63e34021812109d60f7c69e88fa815719b40558fed02220fdc80484030cf63d5a055c445223247b41fb91d7080619ec7c740a98122100c00481408123100c3bd8bf10329021e20382e480b30dfc3938005010e19243ef857303ea024402680590379024632480130639021e3248c3480df00140fe4049800a02a2020d0a10082012488e840123e63e4c33d83f723b5012685084030083473c2648268800b001420380050082100c05580490c9209f412a806f00e304ac247406f88d60af423a93ff00820c2c037807104ad01be00293ff0142026c15e84750116024c020815d061601244138c49018e3aec29e82ec800b01040028041009219240db828300de20b4aee406f80820af404380c90092192414183f708ea02f404880ab03960b5c9d285390b0e03ac037821d0eb60422064c049051d021e23a809100820c2c0558049057a19243578755091e00ac14280c904fa0a0c7e781711fee0954131834f116224cc147808681234ffc024864905060d3c13e82550142026c020830b06520a3c0e582d706ca055c1ca839f11be235c4a588c9019611d40488d1e8197010418594af08ea0dcc667404182ca02ac02482bd0c92) (q (ReplayFast.packedGroup 6 0x1ac0c9803b00350096268806c8037000c0cc8193004e43fa008c9b705bd0016001807f0d5a42148a940038c920014012801100565c941858003064202f400d82d7057209ec0338255035e00b200dc025006e021404d80e90036549416f804906fe020c0f48095017100460128321006e0ca418a80410bce013c185801b00060044141827b05be019c12a809502fe504c46d88d700a22304b9281af15d200a40c94011804a0c8401b8041009e0c2c1a7800906fe0d941be951304fa025446f88d704aa2324ab68675002100b601b80af00925f8c05e40298a420e1c01281092c2e4094029805503da55f40188c1102da2e32012c3250009006e00d8029004a000c0a04029804a01ea010c6b7009d006e012800300360084002864905a60ca418a832107aa011c0d7804d006e00e4051975902e90086192801b005e0094001824b0462008437585f10c92542c1204021804a0b8200dc0250042013c0028649062a0c84169801b014601f4ae984e305b50086012802f0006093c118825305a619242fd804513ea574c879840909c63f3c06c8895127a08bc193831f00423e7413d8e6f053601dc37782cd0bb20c5c016859f006a168c014402d85a6138c0168186808b0b2c120809704da317ca664039804a574c16784e321e604646118b972b7e0d441394033825e337c79a95d2805f0014324802500060b4c1ea802f0056006c098803280375d6400d402f800a192416983d5004a000c189831f008a091c0198f9d04f618dc320802f161a5cbc8798038808b000c4d24035aba60064879876e805f02d408d8ca880530eac73980ef249e493405d8566804b0b44002c1650007000c1928321006e0ca4084881d062a0c2c03c80930116002c20183fd005201bc0478099000a026c012402981ea1f8433b8183054e02da012c50f04d50016324827d25ea01c2001c0030762006403c8087011e07fc64f94bd009e000401b8a9d05fa2a549a88c148007027403c8087215e00040898063001602ac0a2808b0126101c00186f90c9201bc1fe81170fc250d40d581912e4a276cb7f825504ce04fc6a382d5029203c450180692c6a00140124011974603a452c400ba4160144015800b0022044c0f98649008200dc02781af027a01e40498017058219dc06d80951042504ca3881048023002c015864924160104084803700a2004404a80291746042401b804f08d2317462784110ec6030a014c1ed009e19d40ab8a2714560d5c0174011801600ac324920b008204240288011012a141c03a804f006e20840568091284e14f40d082232b362ba4bd2802900ca2e8a008c00b0056192405480408017482c01580510032004c005801101be01bc0278037104204241a68caf006a14245ce8c491832055201ac10b155900be06f88210b565e943b185db0c3e504c15597bf00ae00d2008c0190212089c2848228801700ac324805100b2004c00c8075009e1a4c0848037001600bc135400b8082002c0128045002212a43af875b08e500be00c8037009e31240ab8a27145600bc0528c470a7a016c25d4065809e0c64627405b8c92124c02d8a3507de0bd49f5405b80e6528a028d6b700a2302400c805b181d01460158065006e0144084805b181e004c5c5808128923aec1a8830b061a2ff410a8bfa810303a4600405b8056013c324805a80cb01949668c0e80cb01945c5804f0162041c5fe40519cd600dc0288b8b00cb00ac3248041009e004c044405181021b1401580510aae303c0329448810302043a180810646303c0278b8b0162040c5fe4081805619240208037009e0204044cc0f0cea3002040c64901ca0474099405b81023002021c0430166016c67b4085855e013a011c023043e08cc102938c80c3013c1578094805b5aa40374015862a5a341bf827b002a099413381f128da0c0c016821107ae068a016c08d005900de01b8c39011e00dc61c8019187e013c1228b91185e033c1ec8c1f021e30dc3c2812708d230c201bc09f009e167c05380371722004c61780c1069e00dc5c881f327ca013c1229427129225cc61f822b17fe03d40bb80d7050e04f418840378142167c03780c5009e091418c8bff031200dc61b80c115d20d3c324806108b6021474d952f0a5253c2042d6bd017d018605f87510fc20fa44b84037818a307c060818915d2013c1229427128624b4486834f0b3e1924a3b840b006e00ac13d8c2f0c9a30c407a86ab010a0a44aa0808903460b1c10840378142287c02782451446031460f9427128624b4a3b968b02da251443e80bf103215e4030819f082a00dc06e8121293d0316060834f0c92032413d40c1818e1924027824503de09ec0648c1f018a031c324827b0182032650f8a23048a013c1318bff013e0922063c365183e013c12281ef018203160098c3f0f0e09dc05040c1983e013c122881f172205b494580a0817f042419480008163554c4a2896d128623242ae878706aa4c949d582b70df20dc416f40ad903e1a4c06f818b0de221ac3b18977021902960f7881f284e3af4048c693128625244a7936725a225cc47089a1128206ec35f8137074d01860628060810f005c0664065869e0392022c00b091d009e241805713ad0066032804506fe4f7400c80650c921694414944d05be112422f807b051a06d417c856a80334f742b782030122) (ReplayFast.packedGroup 4 0xb649f08243044e1e1c13b809a801f001cb41827f00b5001e3248017064a00dc3248017000e023c009804303e604f40d780790806024c0ad8fcf0622036c007802b005201ba007c1890c92010402b80532f7e13242e7800f0232039c18b8034802f005c01d805500b2094c01040078c925a0c003803b00aa008402c40078c925a0c0038019004603fc18a81910c9209ecb418409114e002c018801b00d22ba4033845e80475a0c0038009003301d401b864904fa01ec07196ff057209541a78365016601ac1d188df005a01040298035009200e401e802500720124029805b129600643ad84cb0e2a100c0118a5907a1006602d8053009200e4afd8044800f0064b4180370c92001c01d806100a9001e0ff9683062a04f40288099001203fc003946f20824e3c005806480a30064b41864904fa01ec15c825506ca0424016805b0eb600e2019c03300a1002e142800a80e303e40284015802a0142001c00302bd00ae142802a80db000c0c2406b80060ce2034c0d300a1019e4ff805080cb0a940284063853e014202dc00322350166001913480af000c8884055800644da029c00320c10126001910a808f000c887404580063dca01dc003221900e6001911e806b000c7f6403184c60142017c003222900a607a8050804f000c88b401b8006))) (q (ReplayFast.packedGroup 3 0x9ec03d8255000e007402580530082015c0228047007208343d08027282600ca003c4e709c6004471580a3005e014c02080570072000c21a83ba800b000402e840100da19241ea82d1000a001c025800d00ad001e000805d080200dc1bf80b306ca0d3ca37804d061618740038075074623744b98009009e002c03280630d1e095401686c0801b014c858804880130c2c1bf8001080201741688365062a01b401f8649271e007c00481d504aa00b4029804100ae1bcc0064007a8de07fc21081228003482c003816700020ca4003c0072d06002a003c00f000e0c2c3249683006e02141cc839b05fa0bc40a6801500e2) (q (ReplayFast.packedGroup 1 0x1742008649000a1d4402f800700a6015c01c80032821001e000805d08020b4402b800d00710016000805d080201b401f80370616192418a800505be) (ReplayFast.packedGroup 0 0x1080e05941908001080e000414a83250002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35290 : (runProg 6 (evenMask 217) (s35290,get4 s35290 0) p35290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h74 h76 h82 h86 h88 h90 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3256 127),(R Z6946 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),Z4173,Z7591,(R u79 Z792 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5213 u20 20) u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2598 49),(R Z6130 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3458,(R Z7062 u74 74),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4464,Z7755,(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2084,(R Z5310 u20 20),Z2084,Z2084⟩,⟨(R Z2779 u22 22),Z6292,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z365,Z3665,(R Z7178 u82 82),Z365⟩,⟨Z1388,Z4696,Z1388,Z1388⟩,⟨Z2241,(R Z5790 u102 102),Z2241,Z2241⟩,⟨Z2986,Z6572,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z658 79),Z3848,Z7356,(R u79 Z658 79)⟩,⟨(R u90 Z1545 90),Z4898,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2395 u102 102),Z5991,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3124,(R Z6793 u88 88),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 Z3273 63),Z6972,(R u65 Z25 65)⟩,⟨Z934,(R Z4210 u20 20),Z7629,Z934⟩,⟨Z1896,(R (R Z5249 u20 20) u102 102),Z1896,Z1896⟩,⟨Z2658,(R Z6162 u74 74),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z200 1),Z3506,(R (R Z7093 u74 74) u88 88),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R Z4520 u102 102),Z7806,(R Z1177 u88 88)⟩,⟨Z2130,(R Z5479 u102 102),Z2130,Z2130⟩,⟨(R u127 Z2841 127),(R Z6368 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3725,(R Z7217 u82 82),(R u1 Z415 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z4756,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2316,(R Z5816 u102 102),Z2316,Z2316⟩,⟨(R u90 Z3007 90),Z6623,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z694,Z3885,(R Z7490 u88 88),Z694⟩,⟨Z1628,(R Z5071 u20 20),Z1628,Z1628⟩,⟨(R Z2478 u40 40),(R Z6030 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3175,Z6814,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,Z6999,(R u1 Z42 1)⟩,⟨Z967,(R Z4243 u20 20),Z7687,Z967⟩,⟨Z1942,(R (R Z5277 u20 20) u102 102),Z1942,Z1942⟩,⟨(R u100 Z2689 100),(R Z6196 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z251,Z3575,(R Z7117 u74 74),Z251⟩,⟨(R Z1260 u26 26),(R Z4600 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2147 44),Z5656,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2884 u40 40),Z6438,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z512,Z3756,(R Z7242 u82 82),Z512⟩,⟨Z1491,(R Z4780 u20 20),Z1491,Z1491⟩,⟨Z2350,Z5849,Z2350,Z2350⟩,⟨(R u127 Z3050 127),Z6700,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4016 u102 102),(R Z7520 u88 88),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5144,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),Z6068,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3212,Z6840,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3378,(R (R (R Z7039 u74 74) u82 82) u88 88),(R u1 Z103 1)⟩,⟨(R Z1048 u22 22),Z4352,Z7719,(R Z1048 u22 22)⟩,⟨(R u104 Z2009 104),(R Z5294 u20 20),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2738 113),(R Z6227 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3619,(R Z7144 u74 74),(R u15 Z309 15)⟩,⟨(R u90 (R (R Z1340 u74 74) u82 82) 90),Z4644,(R u90 (R (R Z1340 u74 74) u82 82) 90),(R u90 (R (R Z1340 u74 74) u82 82) 90)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5722 u102 102),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u49 Z2930 49),Z6547,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z3800,(R Z7282 u82 82),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u86 Z1528 86),Z4857,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2366,Z5943,Z2366,Z2366⟩,⟨(R u44 Z3088 44),(R (R Z6731 u74 74) u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4122 u20 20),(R Z7543 u88 88),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),Z5173,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2545 49),(R (R Z6104 u74 74) u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3229,(R Z6889 u74 74),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3260 127),(R Z6950 u88 88),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4180,Z7597,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5218 u20 20),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2621 113),(R Z6136 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3465,(R Z7069 u74 74),(R u76 Z175 76)⟩,⟨Z1132,Z4472,Z7763,Z1132⟩,⟨Z2104,Z5443,Z2104,Z2104⟩,⟨(R u86 Z2794 86),Z6316,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z376 u40 40),Z3672,(R Z7200 u82 82),(R Z376 u40 40)⟩,⟨Z1393,Z4706,Z1393,Z1393⟩,⟨(R u44 Z2254 44),(R Z5798 u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z2991 u26 26),Z6588,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z671,Z3863,Z7387,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4903,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2399 u102 102),Z5999,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3136 63),(R Z6797 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3293 127),Z6983,(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R (R Z4218 u20 20) u102 102),Z7643,(R Z940 u20 20)⟩,⟨(R Z1918 u102 102),(R Z5255 u20 20),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6168 u74 74),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3524,(R Z7098 u74 74),(R u65 Z221 65)⟩,⟨Z1190,Z4532,Z7815,Z1190⟩,⟨Z2135,Z5494,Z2135,Z2135⟩,⟨(R u127 Z2850 127),(R Z6386 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3730,(R Z7223 u82 82),(R u65 Z447 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z4764,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2326,Z5824,Z2326,Z2326⟩,⟨(R u90 Z3011 90),Z6660,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z707,Z3931,(R Z7499 u88 88),Z707⟩,⟨(R Z1653 u88 88),(R Z5093 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2509 49),(R Z6035 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3188,Z6821,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,Z7007,(R u65 Z62 65)⟩,⟨Z1006,(R Z4249 u20 20),Z7693,Z1006⟩,⟨(R Z1946 u40 40),(R (R Z5281 u20 20) u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u100 Z2693 100),(R Z6202 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z269,Z3589,(R Z7122 u74 74),Z269⟩,⟨(R u90 Z1267 90),(R Z4610 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2151 44),Z5660,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u104 Z2891 104),Z6494,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3761,(R Z7247 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1496,(R Z4804 u102 102),Z1496,Z1496⟩,⟨Z2354,Z5853,Z2354,Z2354⟩,⟨(R u127 Z3061 127),Z6706,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4024,(R Z7525 u88 88),(R u79 Z743 79)⟩,⟨(R Z1733 u36 36),(R Z5158 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2532 113),Z6086,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3217,Z6853,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,(R (R Z7043 u74 74) u82 82),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),Z4360,Z7728,(R u86 Z1057 86)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5298 u20 20),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2745 113),Z6242,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3635,(R Z7150 u74 74),(R u79 Z331 79)⟩,⟨Z1350,Z4656,Z1350,Z1350⟩,⟨Z2189,Z5735,Z2189,Z2189⟩,⟨(R u113 Z2946 113),Z6556,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z3816,(R Z7290 u82 82),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u90 Z1533 90),(R Z4872 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2370,(R Z5959 u74 74),Z2370,Z2370⟩,⟨Z3101,(R Z6737 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z761 15),Z4142,(R Z7554 u88 88),(R u15 Z761 15)⟩,⟨(R u100 Z1796 100),Z5177,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2549 49),(R Z6112 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3238 63),(R Z6899 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3265 63),(R Z6956 u88 88),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4193 u20 20),Z7604,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1875,(R Z5235 u20 20),Z1875,Z1875⟩,⟨(R u113 Z2632 113),(R Z6146 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3491,(R (R Z7083 u74 74) u88 88),(R u76 Z181 76)⟩,⟨Z1142,Z4492,Z7767,Z1142⟩,⟨Z2109,Z5457,Z2109,Z2109⟩,⟨(R u63 Z2814 63),Z6347,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 Z383 104),Z3684,(R (R Z7205 u82 82) u88 88),(R u104 Z383 104)⟩,⟨(R u90 Z1421 90),Z4716,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R Z5803 u102 102),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z2997,Z6599,Z2997,Z2997⟩⟩,⟨⟨Z683,Z3874,Z7422,Z683⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5062 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6014,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3152 127),(R Z6803 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3297 127),Z6989,(R u65 Z34 65)⟩,⟨Z950,(R Z4227 u20 20),Z7649,Z950⟩,⟨Z1923,(R Z5260 u20 20),Z1923,Z1923⟩,⟨(R u100 Z2679 100),(R (R Z6177 u82 82) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3546,(R Z7104 u74 74),(R u65 Z232 65)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4540,Z7842,(R (R Z1203 u20 20) u22 22)⟩,⟨(R u44 Z2139 44),Z5506,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2860,(R Z6394 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R Z455 u74 74),Z3738,(R Z7228 u82 82),(R Z455 u74 74)⟩,⟨Z1452,(R Z4771 u20 20),Z1452,Z1452⟩,⟨Z2339,Z5830,Z2339,Z2339⟩,⟨(R u63 Z3024 63),Z6670,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z719 u74 74),(R Z3984 u20 20),(R Z7509 u88 88),(R Z719 u74 74)⟩,⟨(R Z1657 u88 88),Z5116,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2514 49),Z6042,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3198,Z6827,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z88,Z3351,Z7015,Z88⟩,⟨(R Z1020 u82 82),Z4326,Z7697,(R Z1020 u82 82)⟩,⟨Z1989,(R Z5285 u20 20),Z1989,Z1989⟩,⟨(R u49 Z2707 49),(R Z6211 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3602,(R Z7128 u74 74),(R u86 Z281 86)⟩,⟨(R u90 Z1315 90),(R Z4620 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2155,Z5690,Z2155,Z2155⟩,⟨(R u104 Z2902 104),Z6518,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z550 79),Z3765,(R Z7255 u82 82),(R u79 Z550 79)⟩,⟨Z1503,Z4811,Z1503,Z1503⟩,⟨Z2358,Z5863,Z2358,Z2358⟩,⟨Z3071,Z6711,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z747 79),Z4032,(R Z7530 u88 88),(R u79 Z747 79)⟩,⟨Z1737,(R Z5164 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2536 113),Z6092,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3221,Z6878,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,(R (R Z7049 u74 74) u82 82),(R u65 Z128 65)⟩,⟨(R u86 Z1110 86),Z4426,Z7738,(R u86 Z1110 86)⟩,⟨(R u104 Z2065 104),(R Z5302 u20 20),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2756,Z6256,Z2756,Z2756⟩⟩,⟨⟨(R u79 Z343 79),Z3642,(R Z7161 u74 74),(R u79 Z343 79)⟩,⟨Z1361,Z4668,Z1361,Z1361⟩,⟨(R u44 Z2197 44),Z5740,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2955 113),Z6560,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3827,(R Z7307 u88 88),(R u15 Z630 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z4879,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2378,Z5966,Z2378,Z2378⟩,⟨Z3112,(R Z6747 u74 74),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z768 15),(R Z4154 u102 102),(R Z7563 u88 88),(R u15 Z768 15)⟩,⟨(R u100 Z1801 100),Z5186,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2569 113),(R Z6117 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3248 127),(R Z6906 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3269 63),Z6961,(R u65 Z21 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4202 u20 20),Z7619,(R (R Z887 u20 20) u22 22)⟩,⟨Z1886,(R Z5243 u20 20),Z1886,Z1886⟩,⟨(R u113 Z2636 113),(R Z6156 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3498,(R (R Z7087 u74 74) u88 88),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1167,Z4502,Z7791,Z1167⟩,⟨Z2116,Z5463,Z2116,Z2116⟩,⟨(R u63 Z2826 63),(R Z6359 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3699,(R (R Z7211 u82 82) u88 88),Z406⟩,⟨(R u76 Z1426 76),Z4724,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2303,(R Z5810 u102 102),Z2303,Z2303⟩,⟨Z3003,Z6616,Z3003,Z3003⟩⟩,⟨⟨Z690,Z3879,Z7444,Z690⟩,⟨Z1617,(R Z5067 u20 20),Z1617,Z1617⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6019,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3163 127),Z6808,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3316,Z6993,(R u1 Z38 1)⟩,⟨Z962,(R Z4238 u20 20),Z7665,Z962⟩,⟨Z1932,(R Z5264 u20 20),Z1932,Z1932⟩,⟨Z2684,(R Z6186 u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z239 65),Z3555,(R Z7112 u74 74),(R u65 Z239 65)⟩,⟨Z1248,Z4550,Z7852,Z1248⟩,⟨Z2143,Z5635,Z2143,Z2143⟩,⟨(R Z2880 u40 40),Z6412,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3745,(R Z7237 u82 82),(R (R Z482 u12 12) u26 26)⟩,⟨Z1470,(R Z4776 u20 20),Z1470,Z1470⟩,⟨Z2345,Z5843,Z2345,Z2345⟩,⟨(R u63 Z3036 63),Z6692,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z723 u74 74),Z4002,(R Z7514 u88 88),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5134,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6062,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3208,Z6835,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,Z7032,(R u1 Z92 1)⟩,⟨Z1038,Z4340,Z7708,Z1038⟩,⟨(R Z2002 u40 40),(R Z5289 u20 20),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2727 113),(R Z6220 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3615,(R Z7134 u74 74),(R Z295 u102 102)⟩,⟨(R u90 (R (R Z1335 u74 74) u82 82) 90),Z4634,(R u90 (R (R Z1335 u74 74) u82 82) 90),(R u90 (R (R Z1335 u74 74) u82 82) 90)⟩,⟨Z2170,Z5707,Z2170,Z2170⟩,⟨(R u49 Z2917 49),Z6538,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3774,(R Z7269 u82 82),(R u79 Z557 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z4850 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2362,Z5872,Z2362,Z2362⟩,⟨(R u44 Z3083 44),Z6719,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z751 79),Z4040,(R Z7536 u88 88),(R u79 Z751 79)⟩,⟨(R Z1763 u102 102),Z5168,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2541,Z6098,Z2541,Z2541⟩,⟨Z3225,Z6882,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z141,Z3420,(R (R Z7054 u74 74) u88 88),Z141⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4444,Z7744,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5306 u20 20),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2775 u22 22),Z6272,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z353,Z3649,(R Z7171 u74 74),Z353⟩,⟨Z1370,Z4684,Z1370,Z1370⟩,⟨(R Z2236 u108 108),Z5749,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2965,Z6566,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z647 79),Z3832,(R Z7314 u88 88),(R u79 Z647 79)⟩,⟨(R u86 Z1541 86),Z4886,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2386,(R Z5976 u88 88),Z2386,Z2386⟩,⟨(R Z3120 u108 108),(R Z6753 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z788 79),Z4164,Z7577,(R u79 Z788 79)⟩,⟨(R u100 Z1848 100),Z5192,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2575 113),(R Z6122 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3252 127),(R Z6911 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3257 127),(R Z6947 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z794 79),Z4174,Z7594,(R u79 Z794 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5214 u20 20),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2606 49),(R Z6131 u74 74),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3460,(R Z7065 u74 74),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4469,Z7756,(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2089,(R Z5311 u20 20),Z2089,Z2089⟩,⟨(R u86 Z2783 86),Z6310,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z367,Z3668,(R Z7187 u82 82),Z367⟩,⟨Z1389,Z4698,Z1389,Z1389⟩,⟨(R u44 Z2243 44),(R Z5791 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z2988 u26 26),Z6579,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z659 79),Z3854,Z7359,(R u79 Z659 79)⟩,⟨(R u86 Z1546 86),Z4899,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2396 u102 102),Z5992,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3125 63),(R Z6794 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z3274 63),Z6974,(R u65 Z26 65)⟩,⟨Z935,(R Z4211 u20 20),Z7631,Z935⟩,⟨Z1897,(R Z5251 u20 20),Z1897,Z1897⟩,⟨(R Z2668 u36 36),(R Z6163 u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3517,(R (R Z7094 u74 74) u88 88),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),Z4522,Z7807,(R Z1179 u88 88)⟩,⟨Z2131,Z5484,Z2131,Z2131⟩,⟨(R u127 Z2846 127),(R Z6370 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3726,(R Z7218 u82 82),(R u1 Z426 1)⟩,⟨(R u90 Z1433 90),Z4757,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2317,Z5819,Z2317,Z2317⟩,⟨Z3008,Z6624,Z3008,Z3008⟩⟩,⟨⟨Z695,Z3886,(R Z7491 u88 88),Z695⟩,⟨Z1629,(R Z5072 u20 20),Z1629,Z1629⟩,⟨(R u104 Z2494 104),(R Z6031 u74 74),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3177,Z6815,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,Z7000,(R u1 Z43 1)⟩,⟨Z969,(R Z4244 u20 20),Z7688,Z969⟩,⟨Z1943,(R (R Z5278 u20 20) u102 102),Z1943,Z1943⟩,⟨(R u100 Z2690 100),(R Z6198 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z260,Z3578,(R Z7118 u74 74),Z260⟩,⟨(R u90 Z1262 90),(R Z4604 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2148 44),Z5657,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2885 u40 40),Z6440,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u15 Z524 15),Z3758,(R Z7244 u82 82),(R u15 Z524 15)⟩,⟨Z1492,(R Z4781 u20 20),Z1492,Z1492⟩,⟨Z2351,Z5850,Z2351,Z2351⟩,⟨(R u127 Z3051 127),Z6702,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4018,(R Z7521 u88 88),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5146,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),Z6070,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3213,Z6842,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3380,(R (R Z7040 u74 74) u82 82),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),Z4354,Z7720,(R u86 Z1051 86)⟩,⟨(R u104 Z2010 104),(R Z5295 u20 20),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2739 113),(R Z6230 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3620,(R Z7146 u74 74),(R u15 Z318 15)⟩,⟨Z1341,Z4646,Z1341,Z1341⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5723 u102 102),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u49 Z2932 49),Z6548,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3810,(R Z7287 u82 82),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1530,Z4858,Z1530,Z1530⟩,⟨Z2367,Z5954,Z2367,Z2367⟩,⟨(R u44 Z3091 44),(R (R Z6734 u74 74) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4124 u20 20),(R Z7544 u88 88),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),Z5174,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2546 49),(R Z6106 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3232 63),(R Z6890 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3261 127),(R Z6951 u88 88),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4184,Z7599,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z5219 u20 20),Z1871,Z1871⟩,⟨(R u113 Z2622 113),(R Z6138 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3467,(R Z7070 u74 74),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1133,(R Z4478 u102 102),Z7764,Z1133⟩,⟨Z2105,Z5447,Z2105,Z2105⟩,⟨(R u86 Z2797 86),Z6320,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z377 u40 40),Z3675,(R (R Z7202 u82 82) u88 88),(R Z377 u40 40)⟩,⟨Z1394,Z4708,Z1394,Z1394⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5799 u102 102),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z2992,Z6591,Z2992,Z2992⟩⟩,⟨⟨Z677,Z3866,Z7394,Z677⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5058 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2400 u102 102),Z6000,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3137 63),(R Z6798 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3294 127),Z6984,(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R (R Z4219 u20 20) u102 102),Z7644,(R Z941 u20 20)⟩,⟨(R Z1919 u102 102),(R Z5256 u20 20),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6170 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3536,(R Z7099 u74 74),(R u65 Z225 65)⟩,⟨Z1191,Z4534,Z7817,Z1191⟩,⟨Z2136,Z5496,Z2136,Z2136⟩,⟨(R u127 Z2852 127),(R Z6387 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3732,(R Z7224 u82 82),(R u65 Z449 65)⟩,⟨(R u76 Z1439 76),Z4766,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2327,Z5827,Z2327,Z2327⟩,⟨Z3012,Z6663,Z3012,Z3012⟩⟩,⟨⟨Z712,Z3978,(R Z7500 u88 88),Z712⟩,⟨(R Z1654 u88 88),Z5095,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2510 49),(R Z6036 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3194,Z6823,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z7010,(R u65 Z65 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4250 u20 20),Z7694,(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1948 u40 40),(R (R Z5282 u20 20) u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2695,(R Z6203 u82 82),Z2695,Z2695⟩⟩,⟨⟨(R Z270 u22 22),Z3591,(R Z7124 u74 74),(R Z270 u22 22)⟩,⟨(R u90 Z1268 90),(R Z4612 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2152 44),Z5661,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2896,Z6495,Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3762,(R Z7249 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1497,Z4806,Z1497,Z1497⟩,⟨Z2355,Z5855,Z2355,Z2355⟩,⟨(R u127 Z3062 127),Z6707,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4026,(R Z7527 u88 88),(R u79 Z744 79)⟩,⟨(R Z1734 u36 36),(R Z5160 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2533 113),Z6088,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3218,Z6860,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3397,(R (R Z7044 u74 74) u82 82),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),Z4364,Z7730,(R u86 Z1058 86)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5299 u20 20),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2750,Z6244,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z334 79),Z3637,(R Z7151 u74 74),(R u79 Z334 79)⟩,⟨Z1355,Z4660,Z1355,Z1355⟩,⟨(R u44 Z2191 44),Z5736,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2947 113),Z6557,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z618,Z3817,(R Z7291 u82 82),Z618⟩,⟨(R u86 Z1534 86),(R Z4873 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2373,(R Z5960 u74 74),Z2373,Z2373⟩,⟨Z3106,(R Z6738 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z762 15),Z4144,(R Z7556 u88 88),(R u15 Z762 15)⟩,⟨(R u100 Z1797 100),Z5179,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2550 49),(R (R Z6114 u74 74) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3239 63),(R Z6900 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3266 63),(R Z6957 u88 88),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4194 u20 20),Z7606,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1879,(R Z5236 u20 20),Z1879,Z1879⟩,⟨(R u113 Z2633 113),(R Z6147 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3493,(R (R Z7084 u74 74) u88 88),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1150,Z4496,Z7768,Z1150⟩,⟨Z2110,Z5458,Z2110,Z2110⟩,⟨(R u63 Z2815 63),(R Z6350 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3686,(R (R Z7206 u82 82) u88 88),(R u104 Z392 104)⟩,⟨(R u90 Z1422 90),Z4718,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R Z5806 u102 102),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u90 Z2998 90),Z6600,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z685,Z3875,Z7434,Z685⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5064 u20 20) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6015,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3153 127),(R Z6804 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3298 127),Z6990,Z35⟩,⟨Z952,(R Z4228 u20 20),Z7650,Z952⟩,⟨Z1929,(R Z5261 u20 20),Z1929,Z1929⟩,⟨(R u100 Z2681 100),(R (R Z6178 u82 82) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3547,(R Z7108 u74 74),(R u65 Z233 65)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4542,Z7849,(R (R Z1204 u20 20) u22 22)⟩,⟨(R u44 Z2140 44),Z5591,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2863,(R Z6398 u88 88),Z2863,Z2863⟩⟩,⟨⟨Z466,Z3739,(R Z7229 u82 82),Z466⟩,⟨Z1456,(R Z4772 u20 20),Z1456,Z1456⟩,⟨Z2342,Z5831,Z2342,Z2342⟩,⟨(R u63 Z3025 63),Z6671,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z720 u74 74),Z3990,(R Z7511 u88 88),(R Z720 u74 74)⟩,⟨Z1659,Z5120,Z1659,Z1659⟩,⟨(R u49 Z2515 49),(R Z6046 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3199,Z6828,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,Z7025,(R u1 Z89 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4328,Z7701,(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z1998 u40 40),(R Z5286 u20 20),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2713 49),(R Z6212 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3603,(R Z7129 u74 74),(R u86 Z285 86)⟩,⟨(R u90 Z1318 90),Z4624,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2156,Z5691,Z2156,Z2156⟩,⟨(R Z2907 u88 88),Z6534,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z551 79),Z3767,(R Z7256 u82 82),(R u79 Z551 79)⟩,⟨Z1504,Z4838,Z1504,Z1504⟩,⟨Z2359,Z5865,Z2359,Z2359⟩,⟨(R u44 Z3074 44),(R Z6713 u74 74),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u79 Z748 79),Z4034,(R Z7531 u88 88),(R u79 Z748 79)⟩,⟨(R u100 Z1752 100),Z5165,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2537 113),Z6094,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3222,Z6879,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3415,(R (R Z7050 u74 74) u82 82),(R u65 Z129 65)⟩,⟨(R u86 Z1111 86),Z4428,Z7739,(R u86 Z1111 86)⟩,⟨(R u104 Z2066 104),(R Z5303 u20 20),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2764,Z6258,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z344 79),Z3644,(R Z7162 u74 74),(R u79 Z344 79)⟩,⟨Z1364,Z4672,Z1364,Z1364⟩,⟨(R u44 Z2198 44),Z5746,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2956 113),Z6562,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3829,(R Z7309 u88 88),(R u15 Z634 15)⟩,⟨(R u90 Z1538 90),Z4880,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2380,Z5968,Z2380,Z2380⟩,⟨Z3115,(R (R Z6750 u82 82) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4156 u102 102),(R Z7564 u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,Z5187,Z1808,Z1808⟩,⟨(R u113 Z2570 113),(R Z6118 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3249 127),(R Z6907 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3270 63),Z6962,(R u65 Z22 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4206 u20 20),Z7620,(R (R Z888 u20 20) u26 26)⟩,⟨Z1892,(R Z5244 u20 20),Z1892,Z1892⟩,⟨Z2645,(R Z6158 u74 74),Z2645,Z2645⟩⟩,⟨⟨(R u100 Z186 100),Z3500,(R (R Z7089 u74 74) u88 88),(R u100 Z186 100)⟩,⟨Z1168,Z4508,Z7793,Z1168⟩,⟨Z2119,(R Z5475 u102 102),Z2119,Z2119⟩,⟨(R u127 Z2834 127),(R Z6362 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3703,(R (R Z7212 u82 82) u88 88),(R u1 Z408 1)⟩,⟨(R u76 Z1428 76),Z4726,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2304,(R Z5811 u102 102),Z2304,Z2304⟩,⟨(R u90 Z3004 90),Z6619,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z691,Z3880,Z7445,Z691⟩,⟨Z1623,(R Z5068 u20 20),Z1623,Z1623⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6023,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3164 127),Z6809,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,Z6995,(R u1 Z39 1)⟩,⟨Z964,(R Z4240 u20 20),Z7677,Z964⟩,⟨Z1933,(R Z5265 u20 20),Z1933,Z1933⟩,⟨(R u100 Z2685 100),(R Z6190 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z244,Z3557,(R Z7114 u74 74),Z244⟩,⟨Z1254,Z4552,Z1254,Z1254⟩,⟨Z2144,Z5637,Z2144,Z2144⟩,⟨Z2881,Z6416,Z2881,Z2881⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3746,(R Z7238 u82 82),(R (R Z483 u12 12) u26 26)⟩,⟨Z1471,(R Z4777 u20 20),Z1471,Z1471⟩,⟨Z2347,Z5844,Z2347,Z2347⟩,⟨(R u63 Z3037 63),Z6695,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4006,(R Z7516 u88 88),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5136,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),Z6063,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3209,Z6836,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,Z7034,(R u1 Z100 1)⟩,⟨(R Z1044 u22 22),Z4344,Z7709,(R Z1044 u22 22)⟩,⟨(R u104 Z2004 104),(R Z5290 u20 20),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2731 113),(R Z6222 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z300,Z3616,(R Z7135 u74 74),Z300⟩,⟨(R u90 (R Z1336 u82 82) 90),Z4636,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2179,(R Z5718 u102 102),Z2179,Z2179⟩,⟨(R u49 Z2920 49),Z6539,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z599 76),Z3793,(R Z7270 u82 82),(R u76 Z599 76)⟩,⟨(R (R Z1525 u22 22) u26 26),Z4852,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2363,Z5879,Z2363,Z2363⟩,⟨(R u44 Z3085 44),Z6720,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z752 79),Z4044,(R Z7537 u88 88),(R u79 Z752 79)⟩,⟨Z1765,Z5169,Z1765,Z1765⟩,⟨(R u49 Z2542 49),Z6099,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3226,Z6883,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3451,(R Z7056 u74 74),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4446,Z7745,(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u104 Z2076 104),(R Z5307 u20 20),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2776 u22 22),Z6278,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z354,Z3651,(R Z7172 u74 74),Z354⟩,⟨Z1375,Z4688,Z1375,Z1375⟩,⟨(R Z2237 u108 108),Z5750,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2966,Z6567,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z648 79),Z3842,Z7321,(R u79 Z648 79)⟩,⟨Z1542,Z4890,Z1542,Z1542⟩,⟨Z2387,Z5980,Z2387,Z2387⟩,⟨(R Z3121 u108 108),(R Z6754 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4168,Z7578,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5209 u20 20),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2593 u82 82),(R Z6123 u74 74),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3253 127),(R Z6914 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3258 127),(R Z6948 u88 88),(R u1 Z5 1)⟩,⟨Z811,Z4176,Z7595,Z811⟩,⟨(R u100 Z1860 100),(R Z5215 u20 20),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2609 49),(R Z6132 u74 74),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3462,(R Z7067 u74 74),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1129,Z4470,Z7757,Z1129⟩,⟨Z2096,(R Z5312 u20 20),Z2096,Z2096⟩,⟨(R u86 Z2788 86),Z6311,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z374,Z3670,(R (R Z7188 u82 82) u88 88),Z374⟩,⟨Z1390,Z4700,Z1390,Z1390⟩,⟨(R u44 Z2245 44),(R Z5792 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z2989 u26 26),Z6580,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z660 79),Z3860,Z7360,(R u79 Z660 79)⟩,⟨Z1553,Z4900,Z1553,Z1553⟩,⟨Z2397,Z5995,Z2397,Z2397⟩,⟨(R u63 Z3127 63),(R Z6795 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3291 127),Z6980,(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z4212 u20 20),Z7632,(R Z938 u20 20)⟩,⟨Z1911,(R Z5252 u20 20),Z1911,Z1911⟩,⟨(R Z2669 u20 20),(R Z6164 u74 74),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z211 1),Z3519,(R Z7095 u74 74),(R u1 Z211 1)⟩,⟨(R Z1180 u88 88),Z4524,Z7812,(R Z1180 u88 88)⟩,⟨Z2133,Z5491,Z2133,Z2133⟩,⟨(R u127 Z2847 127),(R Z6372 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z429,Z3727,(R Z7219 u82 82),Z429⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z4759 u102 102),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2318,Z5820,Z2318,Z2318⟩,⟨(R u90 Z3009 90),Z6626,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z705,(R Z3907 u20 20),(R Z7495 u88 88),Z705⟩,⟨Z1630,Z5090,Z1630,Z1630⟩,⟨(R u104 Z2495 104),(R Z6032 u74 74),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3182,Z6817,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,Z7001,(R u1 Z44 1)⟩,⟨Z1004,(R Z4246 u20 20),Z7689,Z1004⟩,⟨Z1944,(R (R Z5279 u20 20) u102 102),Z1944,Z1944⟩,⟨Z2691,(R Z6199 u82 82),Z2691,Z2691⟩⟩,⟨⟨Z262,Z3579,(R Z7119 u74 74),Z262⟩,⟨(R u90 Z1264 90),(R Z4606 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2149 44),Z5658,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2886,Z6454,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z525 15),Z3759,(R Z7245 u82 82),(R u15 Z525 15)⟩,⟨Z1494,(R Z4782 u20 20),Z1494,Z1494⟩,⟨Z2352,Z5851,Z2352,Z2352⟩,⟨(R u127 Z3056 127),Z6703,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4020,(R Z7522 u88 88),(R u15 Z741 15)⟩,⟨Z1712,Z5147,Z1712,Z1712⟩,⟨(R u113 Z2530 113),Z6072,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3214,Z6845,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,(R (R Z7041 u74 74) u82 82),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),Z4356,Z7722,(R u86 Z1052 86)⟩,⟨(R u104 Z2013 104),(R Z5296 u20 20),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2743 113),(R Z6231 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3632,(R Z7148 u74 74),(R u15 Z320 15)⟩,⟨Z1343,Z4648,Z1343,Z1343⟩,⟨(R Z2187 u74 74),(R Z5724 u102 102),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2940 113),Z6554,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z3811,(R Z7288 u82 82),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z4869 u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2368,Z5955,Z2368,Z2368⟩,⟨Z3093,(R Z6735 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z758,Z4130,(R Z7545 u88 88),Z758⟩,⟨(R Z1789 u36 36),Z5175,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2547 49),(R Z6108 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3234 63),(R Z6891 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3263 127),(R Z6953 u88 88),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4186,Z7601,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,(R Z5220 u20 20),Z1873,Z1873⟩,⟨(R u113 Z2623 113),(R Z6139 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3488,(R Z7079 u74 74),(R u100 Z177 100)⟩,⟨Z1136,(R Z4480 u102 102),Z7765,Z1136⟩,⟨Z2107,Z5453,Z2107,Z2107⟩,⟨(R Z2800 u102 102),Z6336,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z378 u40 40),Z3680,(R (R Z7203 u82 82) u88 88),(R Z378 u40 40)⟩,⟨Z1401,Z4710,Z1401,Z1401⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R Z5801 u102 102),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨Z2994,Z6592,Z2994,Z2994⟩⟩,⟨⟨Z678,Z3868,(R Z7400 u88 88),Z678⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5060 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2401,Z6007,Z2401,Z2401⟩,⟨(R u63 Z3140 63),(R Z6800 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3295 127),Z6986,(R u65 Z31 65)⟩,⟨Z948,(R (R Z4220 u20 20) u102 102),Z7646,Z948⟩,⟨(R Z1920 u102 102),(R Z5257 u20 20),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6172 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3542,(R Z7101 u74 74),(R u65 Z226 65)⟩,⟨Z1192,Z4536,Z7839,Z1192⟩,⟨(R u44 Z2137 44),Z5498,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2855,(R Z6388 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),Z3733,(R Z7226 u82 82),(R u65 Z450 65)⟩,⟨(R u76 Z1440 76),Z4767,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2328,Z5828,Z2328,Z2328⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨Z717,Z3980,(R Z7502 u88 88),Z717⟩,⟨Z1655,Z5099,Z1655,Z1655⟩,⟨(R u49 Z2511 49),Z6038,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3195,Z6825,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3335,Z7012,(R u65 Z68 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4251 u20 20),Z7695,(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1950 u40 40),(R (R Z5283 u20 20) u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2700,(R Z6204 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R Z272 u22 22),Z3595,(R Z7125 u74 74),(R Z272 u22 22)⟩,⟨(R u90 Z1271 90),(R Z4616 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2153,Z5662,Z2153,Z2153⟩,⟨(R u104 Z2897 104),Z6499,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3763,(R Z7253 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1499,Z4807,Z1499,Z1499⟩,⟨Z2356,Z5857,Z2356,Z2356⟩,⟨(R u127 Z3063 127),Z6708,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4028,(R Z7528 u88 88),(R u79 Z745 79)⟩,⟨(R Z1735 u36 36),(R Z5161 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2534 113),Z6090,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3219,Z6871,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,(R (R Z7045 u74 74) u82 82),(R u65 Z126 65)⟩,⟨Z1064,Z4366,Z7731,Z1064⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5300 u20 20),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2753,Z6250,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z340 79),Z3639,(R Z7159 u74 74),(R u79 Z340 79)⟩,⟨Z1356,Z4662,Z1356,Z1356⟩,⟨(R u44 Z2192 44),Z5737,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u113 Z2952 113),Z6558,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3823,(R Z7292 u82 82),(R u15 Z621 15)⟩,⟨(R u86 Z1535 86),Z4876,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2375,(R Z5962 u82 82),Z2375,Z2375⟩,⟨Z3108,(R Z6742 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z766 15),Z4146,(R Z7561 u88 88),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),Z5182,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2551 49),(R (R Z6115 u74 74) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3244 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3267 63),(R Z6958 u88 88),(R u65 Z19 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4195 u20 20),Z7609,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1880,(R (R Z5238 u20 20) u102 102),Z1880,Z1880⟩,⟨(R u113 Z2634 113),(R Z6148 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3495,(R (R Z7085 u74 74) u88 88),(R u100 Z183 100)⟩,⟨Z1153,Z4498,Z7773,Z1153⟩,⟨Z2112,Z5460,Z2112,Z2112⟩,⟨(R u63 Z2820 63),(R Z6354 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u104 Z394 104),Z3688,(R (R Z7207 u82 82) u88 88),(R u104 Z394 104)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z4720,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2295,(R Z5807 u102 102),Z2295,Z2295⟩,⟨(R u90 Z3001 90),Z6614,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z688,Z3877,Z7440,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5065 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6016,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3154 127),(R Z6805 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3299 127),Z6991,(R u1 Z36 1)⟩,⟨Z960,(R Z4232 u20 20),Z7651,Z960⟩,⟨Z1930,(R Z5262 u20 20),Z1930,Z1930⟩,⟨Z2682,(R Z6182 u82 82),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z237 65),Z3550,(R Z7109 u74 74),(R u65 Z237 65)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4544,Z7850,(R (R Z1205 u20 20) u22 22)⟩,⟨Z2141,Z5601,Z2141,Z2141⟩,⟨Z2870,(R Z6399 u88 88),Z2870,Z2870⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3741,(R Z7235 u82 82),(R (R Z480 u12 12) u26 26)⟩,⟨Z1464,(R Z4773 u20 20),Z1464,Z1464⟩,⟨Z2343,Z5840,Z2343,Z2343⟩,⟨(R u63 Z3030 63),Z6672,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z721,Z3992,(R Z7512 u88 88),Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5127,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z6050,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3200,Z6829,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,Z7026,(R u1 Z90 1)⟩,⟨Z1023,(R Z4334 u102 102),Z7702,Z1023⟩,⟨(R Z1999 u40 40),(R Z5287 u20 20),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2717 49),(R Z6218 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3613,(R Z7131 u74 74),(R u86 Z287 86)⟩,⟨(R u90 Z1321 90),Z4628,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2167,Z5692,Z2167,Z2167⟩,⟨Z2912,Z6535,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),Z3769,(R Z7262 u82 82),(R u79 Z555 79)⟩,⟨Z1510,Z4842,Z1510,Z1510⟩,⟨Z2360,Z5870,Z2360,Z2360⟩,⟨(R u44 Z3079 44),(R Z6714 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z749 79),Z4036,(R Z7533 u88 88),(R u79 Z749 79)⟩,⟨(R u100 Z1753 100),Z5166,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2538 113),Z6095,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3223,Z6880,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R (R Z7051 u74 74) u82 82),(R u65 Z130 65)⟩,⟨(R u86 Z1112 86),(R Z4434 u102 102),Z7740,(R u86 Z1112 86)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5304 u20 20),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2767,Z6260,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z346 79),Z3645,(R Z7168 u74 74),(R u79 Z346 79)⟩,⟨Z1366,Z4676,Z1366,Z1366⟩,⟨(R u44 Z2199 44),Z5747,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3830,(R Z7310 u88 88),(R u79 Z645 79)⟩,⟨(R u90 Z1539 90),Z4882,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2381,Z5972,Z2381,Z2381⟩,⟨(R Z3118 u108 108),(R Z6751 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z786 79),Z4158,(R Z7565 u88 88),(R u79 Z786 79)⟩,⟨Z1817,Z5188,Z1817,Z1817⟩,⟨(R u113 Z2572 113),(R Z6119 u74 74),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3250 127),(R Z6908 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3271 63),Z6965,(R u65 Z23 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4208 u20 20),Z7622,(R (R Z889 u22 22) u26 26)⟩,⟨Z1893,(R Z5246 u20 20),Z1893,Z1893⟩,⟨Z2647,(R Z6159 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3501,(R (R Z7091 u74 74) u88 88),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1171,Z4512,Z7795,Z1171⟩,⟨Z2122,(R Z5477 u102 102),Z2122,Z2122⟩,⟨(R u127 Z2837 127),(R Z6364 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3704,(R (R Z7213 u82 82) u88 88),(R u1 Z411 1)⟩,⟨(R u76 Z1430 76),Z4732,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2312,(R Z5812 u102 102),Z2312,Z2312⟩,⟨Z3005,Z6620,Z3005,Z3005⟩⟩,⟨⟨Z692,Z3881,Z7450,Z692⟩,⟨Z1624,(R Z5069 u20 20),Z1624,Z1624⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6027,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3165 127),Z6810,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3318,Z6997,(R u1 Z40 1)⟩,⟨Z965,(R Z4241 u20 20),Z7684,Z965⟩,⟨Z1934,(R Z5266 u20 20),Z1934,Z1934⟩,⟨Z2686,(R Z6194 u82 82),Z2686,Z2686⟩⟩,⟨⟨Z247,Z3560,(R Z7115 u74 74),Z247⟩,⟨(R Z1256 u26 26),(R Z4592 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2145,(R Z5654 u102 102),Z2145,Z2145⟩,⟨(R Z2882 u40 40),Z6428,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R Z484 u26 26),Z3747,(R Z7239 u82 82),(R Z484 u26 26)⟩,⟨Z1473,(R Z4778 u20 20),Z1473,Z1473⟩,⟨Z2348,Z5845,Z2348,Z2348⟩,⟨(R u127 Z3045 127),Z6696,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4008,(R Z7518 u88 88),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5139 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),Z6064,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3210,Z6837,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,Z7036,(R u1 Z101 1)⟩,⟨(R Z1045 u22 22),Z4348,Z7710,(R Z1045 u22 22)⟩,⟨(R u104 Z2006 104),(R Z5291 u20 20),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2732 113),(R Z6223 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3617,(R Z7136 u74 74),(R u15 Z305 15)⟩,⟨(R u90 (R (R Z1338 u74 74) u82 82) 90),Z4638,(R u90 (R (R Z1338 u74 74) u82 82) 90),(R u90 (R (R Z1338 u74 74) u82 82) 90)⟩,⟨(R Z2183 u108 108),(R Z5719 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2921 49),Z6540,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z608 76),Z3794,(R Z7271 u82 82),(R u76 Z608 76)⟩,⟨(R (R Z1526 u22 22) u26 26),Z4853,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2364,(R Z5882 u74 74),Z2364,Z2364⟩,⟨Z3086,Z6721,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z753 79),Z4046,(R Z7538 u88 88),(R u79 Z753 79)⟩,⟨Z1782,Z5171,Z1782,Z1782⟩,⟨(R u49 Z2543 49),(R (R Z6102 u74 74) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3227,(R (R Z6884 u74 74) u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3452,(R Z7058 u74 74),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4454,Z7746,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5308 u20 20),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2777 u22 22),Z6280,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z359,Z3661,(R (R Z7174 u82 82) u88 88),Z359⟩,⟨Z1376,Z4692,Z1376,Z1376⟩,⟨(R Z2238 u108 108),Z5752,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2971,Z6568,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z656 79),Z3843,Z7331,(R u79 Z656 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z4891,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2390,Z5987,Z2390,Z2390⟩,⟨(R Z3122 u108 108),(R Z6761 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4170,Z7584,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5210 u20 20),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2594,(R Z6126 u74 74),Z2594,Z2594⟩,⟨(R u127 Z3254 127),(R Z6915 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3259 127),(R Z6949 u88 88),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4178,Z7596,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5216 u20 20),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2610 49),(R Z6135 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3464,(R (R Z7068 u74 74) u88 88),(R u76 Z172 76)⟩,⟨Z1130,Z4471,Z7758,Z1130⟩,⟨Z2099,Z5436,Z2099,Z2099⟩,⟨(R u86 Z2792 86),Z6312,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z375 u40 40),Z3671,(R Z7194 u82 82),(R Z375 u40 40)⟩,⟨Z1392,Z4704,Z1392,Z1392⟩,⟨(R u44 Z2248 44),(R Z5797 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z2990 u26 26),Z6587,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z669,Z3861,Z7361,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4901,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2398 u102 102),Z5996,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3128 63),(R Z6796 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3292 127),Z6982,(R u65 Z28 65)⟩,⟨(R Z939 u20 20),(R (R Z4217 u20 20) u102 102),Z7633,(R Z939 u20 20)⟩,⟨Z1917,(R Z5254 u20 20),Z1917,Z1917⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6166 u74 74),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3521,(R Z7097 u74 74),(R u1 Z213 1)⟩,⟨Z1181,Z4528,Z7813,Z1181⟩,⟨Z2134,Z5493,Z2134,Z2134⟩,⟨(R u127 Z2849 127),(R Z6378 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3729,(R Z7221 u82 82),(R u65 Z446 65)⟩,⟨(R u90 Z1435 90),Z4761,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2319,Z5823,Z2319,Z2319⟩,⟨(R u90 Z3010 90),Z6627,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z706,Z3930,(R Z7497 u88 88),Z706⟩,⟨Z1631,Z5091,Z1631,Z1631⟩,⟨(R Z2503 u108 108),(R Z6034 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3185,Z6819,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,Z7006,(R u1 Z45 1)⟩,⟨Z1005,(R Z4248 u20 20),Z7691,Z1005⟩,⟨(R Z1945 u40 40),(R (R Z5280 u20 20) u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u100 Z2692 100),(R Z6200 u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R Z268 u22 22),Z3585,(R Z7120 u74 74),(R Z268 u22 22)⟩,⟨(R u90 Z1265 90),(R Z4608 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2150 44),Z5659,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u104 Z2888 104),Z6482,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3760,(R Z7246 u82 82),(R u15 Z531 15)⟩,⟨Z1495,(R Z4783 u20 20),Z1495,Z1495⟩,⟨Z2353,Z5852,Z2353,Z2353⟩,⟨(R u127 Z3057 127),Z6704,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4022,(R Z7523 u88 88),(R u79 Z742 79)⟩,⟨Z1729,(R Z5157 u102 102),Z1729,Z1729⟩,⟨(R u113 Z2531 113),Z6080,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3215,Z6847,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,(R (R Z7042 u74 74) u82 82),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),Z4358,Z7727,(R u86 Z1053 86)⟩,⟨Z2029,(R Z5297 u20 20),Z2029,Z2029⟩,⟨(R u113 Z2744 113),(R Z6232 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3633,(R Z7149 u74 74),(R u79 Z328 79)⟩,⟨Z1344,Z4652,Z1344,Z1344⟩,⟨(R (R Z2188 u74 74) u108 108),Z5734,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u113 Z2943 113),Z6555,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3813,(R Z7289 u82 82),(R (R u76 Z616 76) u108 108)⟩,⟨(R u90 Z1532 90),(R Z4870 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2369,Z5956,Z2369,Z2369⟩,⟨Z3099,(R Z6736 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z760 15),Z4138,(R Z7553 u88 88),(R u15 Z760 15)⟩,⟨Z1791,Z5176,Z1791,Z1791⟩,⟨(R u49 Z2548 49),(R Z6110 u74 74),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3235 63),(R Z6893 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3264,(R Z6955 u88 88),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4188,Z7602,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1874,(R Z5221 u20 20),Z1874,Z1874⟩,⟨(R u113 Z2624 113),(R Z6140 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3489,(R Z7080 u74 74),(R u76 Z178 76)⟩,⟨Z1141,Z4488,Z7766,Z1141⟩,⟨Z2108,(R Z5455 u102 102),Z2108,Z2108⟩,⟨Z2806,Z6338,Z2806,Z2806⟩⟩,⟨⟨(R Z379 u40 40),Z3682,(R (R Z7204 u82 82) u88 88),(R Z379 u40 40)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),Z4712,(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z5802 u102 102),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u90 Z2995 90),Z6595,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z680,Z3873,Z7412,Z680⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5061 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6008,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3151 127),(R Z6802 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3296 127),Z6988,(R u65 Z32 65)⟩,⟨Z949,(R Z4225 u20 20),Z7648,Z949⟩,⟨(R Z1922 u102 102),(R (R Z5259 u20 20) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2678,(R Z6174 u82 82),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3543,(R Z7103 u74 74),(R u65 Z227 65)⟩,⟨Z1202,Z4538,Z7841,Z1202⟩,⟨(R u44 Z2138 44),Z5503,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2859,(R Z6390 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z452 65),Z3735,(R Z7227 u82 82),(R u65 Z452 65)⟩,⟨Z1447,(R Z4769 u20 20),Z1447,Z1447⟩,⟨Z2329,Z5829,Z2329,Z2329⟩,⟨(R u63 Z3019 63),Z6667,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z718 u74 74),(R Z3982 u20 20),(R Z7503 u88 88),(R Z718 u74 74)⟩,⟨(R Z1656 u88 88),Z5101,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2512 49),Z6040,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3196,Z6826,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3341,Z7014,(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4322,Z7696,(R (R Z1019 u82 82) u88 88)⟩,⟨Z1977,(R (R Z5284 u20 20) u102 102),Z1977,Z1977⟩,⟨(R u49 Z2706 49),(R Z6210 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3598,(R Z7126 u74 74),(R u86 Z276 86)⟩,⟨Z1287,(R Z4618 u102 102),Z1287,Z1287⟩,⟨Z2154,(R Z5676 u102 102),Z2154,Z2154⟩,⟨(R u104 Z2899 104),Z6510,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3764,(R Z7254 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1500,Z4809,Z1500,Z1500⟩,⟨Z2357,Z5859,Z2357,Z2357⟩,⟨Z3068,Z6710,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z746 79),Z4030,(R Z7529 u88 88),(R u79 Z746 79)⟩,⟨(R Z1736 u36 36),(R Z5163 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2535 113),Z6091,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3220,Z6873,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3403,(R (R Z7047 u74 74) u82 82),(R u65 Z127 65)⟩,⟨Z1075,Z4422,Z7733,Z1075⟩,⟨(R u104 Z2064 104),(R Z5301 u20 20),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2755,Z6254,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z341 79),Z3641,(R Z7160 u74 74),(R u79 Z341 79)⟩,⟨Z1357,Z4664,Z1357,Z1357⟩,⟨(R u44 Z2193 44),Z5739,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u113 Z2953 113),Z6559,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3826,Z7297,(R u15 Z622 15)⟩,⟨Z1536,Z4877,Z1536,Z1536⟩,⟨Z2377,(R Z5963 u82 82),Z2377,Z2377⟩,⟨Z3110,(R Z6745 u74 74),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z767 15),Z4148,(R Z7562 u88 88),(R u15 Z767 15)⟩,⟨(R u100 Z1799 100),Z5183,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2568 113),(R (R Z6116 u74 74) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3247 63),(R Z6904 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3268 63),Z6960,(R u65 Z20 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4196 u20 20),Z7611,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1885,(R Z5240 u20 20),Z1885,Z1885⟩,⟨(R u113 Z2635 113),(R Z6155 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3496,(R (R Z7086 u74 74) u88 88),(R u76 Z184 76)⟩,⟨Z1154,Z4500,Z7774,Z1154⟩,⟨Z2115,Z5462,Z2115,Z2115⟩,⟨(R u63 Z2824 63),(R Z6358 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3697,(R (R Z7209 u82 82) u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1424 90),Z4722,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2300,(R Z5809 u102 102),Z2300,Z2300⟩,⟨Z3002,Z6615,Z3002,Z3002⟩⟩,⟨⟨Z689,Z3878,Z7443,Z689⟩,⟨Z1606,(R Z5066 u20 20),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6017,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3162 127),Z6807,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3300 127),Z6992,(R u1 Z37 1)⟩,⟨Z961,(R Z4234 u20 20),Z7652,Z961⟩,⟨Z1931,(R Z5263 u20 20),Z1931,Z1931⟩,⟨(R u100 Z2683 100),(R Z6184 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3553,(R Z7110 u74 74),(R u65 Z238 65)⟩,⟨Z1235,Z4548,Z7851,Z1235⟩,⟨Z2142,Z5607,Z2142,Z2142⟩,⟨Z2872,Z6410,Z2872,Z2872⟩⟩,⟨⟨(R Z481 u12 12),Z3742,(R Z7236 u82 82),(R Z481 u12 12)⟩,⟨Z1465,(R (R Z4775 u20 20) u102 102),Z1465,Z1465⟩,⟨Z2344,Z5842,Z2344,Z2344⟩,⟨(R u63 Z3031 63),Z6691,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z722 u74 74),Z3998,(R Z7513 u88 88),(R Z722 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5131,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2522 49),Z6054,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3201,Z6830,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,Z7031,(R u1 Z91 1)⟩,⟨Z1037,(R Z4336 u102 102),Z7706,Z1037⟩,⟨(R Z2001 u40 40),(R Z5288 u20 20),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2719 49),(R Z6219 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3614,(R Z7133 u74 74),(R u86 Z290 86)⟩,⟨(R u90 Z1327 90),Z4632,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2168,Z5704,Z2168,Z2168⟩,⟨(R u49 Z2914 49),Z6536,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3773,(R Z7268 u82 82),(R u79 Z556 79)⟩,⟨Z1516,Z4848,Z1516,Z1516⟩,⟨Z2361,Z5871,Z2361,Z2361⟩,⟨Z3082,(R Z6717 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z750 79),Z4038,(R Z7535 u88 88),(R u79 Z750 79)⟩,⟨(R u100 Z1754 100),Z5167,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2540 113),Z6096,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3224,Z6881,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z139,Z3418,(R (R Z7052 u74 74) u82 82),Z139⟩,⟨(R u86 Z1122 86),(R Z4436 u102 102),Z7742,(R u86 Z1122 86)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5305 u20 20),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2774,Z6270,Z2774,Z2774⟩⟩,⟨⟨Z349,Z3647,(R Z7169 u74 74),Z349⟩,⟨Z1369,Z4680,Z1369,Z1369⟩,⟨Z2230,Z5748,Z2230,Z2230⟩,⟨Z2961,Z6564,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z646 79),Z3831,(R Z7311 u88 88),(R u79 Z646 79)⟩,⟨(R u86 Z1540 86),Z4885,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2384,(R Z5975 u88 88),Z2384,Z2384⟩,⟨Z3119,(R Z6752 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z787 79),Z4160,(R Z7566 u88 88),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5189,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2573 113),(R Z6120 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3251 127),(R Z6909 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3272 63),Z6970,(R u65 Z24 65)⟩,⟨Z917,(R Z4209 u20 20),Z7627,Z917⟩,⟨Z1894,(R Z5247 u20 20),Z1894,Z1894⟩,⟨Z2652,(R Z6160 u74 74),Z2652,Z2652⟩⟩,⟨⟨Z194,Z3505,(R (R Z7092 u74 74) u88 88),Z194⟩,⟨(R Z1176 u88 88),(R Z4518 u102 102),Z7805,(R Z1176 u88 88)⟩,⟨Z2128,(R Z5478 u102 102),Z2128,Z2128⟩,⟨(R u127 Z2840 127),(R Z6366 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3706,(R (R Z7214 u82 82) u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1431 90),(R Z4751 u20 20),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2313,(R Z5813 u102 102),Z2313,Z2313⟩,⟨(R u90 Z3006 90),Z6622,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z693,Z3882,Z7451,Z693⟩,⟨Z1627,(R Z5070 u20 20),Z1627,Z1627⟩,⟨Z2454,Z6028,Z2454,Z2454⟩,⟨(R u127 Z3166 127),Z6812,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,Z6998,(R u1 Z41 1)⟩,⟨Z966,(R Z4242 u20 20),Z7685,Z966⟩,⟨Z1941,(R Z5267 u20 20),Z1941,Z1941⟩,⟨(R u100 Z2687 100),(R Z6195 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z249,Z3561,(R Z7116 u74 74),Z249⟩,⟨(R Z1259 u26 26),(R Z4596 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2146,Z5655,Z2146,Z2146⟩,⟨(R Z2883 u40 40),Z6436,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3749,(R Z7240 u82 82),(R (R Z485 u12 12) u26 26)⟩,⟨Z1490,(R Z4779 u20 20),Z1490,Z1490⟩,⟨Z2349,Z5847,Z2349,Z2349⟩,⟨(R u127 Z3049 127),Z6699,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4014 u102 102),(R Z7519 u88 88),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5141,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),Z6067,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3211,Z6838,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,(R (R Z7037 u74 74) u82 82),(R u1 Z102 1)⟩,⟨(R Z1046 u22 22),Z4350,Z7711,(R Z1046 u22 22)⟩,⟨(R u104 Z2007 104),(R Z5292 u20 20),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2733 113),(R Z6226 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3618,(R Z7142 u74 74),(R u15 Z308 15)⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),Z4640,(R u90 (R (R Z1339 u74 74) u82 82) 90),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5721 u102 102),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u49 Z2927 49),Z6546,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z3799,(R Z7280 u82 82),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u90 Z1527 90),Z4855,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2365,Z5915,Z2365,Z2365⟩,⟨(R u44 Z3087 44),Z6728,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z754 79),Z4048,(R Z7542 u88 88),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),Z5172,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2544 49),(R (R Z6103 u74 74) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3228,(R (R Z6887 u74 74) u88 88),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3456,(R Z7060 u74 74),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4458,Z7747,(R (R u86 Z1126 86) u88 88)⟩,⟨Z2083,(R Z5309 u20 20),Z2083,Z2083⟩,⟨(R Z2778 u22 22),Z6290,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z364,Z3663,(R Z7177 u82 82),Z364⟩,⟨Z1382,Z4694,Z1382,Z1382⟩,⟨(R Z2240 u108 108),(R Z5789 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2977,Z6571,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z657 79),Z3847,Z7349,(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z4894,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2393,Z5990,Z2393,Z2393⟩,⟨(R Z3123 u108 108),(R Z6779 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4172,Z7588,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u100 Z1854 100),(R Z5211 u20 20),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2597 49),(R Z6128 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3255 127),(R Z6916 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35290 ok35290)
