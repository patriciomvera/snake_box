import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s27665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927831143100301328) (lf 1062958370958917670) (lf 57349)) (node (lf 7181033515) (lf 95663149137944) (lf 7181033515) (lf 7181033515)) (node (lf 9076798001593970114710) (lf 14967046152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 2550431752) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10403029131) (lf 107214061174830) (lf 9002902928456405270596) (lf 10403029131)) (node (lf 94905178124558541550600218) (lf 8265042150715703230492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 945837291984273428) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 76968364376076) (lf 3260675) (lf 3260675))) (node (node (lf 7748434236364146507923) (lf 138549404860480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217821732469624815622) (lf 900822185693216826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 1004418177033715754) (lf 1925227) (lf 1925227)) (node (lf 3473719) (lf 1098955282677825548) (lf 3473719) (lf 3473719))) (node (node (lf 103914654638221) (lf 837748699420622864) (lf 103914654638221) (lf 103914654638221)) (node (lf 1843407) (lf 981897974504915022) (lf 1843407) (lf 1843407)) (node (lf 16577880243) (lf 1004423676739420234) (lf 16577880243) (lf 16577880243)) (node (lf 3539297) (lf 891806189405683748) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1138823) (lf 1134986279256350736) (lf 972885283060613162) (lf 1138823)) (node (lf 7315365925) (lf 119852807749656) (lf 7315365925) (lf 7315365925)) (node (lf 67626072694811) (lf 860285394758287372) (lf 67626072694811) (lf 67626072694811)) (node (lf 9335178535360133824700) (lf 1062942977795899400) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 702640716170477700) (lf 113262784528438) (lf 1062957271447568452) (lf 702640716170477700)) (node (lf 4094124061) (lf 9298140883638609985564) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 105014769303588) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 882782497342275596) (lf 3408145) (lf 3408145))) (node (node (lf 3691175955) (lf 109959216431171) (lf 3691175955) (lf 3691175955)) (node (lf 57729259970569) (lf 1080973869248479296) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930667) (lf 1098983324385181746) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 7231889370199221420052) (lf 3178821) (lf 3178821))) (node (node (lf 778273) (lf 9297942718657935556624) (lf 778273) (lf 778273)) (node (lf 50033618231379) (lf 1135024762163740756) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549861) (lf 120960776134748) (lf 16980549861) (lf 16980549861)) (node (lf 3408241) (lf 118759872757796) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630618117) (lf 123158389325848) (lf 882803390479368242) (lf 4630618117)) (node (lf 1433745) (lf 113257751363608) (lf 1433745) (lf 1433745)) (node (lf 53332555816989) (lf 122610043158540) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 1062957271447273480) (lf 2105583) (lf 2105583))) (node (node (lf 7600842263877932630150) (lf 107214866645050) (lf 9003002010946742485066) (lf 7600842263877932630150)) (node (lf 516143) (lf 1080959575597416494) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 14496292900) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 6936777489418304241676) (lf 3522845) (lf 3522845))) (node (node (lf 6107127827) (lf 1135020368882270286) (lf 6107127827) (lf 6107127827)) (node (lf 15772377291) (lf 1135024762163740736) (lf 15772377291) (lf 15772377291)) (node (lf 7449960495) (lf 1004413780731969604) (lf 7449960495) (lf 7449960495)) (node (lf 3260747) (lf 8117459186528457113620) (lf 3260747) (lf 3260747))) (node (node (lf 1826971) (lf 1134986279256588304) (lf 1826971) (lf 1826971)) (node (lf 8929206034056095482002) (lf 1135026961187274842) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756623464) (lf 1098999263142838335) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 3187075) (lf 1062958370958917668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 927831143905607708) (lf 972888582803505212) (lf 13355901063)) (node (lf 16443220147) (lf 837755298235498524) (lf 16443220147) (lf 16443220147)) (node (lf 14832853149) (lf 860280997248581652) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 120953259130888) (lf 8658067521) (lf 8658067521))) (node (node (lf 1812111379) (lf 113254932701248) (lf 129756868477032) (lf 1812111379)) (node (lf 1728707) (lf 1135017065582231606) (lf 1728707) (lf 1728707)) (node (lf 134156258156740) (lf 107764957872166) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326247) (lf 7748524300655548481548) (lf 3326247) (lf 3326247))) (node (node (lf 51129237020685) (lf 1080983770423492698) (lf 51129237020685) (lf 51129237020685)) (node (lf 14832672909) (lf 1008916274136907848) (lf 14832672909) (lf 14832672909)) (node (lf 1657395039200723052) (lf 1098986069003329604) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3424599) (lf 9003074038853966594068) (lf 3424599) (lf 3424599))) (node (node (lf 10805813393) (lf 9298140877041540218896) (lf 10805813393) (lf 10805813393)) (node (lf 12618104422856248672326) (lf 76972189384712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846119099) (lf 882782497342062600) (lf 16846119099) (lf 16846119099)) (node (lf 89620667195420) (lf 129749620686884) (lf 89620667195420) (lf 89620667195420))))) (node (node (node (node (lf 548869) (lf 981874338628845584) (lf 1099008059235991590) (lf 548869)) (node (lf 837765199679471754) (lf 109955995058200) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15034163414) (lf 129755190755336) (lf 15034163414) (lf 15034163414)) (node (lf 139105067180221) (lf 108856349065224) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11476885643) (lf 963877534318641198) (lf 972892981386952772) (lf 11476885643)) (node (lf 102816351084699) (lf 927827290783072284) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 990896931314827284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326211) (lf 882782497342259212) (lf 3326211) (lf 3326211))) (node (node (lf 46731190542357) (lf 109962102210632) (lf 46731190542357) (lf 46731190542357)) (node (lf 118210990497927) (lf 9298059835337991585850) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960523) (lf 105014769811498) (lf 7449960523) (lf 7449960523)) (node (lf 3440955) (lf 846758097832935444) (lf 3440955) (lf 3440955))) (node (node (lf 121506572181645) (lf 79170474541072) (lf 121506572181645) (lf 121506572181645)) (node (lf 16175079631) (lf 1135020364117213262) (lf 16175079631) (lf 16175079631)) (node (lf 9224480056519836713138) (lf 1062972121162809418) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260771) (lf 990885382684229668) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1335435) (lf 107212852920344) (lf 8707755008982864412714) (lf 1335435)) (node (lf 1351139265865924620) (lf 138546787123224) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 104576584825608357357895706) (lf 882810539720867852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 882808885621522440) (lf 1056879) (lf 1056879))) (node (node (lf 3154255887) (lf 123156241842230) (lf 990910678565617734) (lf 3154255887)) (node (lf 8389140541) (lf 1134992876326813724) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 107764957872164) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 1062926485121449996) (lf 3522833) (lf 3522833))) (node (node (lf 14429642887) (lf 1135017070347386952) (lf 14429642887) (lf 14429642887)) (node (lf 14564270279) (lf 963883575726948416) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 909832140706365500) (lf 8389501029) (lf 8389501029)) (node (lf 3293509) (lf 972880883537641492) (lf 3293509) (lf 3293509))) (node (node (lf 188431) (lf 1080943082922754064) (lf 188431) (lf 188431)) (node (lf 50033618214931) (lf 1135026961187029076) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147495) (lf 14967046248) (lf 8121147495) (lf 8121147495)) (node (lf 3506545) (lf 1098981670956531748) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10000375941) (lf 138549404860440) (lf 1098976173398753330) (lf 10000375941)) (node (lf 16107552912) (lf 8053751832) (lf 16107552912) (lf 16107552912)) (node (lf 68725987057749) (lf 105012756545548) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 1062958370958917640) (lf 2056431) (lf 2056431))) (node (node (lf 10035172900632860393480) (lf 1008913531397734458) (lf 990910679370924114) (lf 10035172900632860393480)) (node (lf 1441222253865320508) (lf 1135002771931463726) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7852597349) (lf 122610311200804) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 7231970430594467725324) (lf 3473695) (lf 3473695))) (node (node (lf 10537361547) (lf 119859854393428) (lf 10537361547) (lf 10537361547)) (node (lf 1663173) (lf 123153356161088) (lf 1663173) (lf 1663173)) (node (lf 16175194347) (lf 118760409694271) (lf 16175194347) (lf 16175194347)) (node (lf 3440975) (lf 8117513229723985657876) (lf 3440975) (lf 3440975))) (node (node (lf 8191210140627507527822) (lf 8855337954478412857360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327135158341) (lf 1135039055815180400) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 129755190755432) (lf 8389615707) (lf 8389615707)) (node (lf 3416479) (lf 118761349333028) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133315338245) (lf 981874339434151964) (lf 8707809062073997606972) (lf 40133315338245)) (node (lf 2007189) (lf 9297996768450533867548) (lf 2007189) (lf 2007189)) (node (lf 139103322218653) (lf 1004400583371014164) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969249) (lf 134148204068872) (lf 8657969249) (lf 8657969249))) (node (node (lf 3422773267) (lf 117660831105088) (lf 1098999263142936668) (lf 3422773267)) (node (lf 11953940559313576148996) (lf 8053751862) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 115461539381286) (lf 7047274535) (lf 7047274535)) (node (lf 3506477) (lf 9002902897670079692812) (lf 3506477) (lf 3506477))) (node (node (lf 85837127537679366701088780) (lf 1080987066810892384) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1695823) (lf 8265105225299742343240) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 1004418178912763974) (lf 1974509) (lf 1974509)) (node (lf 3391835) (lf 107756703236132) (lf 3391835) (lf 3391835))) (node (node (lf 303139) (lf 1080943083460100112) (lf 303139) (lf 303139)) (node (lf 135804250415315) (lf 6375637000) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732019293) (lf 1062926485121237000) (lf 68727732019293) (lf 68727732019293)) (node (lf 107212047581200) (lf 882798990016725030) (lf 107212047581200) (lf 107212047581200))))) (node (node (node (node (lf 548875) (lf 1008885487811190800) (lf 7305757423382114566186) (lf 548875)) (node (lf 8633913991695749628042) (lf 102260219002904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1794139) (lf 666609717040283660) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 129749620129800) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1155085) (lf 107214061633582) (lf 9002956971651933814852) (lf 1155085)) (node (lf 9224227824150620029098) (lf 981870486714220572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890961569) (lf 81370840555540) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227913) (lf 118756651335692) (lf 3227913) (lf 3227913))) (node (node (lf 10537312403) (lf 1008916278633300040) (lf 10537312403) (lf 10537312403)) (node (lf 7896134315035445444742) (lf 1080966172667183162) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 860290894866645042) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 990873288056274964) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 1134986279256260624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1974473) (lf 9298140911126400680014) (lf 1974473) (lf 1974473)) (node (lf 68727329415253) (lf 990907379560972370) (lf 68727329415253) (lf 68727329415253)) (node (lf 3211625) (lf 846774590507466788) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7158066364012550996100) (lf 107214866432024) (lf 1062968270724628522) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 981894675969933336) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029675210) (lf 891789698409218060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 990895278289027080) (lf 1007727) (lf 1007727))) (node (node (lf 3154239495) (lf 138549404860470) (lf 990900776652734534) (lf 3154239495)) (node (lf 16980091067) (lf 1080959575597252654) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 111063492804644) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 7231889365801174908940) (lf 3326229) (lf 3326229))) (node (node (lf 10330320810210796666888) (lf 981897981551394894) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 58829979639883) (lf 113257751363648) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 118759873044540) (lf 16980484325) (lf 16980484325)) (node (lf 3227975) (lf 7305793440084505690132) (lf 3227975) (lf 3227975))) (node (node (lf 1319067) (lf 8264979093723850162192) (lf 1319067) (lf 1319067)) (node (lf 102158438002440724053245970) (lf 131949449314388) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 134154915053631) (lf 16577880279) (lf 16577880279)) (node (lf 3309941) (lf 118760409694244) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1105927) (lf 837759151358033948) (lf 7748515319844572790844) (lf 1105927)) (node (lf 11289920815357025861650) (lf 123153356161048) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12839492374438441861204) (lf 1098983321835044876) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023615) (lf 990907372917112840) (lf 2023615) (lf 2023615))) (node (node (lf 1224996691971768328) (lf 107214866939962) (lf 8707854110164899299410) (lf 1224996691971768328)) (node (lf 1597507) (lf 109955995140150) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 129749620613156) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 8707709956493916209164) (lf 3195173) (lf 3195173))) (node (node (lf 14698111123) (lf 131954482479188) (lf 14698111123) (lf 14698111123)) (node (lf 14832722061) (lf 138546787582016) (lf 14832722061) (lf 14832722061)) (node (lf 16040911023) (lf 990899676537126980) (lf 16040911023) (lf 16040911023)) (node (lf 3162451) (lf 990910675210174484) (lf 3162451) (lf 3162451))) (node (node (lf 4362346525) (lf 927820696129224720) (lf 4362346525) (lf 4362346525)) (node (lf 51132995510293) (lf 105015306608690) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255266875) (lf 134148204068959) (lf 8255266875) (lf 8255266875)) (node (lf 3539325) (lf 1098993765584617508) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205143286557491204) (lf 1080953531236483100) (lf 1062968271932588092) (lf 9740205143286557491204)) (node (lf 65424633258023) (lf 981870486714056732) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 882786897200971796) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 6272559594774731063308) (lf 17249050849) (lf 17249050849))) (node (node (lf 10403094675) (lf 123156241842240) (lf 10403094675) (lf 10403094675)) (node (lf 15369543813) (lf 1135039055815114806) (lf 15369543813) (lf 15369543813)) (node (lf 135255904018630) (lf 122610311200806) (lf 135255904018630) (lf 135255904018630)) (node (lf 3506479) (lf 9002956940865608237068) (lf 3506479) (lf 3506479))) (node (node (lf 85837127663781805736230924) (lf 1135030264486920288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12322848423038629232654) (lf 9298140907827865796680) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 108858631249990) (lf 7852679251) (lf 7852679251)) (node (lf 3342685) (lf 14495825956) (lf 3342685) (lf 3342685))) (node (node (lf 1466531) (lf 85766202163224) (lf 1466531) (lf 1466531)) (node (lf 135804250415255) (lf 107758515421192) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329366109) (lf 882786895388639240) (lf 68727329366109) (lf 68727329366109)) (node (lf 107212047826960) (lf 882808885621522470) (lf 107212047826960) (lf 107212047826960))))) (node (node (node (node (lf 1138821) (lf 1080943082922860560) (lf 8117414162626811232298) (lf 1138821)) (node (lf 4093992973) (lf 1135009369000722456) (lf 4093992973) (lf 4093992973)) (node (lf 67626206978123) (lf 105012756004876) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345131228) (lf 882798990016725000) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9887580933094851559428) (lf 107214866432054) (lf 1098997069488488516) (lf 9887580933094851559428)) (node (lf 1548349) (lf 1134992876326518812) (lf 1548349) (lf 1548349)) (node (lf 17248821409) (lf 1098983322371915796) (lf 17248821409) (lf 17248821409)) (node (lf 3244301) (lf 1098955282677268492) (lf 3244301) (lf 3244301))) (node (node (lf 1677910035) (lf 1080973872671359048) (lf 1677910035) (lf 1677910035)) (node (lf 1646665) (lf 927851479636181056) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 122610043469874) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 882786895388786708) (lf 3473729) (lf 3473729))) (node (node (lf 8117414157133615890572) (lf 8264843985735028801552) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1974417) (lf 1080977168320561230) (lf 1974417) (lf 1974417)) (node (lf 13724936103172250681444) (lf 1062964973599031378) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3244397) (lf 882808885621522468) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2483101701) (lf 113260637044760) (lf 9003074050948594499626) (lf 2483101701)) (node (lf 11745452175) (lf 1135017065582231576) (lf 11745452175) (lf 11745452175)) (node (lf 9224371956382669815962) (lf 945832893937762316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 945863679390810120) (lf 909407) (lf 909407))) (node (node (lf 11745239183) (lf 900827140340645946) (lf 1098987168515031110) (lf 11745239183)) (node (lf 1564735) (lf 900815588623450158) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 115455096930340) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 8117333081340843999244) (lf 3522841) (lf 3522841))) (node (node (lf 1269787) (lf 1080977171206242382) (lf 1269787) (lf 1269787)) (node (lf 12175328513094792527882) (lf 123151745450048) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211047) (lf 1098981670956818492) (lf 7584211047) (lf 7584211047)) (node (lf 3539273) (lf 882786897804951572) (lf 3539273) (lf 3539273))) (node (node (lf 1826977) (lf 79170474868752) (lf 1826977) (lf 1826977)) (node (lf 1089990970954113218) (lf 9298167937122211463254) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926621122665) (lf 120953259155548) (lf 70926621122665) (lf 70926621122665)) (node (lf 3424633) (lf 1098986069003108388) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4764803079) (lf 107212853215260) (lf 8707746011679214305340) (lf 4764803079)) (node (lf 1548467) (lf 783712102706954268) (lf 1548467) (lf 1548467)) (node (lf 15101305051) (lf 122605478903828) (lf 15101305051) (lf 15101305051)) (node (lf 2105473) (lf 120960775323656) (lf 2105473) (lf 2105473))) (node (node (lf 1187981) (lf 109962102112320) (lf 9003074072938827055186) (lf 1187981)) (node (lf 680003) (lf 131948912050230) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 134155384815652) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 8117450174931155845132) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 1135024766928781398) (lf 1286173) (lf 1286173)) (node (lf 1613965) (lf 8265069196502723313736) (lf 1613965) (lf 1613965)) (node (lf 62129856946281) (lf 1062957277017636932) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293523) (lf 8707854076080038838292) (lf 3293523) (lf 3293523))) (node (node (lf 6509830169) (lf 1080943082922999824) (lf 6509830169) (lf 6509830169)) (node (lf 12544308438262509879316) (lf 122609640030271) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599003) (lf 76968229961736) (lf 16980599003) (lf 16980599003)) (node (lf 3441023) (lf 134154915053604) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2885804043) (lf 107214061092910) (lf 1098981670956892220) (lf 2885804043)) (node (lf 1531963) (lf 1134992876326354972) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 909832138022010900) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 8117234002149041668108) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 131948912074816) (lf 14161207443) (lf 14161207443)) (node (lf 47834057990151) (lf 1008908577555349562) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642313) (lf 860290894329774122) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 990868890815528972) (lf 3309875) (lf 3309875))) (node (node (lf 103914386186381) (lf 1135039060579942512) (lf 103914386186381) (lf 103914386186381)) (node (lf 16040714439) (lf 1080973869785677896) (lf 16040714439) (lf 16040714439)) (node (lf 16577896691) (lf 1004418179181199434) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 134148203528228) (lf 3440993) (lf 3440993))) (node (node (lf 10847144907794593103878) (lf 1008892084880637976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798002144061571270) (lf 122609103093768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419804) (lf 990873288056143880) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 79169334018064) (lf 990899676335603750) (lf 79169334018064) (lf 79169334018064)))))) (node (node (node (node (node (lf 90117) (lf 927848735286345744) (lf 1098993765584617510) (lf 90117)) (node (lf 58827831894059) (lf 1008901980485435416) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709622509769) (lf 120952655151112) (lf 123709622509769) (lf 123709622509769)) (node (lf 114852675792886373586534460) (lf 93461307228168) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11476770955) (lf 900827139535339566) (lf 8117477227315245695044) (lf 11476770955)) (node (lf 103916399648939) (lf 8855337961075482624028) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337444088922204) (lf 1004418175557320724) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3285391) (lf 765688905285795852) (lf 3285391) (lf 3285391))) (node (node (lf 1220629) (lf 138551552344128) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768159698950) (lf 8265042167208377647162) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 118760074985514) (lf 7449976939) (lf 7449976939)) (node (lf 3506487) (lf 9003074034455920082956) (lf 3506487) (lf 3506487))) (node (node (lf 121506840682637) (lf 79169132363792) (lf 121506840682637) (lf 121506840682637)) (node (lf 1974479) (lf 1008919572671791182) (lf 1974479) (lf 1974479)) (node (lf 16846315731) (lf 111057654505546) (lf 16846315731) (lf 16846315731)) (node (lf 3162467) (lf 909820588183601188) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1204359) (lf 1134996725959720976) (lf 882798992432857130) (lf 1204359)) (node (lf 7315169293) (lf 123151745286168) (lf 7315169293) (lf 7315169293)) (node (lf 67626072629275) (lf 801717705861644300) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872510601273245884) (lf 882803388063301640) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1171471) (lf 13086916662) (lf 1098986069003403332) (lf 1171471)) (node (lf 8389107771) (lf 8855446047466539712540) (lf 8389107771) (lf 8389107771)) (node (lf 876579) (lf 122606955348004) (lf 876579) (lf 876579)) (node (lf 3440913) (lf 945832893064986636) (lf 3440913) (lf 3440913))) (node (node (lf 5838659603) (lf 109964249989192) (lf 5838659603) (lf 5838659603)) (node (lf 1477220814650114056) (lf 109959216431168) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584194667) (lf 882810542942093372) (lf 7584194667) (lf 7584194667)) (node (lf 3195205) (lf 8707628896098669903892) (lf 3195205) (lf 3195205))) (node (node (lf 221207) (lf 79169132609552) (lf 221207) (lf 221207)) (node (lf 47834460741651) (lf 1008926169741606996) (lf 47834460741651) (lf 47834460741651)) (node (lf 138554908754148) (lf 120960775348316) (lf 138554908754148) (lf 138554908754148)) (node (lf 3441009) (lf 990895278289027108) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483200005) (lf 131952334995480) (lf 9002893911361545863218) (lf 2483200005)) (node (lf 1974447) (lf 119852807913496) (lf 1974447) (lf 1974447)) (node (lf 68725718605909) (lf 990896930777956364) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 1098986069003108360) (lf 2105567) (lf 2105567))) (node (node (lf 1187857) (lf 981886984287633466) (lf 1062960569982451786) (lf 1187857)) (node (lf 1564859) (lf 95665565368366) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 14967046180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 801717706465624076) (lf 3359007) (lf 3359007))) (node (node (lf 3959644171) (lf 117660831105108) (lf 3959644171) (lf 3959644171)) (node (lf 14698504331) (lf 1008926169741606976) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 945863686705791044) (lf 7449927759) (lf 7449927759)) (node (lf 3293515) (lf 891794097059708948) (lf 3293515) (lf 3293515))) (node (node (lf 1237135) (lf 900799095949033488) (lf 1237135) (lf 1237135)) (node (lf 51132995625029) (lf 1080987063925211232) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756607080) (lf 1098999268176199772) (lf 1693423836756607080) (lf 1693423836756607080)) (node (lf 3219847) (lf 1098987168514752548) (lf 3219847) (lf 3219847)))) (node (node (node (lf 108861718642823) (lf 927848736091652124) (lf 8707773033276978577468) (lf 108861718642823)) (node (lf 16443138197) (lf 8264979100320919928860) (lf 16443138197) (lf 16443138197)) (node (lf 139103053766813) (lf 1004396185324437524) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 1062970465587003400) (lf 8658034801) (lf 8658034801))) (node (node (lf 3422724115) (lf 113262784528448) (lf 134154915053672) (lf 3422724115)) (node (lf 1613893) (lf 1008919572671742006) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 107758515421222) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 972886380558991372) (lf 3375405) (lf 3375405))) (node (node (lf 51131384569877) (lf 119859854639194) (lf 51131384569877) (lf 51131384569877)) (node (lf 15906414733) (lf 1080973869248577608) (lf 15906414733) (lf 15906414733)) (node (lf 1657395039200723048) (lf 1099000917779185732) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473751) (lf 93461307244580) (lf 3473751) (lf 3473751))) (node (node (lf 15100813469) (lf 8855446040869469945872) (lf 15100813469) (lf 15100813469)) (node (lf 12618104422856248672278) (lf 81370235961352) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 891789696731021320) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 13086916643) (lf 134148204068900) (lf 13086916643) (lf 13086916643))))) (node (node (node (node (lf 90119) (lf 981891930814890000) (lf 6936777505910978658346) (lf 90119)) (node (lf 1053944579064422562) (lf 5637586968) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14564376776) (lf 129749620613128) (lf 14564376776) (lf 14564376776)) (node (lf 141304224719085) (lf 14495809544) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13624369291) (lf 981891932828155950) (lf 8117513256112264724548) (lf 13624369291)) (node (lf 138001260109995) (lf 7896134290838605381660) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585337444088922144) (lf 990873288258060308) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3350935) (lf 891789696731217932) (lf 3350935) (lf 3350935))) (node (node (lf 83418980732527781374738436) (lf 109964249694280) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 127008023109831) (lf 8265069188806141919290) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 1062972119015325738) (lf 8255266891) (lf 8255266891)) (node (lf 3473723) (lf 882786895388770324) (lf 3473723) (lf 3473723))) (node (node (lf 121508719730837) (lf 1008885487810838544) (lf 121508719730837) (lf 121508719730837)) (node (lf 15101190289) (lf 8043744299713359953998) (lf 15101190289) (lf 15101190289)) (node (lf 2007157) (lf 1098989367538212938) (lf 2007157) (lf 2007157)) (node (lf 3309923) (lf 93465468026916) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597579) (lf 95668450738200) (lf 8707809052178392956970) (lf 1597579)) (node (lf 1351139265865875468) (lf 927851479636181016) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 121510733439179) (lf 882782499154460684) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 891816085010481160) (lf 1056863) (lf 1056863))) (node (node (lf 5301739535) (lf 123158389325878) (lf 118760544206918) (lf 5301739535)) (node (lf 68723839311901) (lf 900815587818078254) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 107758515421220) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 1098955282677284876) (lf 3178773) (lf 3178773))) (node (node (lf 117657878806662) (lf 113260637093966) (lf 117657878806662) (lf 117657878806662)) (node (lf 14564270277) (lf 981897974504865856) (lf 14564270277) (lf 14564270277)) (node (lf 13429788193594314408036) (lf 1004413780195098684) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342661) (lf 846758100785922068) (lf 3342661) (lf 3342661))) (node (node (lf 778263) (lf 1134986279256506384) (lf 778263) (lf 778263)) (node (lf 63227757748243) (lf 1080987063388209236) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147479) (lf 129756869156972) (lf 8121147479) (lf 8121147479)) (node (lf 3539313) (lf 891820483057057828) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221601413) (lf 138551552344088) (lf 9003074055346641010738) (lf 13221601413)) (node (lf 1466419) (lf 138546787287064) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 76972794044428) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 1098987168514752520) (lf 2056415) (lf 2056415))) (node (node (lf 1224988445433233416) (lf 1080966176089964602) (lf 118761349513298) (lf 1224988445433233416)) (node (lf 11806492703664705601568) (lf 102258876825654) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258181) (lf 12818645028) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 972880883000770572) (lf 3490079) (lf 3490079))) (node (node (lf 12550643867) (lf 123151745450019) (lf 12550643867) (lf 12550643867)) (node (lf 1810635) (lf 1135030259721961536) (lf 1810635) (lf 1810635)) (node (lf 16040943823) (lf 118760409915460) (lf 16040943823) (lf 16040943823)) (node (lf 3457359) (lf 945837292588253204) (lf 3457359) (lf 3457359))) (node (node (lf 1318945) (lf 900799098364952592) (lf 1318945) (lf 1318945)) (node (lf 46734814781461) (lf 122605479125012) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 129749620686943) (lf 8389615675) (lf 8389615675)) (node (lf 3441021) (lf 990907372917112868) (lf 3441021) (lf 3441021)))) (node (node (node (lf 40133852274697) (lf 981891931620196380) (lf 9002956967253887303740) (lf 40133852274697)) (node (lf 16443220117) (lf 900805692213428252) (lf 16443220117) (lf 16443220117)) (node (lf 16980353181) (lf 860290892853379092) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 1099008059235991560) (lf 8657969217) (lf 8657969217))) (node (node (lf 5570256915) (lf 119857706909760) (lf 9003074078436385194076) (lf 5570256915)) (node (lf 97926681115941660810297348) (lf 1008923970718318646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 122609640030246) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 909804097522712588) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280084) (lf 1080987068958376032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 61028197556295) (lf 8265123239698251857992) (lf 61028197556295) (lf 61028197556295)) (node (lf 2105585) (lf 122610043633734) (lf 2105585) (lf 2105585)) (node (lf 3178845) (lf 108856349081636) (lf 3178845) (lf 3178845))) (node (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 119311441748119) (lf 14965571592) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732019261) (lf 1098955282677071880) (lf 68727732019261) (lf 68727732019261)) (node (lf 734172510832263184) (lf 118758664650790) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 286739) (lf 1008913528579162128) (lf 7453331375972059414570) (lf 286739)) (node (lf 4093992997) (lf 1008908577555300376) (lf 4093992997) (lf 4093992997)) (node (lf 51133398278219) (lf 1004384090159480844) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 134148203511816) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1140957195) (lf 1135002774548742190) (lf 990910678431400004) (lf 1140957195)) (node (lf 9224227824150620029082) (lf 1008892084881096732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821465) (lf 1062954525352886292) (lf 17248821465) (lf 17248821465)) (node (lf 3293449) (lf 990868890009763852) (lf 3293449) (lf 3293449))) (node (node (lf 10537312389) (lf 1008916274136809539) (lf 10537312389) (lf 10537312389)) (node (lf 8486430125394151096454) (lf 1135009369000935482) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 1004406082942500914) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 81370840072212) (lf 3375425) (lf 3375425))) (node (node (lf 8117414157133615939732) (lf 702640711002193936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1646737) (lf 8855446074954330406990) (lf 1646737) (lf 1646737)) (node (lf 68727597867109) (lf 990907373118521426) (lf 68727597867109) (lf 68727597867109)) (node (lf 3309929) (lf 118759201587236) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1089541) (lf 10939269144) (lf 8707854088174666743850) (lf 1089541)) (node (lf 61026049777679) (lf 1008916274136809496) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191345281055680184474) (lf 909832137485139980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 103361072824328) (lf 1007711) (lf 1007711))) (node (node (lf 5301723143) (lf 138551552344118) (lf 8707854103567829532742) (lf 5301723143)) (node (lf 139100906021021) (lf 95665565204526) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 111057050353700) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 7305676342096147333132) (lf 3375385) (lf 3375385))) (node (node (lf 10330320810210796666888) (lf 1008919577168183374) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 50033081278475) (lf 1135020364117164096) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135039063399416036) (lf 1004423675799896124) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293511) (lf 7748515297854340235284) (lf 3293511) (lf 3293511))) (node (node (lf 1319063) (lf 9297996761853464100880) (lf 1319063) (lf 1319063)) (node (lf 102158438020455122562727954) (lf 1135039055815114836) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 134154915668084) (lf 16577781975) (lf 16577781975)) (node (lf 3342709) (lf 990899676335603748) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1006706695) (lf 878304192388087836) (lf 972885284268572732) (lf 1006706695)) (node (lf 12550824083) (lf 131949449314328) (lf 12550824083) (lf 12550824083)) (node (lf 12839366271999406669852) (lf 1098955282677751820) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1958111) (lf 115455700910088) (lf 1958111) (lf 1958111))) (node (node (lf 9731956877) (lf 1135009371618508858) (lf 9003002015344788996178) (lf 9731956877)) (node (lf 565315) (lf 113254932676662) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 129757338239012) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 7305793435686459179020) (lf 3227941) (lf 3227941))) (node (node (lf 12550627467) (lf 13087211604) (lf 12550627467) (lf 12550627467)) (node (lf 15906463885) (lf 927851480038883400) (lf 15906463885) (lf 15906463885)) (node (lf 16040714415) (lf 1004423676336767044) (lf 16040714415) (lf 16040714415)) (node (lf 3195219) (lf 118757188763668) (lf 3195219) (lf 3195219))) (node (node (lf 6509830173) (lf 9298086833846011674640) (lf 6509830173) (lf 6509830173)) (node (lf 64327672045589) (lf 122608700391487) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 1099008064269221996) (lf 8255135803) (lf 8255135803)) (node (lf 3359103) (lf 120960775323684) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1138699) (lf 107212853674012) (lf 990895279094595644) (lf 1138699)) (node (lf 65424633159703) (lf 1008892084880932892) (lf 65424633159703) (lf 65424633159703)) (node (lf 778331) (lf 1004410478975811604) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 6936642381429482881036) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013707411) (lf 123151745310784) (lf 12013707411) (lf 12013707411)) (node (lf 1026930679425286276) (lf 900822184887844922) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 129749620351014) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162419) (lf 990910674673303564) (lf 3162419) (lf 3162419))) (node (node (lf 86322065875085) (lf 131952335061104) (lf 86322065875085) (lf 86322065875085)) (node (lf 12322920488879339945998) (lf 8855446071655795523656) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 1062958376529264710) (lf 7852679219) (lf 7852679219)) (node (lf 3318163) (lf 120952453382180) (lf 3318163) (lf 3318163))) (node (node (lf 1315106069256880132) (lf 900805692213133336) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804116164807) (lf 122608700391432) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 891794094777597960) (lf 68727329366077) (lf 68727329366077)) (node (lf 837759150552727568) (lf 990895278289027110) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1204357) (lf 1080971122617221136) (lf 846770195413827626) (lf 1204357)) (node (lf 7315365931) (lf 109955995140120) (lf 7315365931) (lf 7315365931)) (node (lf 51133398212635) (lf 76972189597708) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131196) (lf 891806189405683720) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537246859) (lf 10939269174) (lf 990899677141106756) (lf 10537246859)) (node (lf 4362575931) (lf 8265105201110486532124) (lf 4362575931) (lf 4362575931)) (node (lf 9445746397716005191840) (lf 1099000914557960212) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293453) (lf 765688905285812236) (lf 3293453) (lf 3293453))) (node (node (lf 1677910023) (lf 1080973869248479299) (lf 1677910023) (lf 1677910023)) (node (lf 57729259987013) (lf 109956800512064) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 990896933328093234) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 891794094777745428) (lf 3506497) (lf 3506497))) (node (node (lf 270363) (lf 9297861653864642740240) (lf 270363) (lf 270363)) (node (lf 15101141137) (lf 1135020364117508174) (lf 15101141137) (lf 15101141137)) (node (lf 13724918087124272316500) (lf 1062964968028889170) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3211631) (lf 891816085010481188) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630585349) (lf 113262784528408) (lf 7231970451485188653106) (lf 4630585349)) (node (lf 16040452267) (lf 981897974504865816) (lf 16040452267) (lf 16040452267)) (node (lf 1810525) (lf 1004418175020449804) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 118760409694216) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11745222795) (lf 927843788759089210) (lf 9003074066341757288518) (lf 11745222795)) (node (lf 532543) (lf 8265042160611307880494) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 122609640030244) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 765688909446594572) (lf 3391773) (lf 3391773))) (node (node (lf 1946378251) (lf 1080977173353726030) (lf 1946378251) (lf 1946378251)) (node (lf 12175328519691862294538) (lf 131948912214080) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 1099000917242314812) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 8707745989688981749780) (lf 3162443) (lf 3162443))) (node (node (lf 1269911) (lf 1008885487811166224) (lf 1269911) (lf 1269911)) (node (lf 981902380672499858) (lf 8855446081551400173658) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259515496) (lf 1062970471157170268) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3449251) (lf 118760543928356) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 900805692213190684) (lf 9002893916859104002108) (lf 4764917767)) (node (lf 1466517) (lf 1008892084880850972) (lf 1466517) (lf 1466517)) (node (lf 139103322218715) (lf 105013292875796) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 14496366600) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319057) (lf 109964249595968) (lf 120960775422044) (lf 1319057)) (node (lf 1614019) (lf 138546787123254) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 105014769303590) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 882782499758440460) (lf 3162407) (lf 3162407))) (node (node (lf 51129237069837) (lf 1008926174237950042) (lf 51129237069837) (lf 51129237069837)) (node (lf 1941725) (lf 8855365006862502707272) (lf 1941725) (lf 1941725)) (node (lf 70926084186217) (lf 1062957271447494724) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342675) (lf 9003001981259928535060) (lf 3342675) (lf 3342675))) (node (node (lf 4362346513) (lf 79172890951696) (lf 4362346513) (lf 4362346513)) (node (lf 1761367) (lf 115461539487826) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 76968364179464) (lf 16980598971) (lf 16980598971)) (node (lf 3473791) (lf 120953259130916) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2885902347) (lf 837765199141748782) (lf 972886384317087812) (lf 2885902347)) (node (lf 33539064487979) (lf 7600959364060951412764) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 909808494965243924) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 666609717644263436) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 131954482479168) (lf 12013756563) (lf 12013756563)) (node (lf 98531217821735768226848834) (lf 1080966172667019322) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605860044900) (lf 882810541734133802) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326259) (lf 8707854071681992327180) (lf 3326259) (lf 3326259))) (node (node (lf 121506572230797) (lf 138549404860536) (lf 121506572230797) (lf 121506572230797)) (node (lf 13893165199) (lf 9298239987019668127816) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 118760812568650) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 801734195516096548) (lf 3473761) (lf 3473761))) (node (node (lf 10847144912192639614982) (lf 1080949679992307736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8191327264458147414166) (lf 115455096930312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419772) (lf 81370839941128) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 107212047908880) (lf 1062957271447273510) (lf 107212047908880) (lf 107212047908880)))))) (node (node (node (node (node (lf 155653) (lf 89619862028304) (lf 129756868476966) (lf 155653)) (node (lf 102816082649227) (lf 1080959575597105176) (lf 102816082649227) (lf 102816082649227)) (node (lf 123159866687688) (lf 122610311200776) (lf 123159866687688) (lf 123159866687688)) (node (lf 139105067245805) (lf 103358119837704) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11476787339) (lf 927848737299611694) (lf 8707773037675025088580) (lf 11476787339)) (node (lf 103916399583387) (lf 900805695434719260) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401457348640) (lf 118757188689940) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293443) (lf 801717702841630732) (lf 3293443) (lf 3293443))) (node (node (lf 46730922074131) (lf 927851485340483656) (lf 46730922074131) (lf 46730922074131)) (node (lf 118211393167559) (lf 8855337977568157040698) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 990896932791222314) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 81366410887188) (lf 3359035) (lf 3359035))) (node (node (lf 121508719763613) (lf 900799095143333904) (lf 121508719763613) (lf 121508719763613)) (node (lf 1695889) (lf 1080977167783460942) (lf 1695889) (lf 1695889)) (node (lf 16846315699) (lf 1062960575552520266) (lf 16846315699) (lf 16846315699)) (node (lf 3195235) (lf 945849385739436068) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1335431) (lf 1134986279256612880) (lf 8707746001783609655338) (lf 1335431)) (node (lf 7315365901) (lf 131948912050200) (lf 7315365901) (lf 7315365901)) (node (lf 104576584825608357357961290) (lf 860290892316508172) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056891) (lf 945853783786012680) (lf 1056891) (lf 1056891))) (node (node (lf 1140973579) (lf 117660831105078) (lf 972892981521170502) (lf 1140973579)) (node (lf 68723570860061) (lf 1008892086491807772) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 105015306240036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 118756651352076) (lf 3457297) (lf 3457297))) (node (node (lf 5838921751) (lf 1135017068199903304) (lf 5838921751) (lf 5838921751)) (node (lf 13490512069) (lf 1135017065582231616) (lf 13490512069) (lf 13490512069)) (node (lf 8389501035) (lf 882808887433527356) (lf 8389501035) (lf 8389501035)) (node (lf 3227973) (lf 9002812830075578630164) (lf 3227973) (lf 3227973))) (node (node (lf 221199) (lf 900799095143579664) (lf 221199) (lf 221199)) (node (lf 50033483997203) (lf 1080983764853276756) (lf 50033483997203) (lf 50033483997203)) (node (lf 2023543) (lf 122610312216668) (lf 2023543) (lf 2023543)) (node (lf 3457393) (lf 103361072824356) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630683653) (lf 131954482479128) (lf 9003001997752602951730) (lf 4630683653)) (node (lf 16174669969) (lf 123151745450008) (lf 16174669969) (lf 16174669969)) (node (lf 51133398294557) (lf 990868890211549196) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 118760543928328) (lf 2105535) (lf 2105535))) (node (node (lf 9346855575561) (lf 981891933633462330) (lf 1098989367538286666) (lf 9346855575561)) (node (lf 1564847) (lf 8855446057362144362542) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 120959097602084) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 8707664920497642422284) (lf 3408159) (lf 3408159))) (node (node (lf 6107389979) (lf 119852807913507) (lf 6107389979) (lf 6107389979)) (node (lf 129207314800843) (lf 119854821228608) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 945863680263340100) (lf 7449731119) (lf 7449731119)) (node (lf 3342667) (lf 972888580119150612) (lf 3342667) (lf 3342667))) (node (node (lf 1564823) (lf 8043681215233716191248) (lf 1564823) (lf 1564823)) (node (lf 64327672045651) (lf 9298240000213807661152) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056315) (lf 1098999263142862940) (lf 2056315) (lf 2056315)) (node (lf 3375485) (lf 118760812396580) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13745036271623) (lf 89620667334684) (lf 972892980850081852) (lf 13745036271623)) (node (lf 1548437) (lf 8855274910680699322396) (lf 1548437) (lf 1548437)) (node (lf 16980386013) (lf 860285395295158292) (lf 16980386013) (lf 16980386013)) (node (lf 8658034785) (lf 1098999263142838280) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570207763) (lf 10939433024) (lf 1099008065946943596) (lf 5570207763)) (node (lf 11953940565910847266882) (lf 119852807913526) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449944167) (lf 122608700391462) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 891789699013197836) (lf 3391789) (lf 3391789))) (node (node (lf 51131384569869) (lf 1135026963804553306) (lf 51131384569869) (lf 51131384569869)) (node (lf 15906611341) (lf 109959216529480) (lf 15906611341) (lf 15906611341)) (node (lf 1657395039200706664) (lf 909835982755938374) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490135) (lf 97859890626596) (lf 3490135) (lf 3490135))) (node (node (lf 123156108116112) (lf 1008885489422041104) (lf 123156108116112) (lf 123156108116112)) (node (lf 12618104422856248573974) (lf 122605478772744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 118756651139080) (lf 2072701) (lf 2072701)) (node (lf 123156241842243) (lf 1099008059235991588) (lf 123156241842243) (lf 123156241842243))))) (node (node (node (node (lf 155655) (lf 1008885487810928656) (lf 9002812842170206535722) (lf 155655)) (node (lf 1053937981793255562) (lf 131948911968280) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123159866687688) (lf 134148203995144) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304224719037) (lf 120952453365768) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13624500363) (lf 1008901984982138926) (lf 945863680867319876) (lf 13624500363)) (node (lf 138001260044443) (lf 8043708243428550230044) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101305049) (lf 1004423673115541524) (lf 15101305049) (lf 15101305049)) (node (lf 3178761) (lf 909804095509135372) (lf 3178761) (lf 3178761))) (node (node (lf 10182981044251920580612) (lf 981894683016511560) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 127008023044231) (lf 9298086856935755857978) (lf 127008023044231) (lf 127008023044231)) (node (lf 7181262891) (lf 1098983323848310826) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 945837291111481364) (lf 3506491) (lf 3506491))) (node (node (lf 121508719730829) (lf 1080943082922508304) (lf 121508719730829) (lf 121508719730829)) (node (lf 16174932113) (lf 8265105228598277226574) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867123) (lf 1099000918181838922) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342691) (lf 1062942977795899428) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1335443) (lf 13086670872) (lf 990910676686569514) (lf 1335443)) (node (lf 1433647) (lf 109956800512024) (lf 1433647) (lf 1433647)) (node (lf 120410684874907) (lf 1004410478438940684) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056831) (lf 945859281344233480) (lf 1056831) (lf 1056831))) (node (node (lf 3154239499) (lf 131954482479158) (lf 1062968272603676742) (lf 3154239499)) (node (lf 8389107741) (lf 95663149285422) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 122608700391460) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 6567806579146423091212) (lf 3277077) (lf 3277077))) (node (node (lf 13745439023113) (lf 113262784577614) (lf 13745439023113) (lf 13745439023113)) (node (lf 118760746303684) (lf 1008919572671742016) (lf 118760746303684) (lf 118760746303684)) (node (lf 16980484331) (lf 1004418178241675324) (lf 16980484331) (lf 16980484331)) (node (lf 3162439) (lf 8707709960891962720276) (lf 3162439) (lf 3162439))) (node (node (lf 778255) (lf 837748699823554576) (lf 778255) (lf 778255)) (node (lf 102158438020456222141603906) (lf 123153356161108) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 129756868477023) (lf 8121147447) (lf 8121147447)) (node (lf 3178869) (lf 909834881834975268) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13221666949) (lf 878297595318222876) (lf 7305793462074738245692) (lf 13221666949)) (node (lf 32439284424723) (lf 1008926169741606936) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057693) (lf 1062954524816015372) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 1062960569982205960) (lf 2056383) (lf 2056383))) (node (node (lf 1224996691971784716) (lf 1080971125435793466) (lf 1098997070428012626) (lf 1224996691971784716)) (node (lf 11806492703664705601568) (lf 102260219002934) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 6980100132) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 8117414146134136815628) (lf 3522847) (lf 3522847))) (node (node (lf 14698127515) (lf 123156241842260) (lf 14698127515) (lf 14698127515)) (node (lf 1941707) (lf 131949449314368) (lf 1941707) (lf 1941707)) (node (lf 16040943791) (lf 122610043617348) (lf 16040943791) (lf 16040943791)) (node (lf 3490127) (lf 8707809040083765051412) (lf 3490127) (lf 3490127))) (node (node (lf 2214830105) (lf 9298059812248247402512) (lf 2214830105) (lf 2214830105)) (node (lf 64327135158293) (lf 14965792804) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332411) (lf 134148204068927) (lf 8255332411) (lf 8255332411)) (node (lf 3473789) (lf 115455700910116) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9739988966106397196292) (lf 1008895937198424092) (lf 990910677894529084) (lf 9739988966106397196292)) (node (lf 134153036513428) (lf 927827290380304412) (lf 134153036513428) (lf 134153036513428)) (node (lf 1135030266232520860) (lf 1004406080929234964) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 666609713080860684) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570453523) (lf 119859854393408) (lf 1099008059235991656) (lf 5570453523)) (node (lf 11953940565910645915652) (lf 1080987063388209206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 14967046182) (lf 16040911047) (lf 16040911047)) (node (lf 3408175) (lf 9002920912068589207564) (lf 3408175) (lf 3408175))) (node (node (lf 85837127663781805736280076) (lf 123158389522528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 43435743043599) (lf 8855419050058031251528) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 990900776048754758) (lf 1990771) (lf 1990771)) (node (lf 3244381) (lf 111055640772644) (lf 3244381) (lf 3244381))) (node (node (lf 417827) (lf 1134986279257047056) (lf 417827) (lf 417827)) (node (lf 135804250415303) (lf 105014769303560) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926889558125) (lf 81366276538376) (lf 70926889558125) (lf 70926889558125)) (node (lf 878287698908119056) (lf 1062942977795899430) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080943082922598416) (lf 7748479281151949111338) (lf 77978150488493595035746308)) (node (lf 2885984269) (lf 1080966172666970136) (lf 2885984269) (lf 2885984269)) (node (lf 67626206978131) (lf 105012755988492) (lf 67626206978131) (lf 67626206978131)) (node (lf 139104664395965) (lf 129749620146184) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1140957189) (lf 1135014320159031342) (lf 118760409989188) (lf 1140957189)) (node (lf 9224227824150619963546) (lf 1080949679992766492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272225) (lf 1062930883168428052) (lf 15101272225) (lf 15101272225)) (node (lf 3326217) (lf 76972793561100) (lf 3326217) (lf 3326217))) (node (node (lf 85771907383428) (lf 1008916280780783688) (lf 85771907383428) (lf 85771907383428)) (node (lf 8486466154191170060422) (lf 1008908579166224442) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 882810542271004722) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 1062930883167944724) (lf 3408193) (lf 3408193))) (node (node (lf 8117414157133615939724) (lf 7379400270195359711248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1974497) (lf 1008919574282502222) (lf 1974497) (lf 1974497)) (node (lf 68727597867093) (lf 1004423677276291154) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506539) (lf 97863514603556) (lf 3506539) (lf 3506539)))) (node (node (node (lf 872488965) (lf 13086752792) (lf 9003001993354556440618) (lf 872488965)) (node (lf 11142328850567594852366) (lf 1080973869248479256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675162) (lf 909804096918732812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 1062952873400696840) (lf 974959) (lf 974959))) (node (node (lf 5301985295) (lf 102265520652346) (lf 9003002008747719229510) (lf 5301985295)) (node (lf 16980091037) (lf 1135002771931004974) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 122609103093796) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 7748398199865981878284) (lf 3424537) (lf 3424537))) (node (node (lf 1261025489527685140) (lf 1008919572671742019) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12175328519692063694914) (lf 117653516222528) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 1062954528037240892) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 972885281584218132) (lf 3342663) (lf 3342663))) (node (node (lf 1319055) (lf 900799095143661584) (lf 1319055) (lf 1319055)) (node (lf 102158438020456222074355730) (lf 8265123247394833252438) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 135805928259798) (lf 134155385634932) (lf 135805928259798) (lf 135805928259798)) (node (lf 3252619) (lf 107759119400996) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543577607) (lf 85766202220572) (lf 8117450201319434911804) (lf 1543577607)) (node (lf 16308986035) (lf 1135039055815114776) (lf 16308986035) (lf 16308986035)) (node (lf 12839492374438441861148) (lf 105013292859412) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958079) (lf 1062964968028782600) (lf 1958079) (lf 1958079))) (node (node (lf 1187983) (lf 1135014320964337722) (lf 1062964968028962898) (lf 1187983)) (node (lf 581699) (lf 5637668918) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 134153237332004) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 7748515293456293724172) (lf 3260709) (lf 3260709))) (node (node (lf 14698111115) (lf 138551552344148) (lf 14698111115) (lf 14698111115)) (node (lf 1810629) (lf 7896134315027861192776) (lf 1810629) (lf 1810629)) (node (lf 8855513644349823500462) (lf 107764958167108) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227987) (lf 1098997066267262996) (lf 3227987) (lf 3227987))) (node (node (lf 2214797329) (lf 981863889644453904) (lf 2214797329) (lf 2214797329)) (node (lf 64327135043605) (lf 122609103093823) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 1099008059235991647) (lf 16980599027) (lf 16980599027)) (node (lf 3383707) (lf 14496366628) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2885787659) (lf 1134996726765027356) (lf 8707854098070271393852) (lf 2885787659)) (node (lf 11437512784544503578646) (lf 1080949679992602652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778327) (lf 891794096455729172) (lf 778327) (lf 778327)) (node (lf 141304157569248) (lf 7231790286609372577804) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14161191059) (lf 123158389325888) (lf 14161191059) (lf 14161191059)) (node (lf 1630279) (lf 927843783054721082) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 129755190755366) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195187) (lf 118756651892748) (lf 3195187) (lf 3195187))) (node (node (lf 103914386186389) (lf 131954482544752) (lf 103914386186389) (lf 103914386186389)) (node (lf 12322920488879339913230) (lf 1008916275747618888) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332435) (lf 1062958370959122502) (lf 8255332435) (lf 8255332435)) (node (lf 3375457) (lf 6979633188) (lf 3375457) (lf 3375457))) (node (node (lf 30239724199943) (lf 927827290380009496) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211661586583) (lf 108858027065352) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 945837291111350280) (lf 68727329235005) (lf 68727329235005)) (node (lf 878304191582781456) (lf 1062952873400696870) (lf 878304191582781456) (lf 878304191582781456))))) (node (node (node (node (lf 1335429) (lf 89619862323216) (lf 8707709972986590625834) (lf 1335429)) (node (lf 7315218445) (lf 113254932676632) (lf 7315218445) (lf 7315218445)) (node (lf 67626072694859) (lf 860280996711710732) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 118758664650760) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537279629) (lf 13086752822) (lf 8707854102468317904964) (lf 10537279629)) (node (lf 35738222026781) (lf 8265123215508996046876) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 12818104356) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 801717702841647116) (lf 3326221) (lf 3326221))) (node (node (lf 3691192343) (lf 1080973874818842696) (lf 3691192343) (lf 3691192343)) (node (lf 40136939708425) (lf 981894675969933376) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 1004423675128807474) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 1062930883167961108) (lf 3522881) (lf 3522881))) (node (node (lf 270359) (lf 783705504295010320) (lf 270359) (lf 270359)) (node (lf 16175079569) (lf 981902372551442516) (lf 16175079569) (lf 16175079569)) (node (lf 13724936101522781798484) (lf 1062972121699680338) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3285391) (lf 909830483788398628) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 13086916632) (lf 8707709977384637136946) (lf 1409392645)) (node (lf 16040452239) (lf 1008919572671741976) (lf 16040452239) (lf 16040452239)) (node (lf 53332555817045) (lf 118760074739724) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 990899676335603720) (lf 2105595) (lf 2105595))) (node (node (lf 11745222791) (lf 927848738104918074) (lf 8117513259410799607882) (lf 11745222791)) (node (lf 516155) (lf 8265069182209072152622) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 14496030756) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 8707628891700623392780) (lf 3473693) (lf 3473693))) (node (node (lf 3959660571) (lf 113260637388878) (lf 3959660571) (lf 3959660571)) (node (lf 99740291233317385788735498) (lf 8053751872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 891820484734795844) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 9002893894868871446548) (lf 3195211) (lf 3195211))) (node (node (lf 1269903) (lf 1080943082922835984) (lf 1269903) (lf 1269903)) (node (lf 1089988771729391762) (lf 1008926171352268890) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1693423836756623476) (lf 1062970465587028060) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 3506553) (lf 990900775847247908) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4765048839) (lf 900809546141335580) (lf 891816087292264508) (lf 4765048839)) (node (lf 2007219) (lf 837755296893321244) (lf 2007219) (lf 2007219)) (node (lf 123709890977949) (lf 81370236108820) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 129756868476936) (lf 8658067569) (lf 8658067569))) (node (node (lf 1204243) (lf 113254932676643) (lf 1062970472834891868) (lf 1204243)) (node (lf 1630403) (lf 963880277192015926) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 105015306240038) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 8707745985290935238668) (lf 3211559) (lf 3211559))) (node (node (lf 51129505521677) (lf 1008926176385433690) (lf 51129505521677) (lf 51129505521677)) (node (lf 1810573) (lf 927851482454802504) (lf 1810573) (lf 1810573)) (node (lf 13577380161132323242088) (lf 1062972120760156228) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424597) (lf 1062930883168501780) (lf 3424597) (lf 3424597))) (node (node (lf 6509830161) (lf 1134986279256752144) (lf 6509830161) (lf 6509830161)) (node (lf 65426781003847) (lf 14967046207) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315739) (lf 765688905285599240) (lf 16846315739) (lf 16846315739)) (node (lf 3506559) (lf 1062970465587003428) (lf 3506559) (lf 3506559)))) (node (node (node (lf 5033517067) (lf 878304193596047406) (lf 8117459212916736180292) (lf 5033517067)) (node (lf 32439015923739) (lf 900805693018800156) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 1004413777510744084) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 8707529812508821061644) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 10939727936) (lf 14161240211) (lf 14161240211)) (node (lf 98530627489893313900199942) (lf 102262634971194) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960349040712) (lf 882798991828877354) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359031) (lf 9003001976861882023948) (lf 3359031) (lf 3359031))) (node (node (lf 88521223348365) (lf 138551552344184) (lf 88521223348365) (lf 88521223348365)) (node (lf 8781650092016033906830) (lf 1135017065582624840) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 122610043666506) (lf 16443662547) (lf 16443662547)) (node (lf 3490145) (lf 846770192460890148) (lf 3490145) (lf 3490145))) (node (node (lf 1400875) (lf 85769960259608) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 122609640030216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 1062930883167813640) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 900809545336029200) (lf 1098986069003108390) (lf 900809545336029200) (lf 900809545336029200)))))) (node (node (node (node (node (lf 286725) (lf 107212048072720) (lf 129749620686886) (lf 286725)) (node (lf 129205167055019) (lf 4295409688) (lf 129205167055019) (lf 129205167055019)) (node (lf 123159866687688) (lf 6980100104) (lf 123159866687688) (lf 123159866687688)) (node (lf 139105067245789) (lf 107756703219720) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13624270987) (lf 107214061338670) (lf 9002920942854914785348) (lf 13624270987)) (node (lf 138001394393259) (lf 9298059818845317169180) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 122610043224084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 846753699786424332) (lf 3318163) (lf 3318163))) (node (node (lf 46731190509587) (lf 927851487487967304) (lf 46731190509587) (lf 46731190509587)) (node (lf 127008023060679) (lf 900822188109135930) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 990885382885965866) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 765693303332306964) (lf 3391803) (lf 3391803))) (node (node (lf 103914386137229) (lf 927820693310210064) (lf 103914386137229) (lf 103914386137229)) (node (lf 15101190345) (lf 113257751412814) (lf 15101190345) (lf 15101190345)) (node (lf 16309182643) (lf 1062960569982378058) (lf 16309182643) (lf 16309182643)) (node (lf 3228003) (lf 118758664650788) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1204363) (lf 1135014318145765392) (lf 891806191687614506) (lf 1204363)) (node (lf 1351112876378849292) (lf 8053587992) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 104576584825608357357961242) (lf 846753702135431180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 1098976173398310920) (lf 1056887) (lf 1056887))) (node (node (lf 1140973575) (lf 119859854393398) (lf 8117513257211776352326) (lf 1140973575)) (node (lf 4362575901) (lf 9298167905236374257692) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 105015977410596) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 76972793577484) (lf 3490065) (lf 3490065))) (node (node (lf 14429642899) (lf 1135017065582231619) (lf 14429642899) (lf 14429642899)) (node (lf 119310502125765) (lf 113255335444544) (lf 119310502125765) (lf 119310502125765)) (node (lf 8389533805) (lf 1004410481660166204) (lf 8389533805) (lf 8389533805)) (node (lf 3260741) (lf 7231970434992514236436) (lf 3260741) (lf 3260741))) (node (node (lf 778267) (lf 1008885487811084304) (lf 778267) (lf 778267)) (node (lf 63228026216531) (lf 119854821228628) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 14496366687) (lf 8121147507) (lf 8121147507)) (node (lf 3482023) (lf 1062952873400696868) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 13087211544) (lf 1062947375842918450) (lf 4630814725)) (node (lf 1974417) (lf 131948912214040) (lf 1974417) (lf 1974417)) (node (lf 68725718605853) (lf 1004423672578670604) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 990900775847247880) (lf 2056439) (lf 2056439))) (node (node (lf 18143082815497) (lf 1008908582051905594) (lf 9003074068540780544074) (lf 18143082815497)) (node (lf 1441187619047702560) (lf 1008901982096457774) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7315726437) (lf 120952655151140) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 9002812825677532119052) (lf 3440927) (lf 3440927))) (node (node (lf 10537361555) (lf 119857706909780) (lf 10537361555) (lf 10537361555)) (node (lf 8634058124478159274122) (lf 1080987063388209216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 1004418178778546244) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359055) (lf 972892978165727252) (lf 3359055) (lf 3359055))) (node (node (lf 1826959) (lf 8265042144118633463824) (lf 1826959) (lf 1826959)) (node (lf 51132995624981) (lf 1135030259722158176) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615723) (lf 1099000919389798492) (lf 8389615723) (lf 8389615723)) (node (lf 3391869) (lf 111057654333476) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13745036271621) (lf 107212853379100) (lf 945859282820808764) (lf 13745036271621)) (node (lf 2007229) (lf 837755300651417628) (lf 2007229) (lf 2007229)) (node (lf 15101304989) (lf 801722103908155412) (lf 15101304989) (lf 15101304989)) (node (lf 8658034753) (lf 129749620686856) (lf 8658034753) (lf 8658034753))) (node (node (lf 5570224147) (lf 13086916672) (lf 1062970465587101788) (lf 5570224147)) (node (lf 11953868501719538221060) (lf 131948912214070) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047274567) (lf 122609103093798) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 8707754992490189996044) (lf 3457325) (lf 3457325))) (node (node (lf 85835946946058649289785356) (lf 1135026965952036954) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1062970471896088716) (lf 1135017065582329928) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974511) (lf 1004413780866187334) (lf 1974511) (lf 1974511)) (node (lf 3359067) (lf 103358119854116) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 9298167898639304491024) (lf 1335331) (lf 1335331)) (node (lf 119311441748167) (lf 12818087944) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084845) (lf 76972793364488) (lf 68727732084845) (lf 68727732084845)) (node (lf 89619861536784) (lf 846770192460890150) (lf 89619861536784) (lf 89619861536784))))) (node (node (node (node (lf 155659) (lf 1008895936393117712) (lf 7231970447087142141994) (lf 155659)) (node (lf 1053944578863022218) (lf 102258876825624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15034163400) (lf 860268902083624972) (lf 15034163400) (lf 15034163400)) (node (lf 141304224653501) (lf 6979616776) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7453250302387237781643) (lf 1008913530592428078) (lf 8707809066472044118084) (lf 7453250302387237781643)) (node (lf 7010609527555859234970) (lf 8265069172313467502620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 141302345474265) (lf 105013293416468) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 945832893064970252) (lf 3211529) (lf 3211529))) (node (node (lf 10182981046450943836164) (lf 1008916274136809507) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8486466157489772093634) (lf 1008908577555513402) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 109412288176133265261412394) (lf 1098971775352168490) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522875) (lf 118757188206612) (lf 3522875) (lf 3522875))) (node (node (lf 6936696433977169445004) (lf 79172890460176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1843401) (lf 8265123242996786741326) (lf 1843401) (lf 1843401)) (node (lf 66528306159701) (lf 122610043732050) (lf 66528306159701) (lf 66528306159701)) (node (lf 3178857) (lf 1098971775351734308) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1597587) (lf 102265520603160) (lf 118758665158698) (lf 1597587)) (node (lf 25841409253391) (lf 963880277192015896) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003407855771) (lf 891817738975625228) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 118759872757768) (lf 1007735) (lf 1007735))) (node (node (lf 5301723147) (lf 13087211574) (lf 1098997069622706246) (lf 5301723147)) (node (lf 12685107357) (lf 1008901980485582894) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 108858027065380) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 6936741460621285212172) (lf 3293461) (lf 3293461))) (node (node (lf 18143619751945) (lf 963883583041880142) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663051) (lf 1080977167783411776) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 118760075132988) (lf 16980517101) (lf 16980517101)) (node (lf 3211591) (lf 9002857866071852417044) (lf 3211591) (lf 3211591))) (node (node (lf 86441664369572614215221262) (lf 7379535378184181071888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102157552558725185994768402) (lf 1135030259721961556) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 129757339123820) (lf 7986667575) (lf 7986667575)) (node (lf 3277173) (lf 945863679390810148) (lf 3277173) (lf 3277173)))) (node (node (node (lf 107762072780933) (lf 107212853133340) (lf 7453367414664683094076) (lf 107762072780933)) (node (lf 11289920813158002606098) (lf 1080987063388209176) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718556701) (lf 1062926485121916940) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 118761349333000) (lf 2023663) (lf 2023663))) (node (node (lf 1224996691971784712) (lf 102265521111098) (lf 990907373722501202) (lf 1224996691971784712)) (node (lf 1441222253865320480) (lf 1008908577555300406) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852630117) (lf 129755190755364) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 846753702739410956) (lf 3178789) (lf 3178789))) (node (node (lf 12550627475) (lf 123158389325908) (lf 12550627475) (lf 12550627475)) (node (lf 1663117) (lf 1135039055815114816) (lf 1663117) (lf 1663117)) (node (lf 16040911055) (lf 990899682979577924) (lf 16040911055) (lf 16040911055)) (node (lf 3539279) (lf 9002956945263654748180) (lf 3539279) (lf 3539279))) (node (node (lf 2214830097) (lf 8265069165716397735952) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045637) (lf 105014769737770) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255266907) (lf 134153237332072) (lf 8255266907) (lf 8255266907)) (node (lf 3506557) (lf 1062964968028782628) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205138888510980100) (lf 1008913529384468508) (lf 118759873118268) (lf 9740205138888510980100)) (node (lf 30239992635415) (lf 85767544635420) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 882810540257738772) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 666609713215078412) (lf 17249050865) (lf 17249050865))) (node (node (lf 10134659219) (lf 123151745286179) (lf 10134659219) (lf 10134659219)) (node (lf 15369576645) (lf 131949449314358) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 120959097602086) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 8117513225325939146764) (lf 3457327) (lf 3457327))) (node (node (lf 85837127663780156267462668) (lf 1135030262339436640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 61028197556239) (lf 981894677983346760) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255348851) (lf 108864469794886) (lf 8255348851) (lf 8255348851)) (node (lf 3277149) (lf 115454224154660) (lf 3277149) (lf 3277149))) (node (node (lf 1400995) (lf 85765531074584) (lf 1400995) (lf 1400995)) (node (lf 119311441649815) (lf 105015977410568) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889492573) (lf 846758097832804360) (lf 70926889492573) (lf 70926889492573)) (node (lf 878297594512916496) (lf 882803388063301670) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1106053) (lf 1080953530431176720) (lf 972880885014036522) (lf 1106053)) (node (lf 7315218469) (lf 102262634922008) (lf 7315218469) (lf 7315218469)) (node (lf 51133398278171) (lf 76972189581324) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104127525053) (lf 846770192460890120) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1946296333) (lf 102265520603190) (lf 1062968272469459012) (lf 1946296333)) (node (lf 9224227823600260169882) (lf 85769960718364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345441441) (lf 1062972117538930708) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178765) (lf 1062926485121433612) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 1080973869248479267) (lf 1237015) (lf 1237015)) (node (lf 8486466157489704943750) (lf 9298167921729048674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 1004413779524010034) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 1098959680723779604) (lf 3440961) (lf 3440961))) (node (node (lf 8117414155484147122316) (lf 702640712344371216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1843345) (lf 9298167932724164952142) (lf 1843345) (lf 1843345)) (node (lf 112434676557187077582389332) (lf 115455701016658) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3178861) (lf 1098976173398310948) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1409359877) (lf 109964249595928) (lf 1062942977796407338) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 109959216431128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029609626) (lf 945860934504169484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 1098981670956531720) (lf 974943) (lf 974943))) (node (node (lf 9731956871) (lf 107214866481210) (lf 1062958370959196230) (lf 9731956871)) (node (lf 138551150198940) (lf 7600959373956556062766) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892515) (lf 115461539381284) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 972870987395973132) (lf 3490073) (lf 3490073))) (node (node (lf 1261025489527685128) (lf 1008919579315667022) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12175256455500754599946) (lf 119852807913536) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211051) (lf 1062972120223285308) (lf 7584211051) (lf 7584211051)) (node (lf 3457353) (lf 8117450179329202356244) (lf 3457353) (lf 3457353))) (node (node (lf 1564833) (lf 927820693310537744) (lf 1564833) (lf 1564833)) (node (lf 120410953375891) (lf 9298140915524447191126) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393833) (lf 120959097700444) (lf 66528440393833) (lf 66528440393833)) (node (lf 3375481) (lf 1062957271447273508) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2617319431) (lf 89620667170844) (lf 882808888037507132) (lf 2617319431)) (node (lf 1089973376418857106) (lf 138546787581976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12839492372788973043740) (lf 81370236092436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445859000902036996286) (lf 1098993765584617480) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805715085) (lf 109955995140131) (lf 1098993765584797778) (lf 10805715085)) (node (lf 614467) (lf 123151745286198) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 134148203995172) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 972885281047347212) (lf 3309861) (lf 3309861))) (node (node (lf 14698373275) (lf 1008923977362178134) (lf 14698373275) (lf 14698373275)) (node (lf 1941701) (lf 8043708267617806041160) (lf 1941701) (lf 1941701)) (node (lf 1974385) (lf 107759119622212) (lf 1974385) (lf 1974385)) (node (lf 3277139) (lf 990873288862040084) (lf 3277139) (lf 3277139))) (node (node (lf 4362346521) (lf 1008885487811330064) (lf 4362346521) (lf 4362346521)) (node (lf 12544308438262509879364) (lf 111063492976714) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599019) (lf 666609712007053320) (lf 16980599019) (lf 16980599019)) (node (lf 3408255) (lf 129756868476964) (lf 3408255) (lf 3408255)))) (node (node (node (lf 5033271307) (lf 1135014318951071772) (lf 1062952873401057340) (lf 5033271307)) (node (lf 11437512784544503480342) (lf 85769960554524) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778319) (lf 1004411578487455764) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 7748299120674179547148) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 131952334995520) (lf 12013723795) (lf 12013723795)) (node (lf 47834058006599) (lf 102260219052090) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738633) (lf 134153237332006) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277107) (lf 1062968268711362572) (lf 3277107) (lf 3277107))) (node (node (lf 121506572230805) (lf 1135039058432458864) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893198023) (lf 9298167929425630068808) (lf 13893198023) (lf 13893198023)) (node (lf 7718199347) (lf 945866978798223434) (lf 7718199347) (lf 7718199347)) (node (lf 3408225) (lf 129749620146212) (lf 3408225) (lf 3408225))) (node (node (lf 56628540203047) (lf 85767544340504) (lf 56628540203047) (lf 56628540203047)) (node (lf 135804116066455) (lf 111057050353672) (lf 135804116066455) (lf 135804116066455)) (node (lf 68726792364093) (lf 118757188075528) (lf 68726792364093) (lf 68726792364093)) (node (lf 89619861864464) (lf 118760409694246) (lf 89619861864464) (lf 89619861864464))))) (node (node (node (node (lf 1597573) (lf 107212048367632) (lf 7305793452179133595690) (lf 1597573)) (node (lf 4093943821) (lf 5637668888) (lf 4093943821) (lf 4093943821)) (node (lf 50033349713947) (lf 765688908842614796) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513899808129212) (lf 93465468026888) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537246853) (lf 109964249595958) (lf 9003002007648207601732) (lf 10537246853)) (node (lf 68723839311931) (lf 981870488727535644) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 6375653412) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 846753699786440716) (lf 3375377) (lf 3375377))) (node (node (lf 5838675991) (lf 109959216431139) (lf 5838675991) (lf 5838675991)) (node (lf 57729259986953) (lf 1008916274136809536) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1062954527366152242) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 6936741465019331723284) (lf 3547567) (lf 3547567))) (node (node (lf 270351) (lf 8264925050528321617936) (lf 270351) (lf 270351)) (node (lf 1080987069697294480) (lf 1008923970718318676) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16980549875) (lf 1099000918718709842) (lf 16980549875) (lf 16980549875)) (node (lf 3375473) (lf 945859281344233508) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483134469) (lf 119859854393368) (lf 9002857882564526833714) (lf 2483134469)) (node (lf 1071961176664260750) (lf 1080977167783411736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057755) (lf 118756651819020) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 107759119400968) (lf 2105591) (lf 2105591))) (node (node (lf 13892968591) (lf 102265520816186) (lf 1098997069891141706) (lf 13892968591)) (node (lf 516151) (lf 1008901980485746734) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 14497079332) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 9002776796880513089548) (lf 3490077) (lf 3490077))) (node (node (lf 6107144219) (lf 113262784872526) (lf 6107144219) (lf 6107144219)) (node (lf 14698537163) (lf 138546787287104) (lf 14698537163) (lf 14698537163)) (node (lf 7449960527) (lf 909834883244310596) (lf 7449960527) (lf 7449960527)) (node (lf 3244363) (lf 7748524305053594992660) (lf 3244363) (lf 3244363))) (node (node (lf 1564827) (lf 79172890787856) (lf 1564827) (lf 1564827)) (node (lf 1089990970752647314) (lf 9298167939321234718810) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1693419988264583272) (lf 1062972122370768988) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 3539321) (lf 108858631045156) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355835527) (lf 900827138327379996) (lf 8707755018878469062716) (lf 13355835527)) (node (lf 12685041813) (lf 7379535384781250838556) (lf 12685041813) (lf 12685041813)) (node (lf 16980353243) (lf 122605478920212) (lf 16980353243) (lf 16980353243)) (node (lf 8658067553) (lf 134154915053576) (lf 8658067553) (lf 8658067553))) (node (node (lf 1543675923) (lf 113260637044800) (lf 1098999269853921372) (lf 1543675923)) (node (lf 1663171) (lf 1008916274136809526) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 105015977410598) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 9002893890470824935436) (lf 3309863) (lf 3309863))) (node (node (lf 33537050976269) (lf 1080983768276009050) (lf 33537050976269) (lf 33537050976269)) (node (lf 1941645) (lf 981894675970031688) (lf 1941645) (lf 1941645)) (node (lf 1657386792662171752) (lf 1098986074036666436) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3359063) (lf 1098959680724336660) (lf 3359063) (lf 3359063))) (node (node (lf 6510092321) (lf 8265123208911926280208) (lf 6510092321) (lf 6510092321)) (node (lf 47834326425623) (lf 105012755791880) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 846753699786227720) (lf 16846250203) (lf 16846250203)) (node (lf 3539327) (lf 1098999263142838308) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9597722763) (lf 95668450885678) (lf 8707755023276515573828) (lf 9597722763)) (node (lf 67623924949035) (lf 8043681221830785957916) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 945860935041040404) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 9002677717688710758412) (lf 3227907) (lf 3227907))) (node (node (lf 14161436819) (lf 13087211584) (lf 14161436819) (lf 14161436819)) (node (lf 98531217785703672605851654) (lf 1135009369000771642) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 1004410480452206634) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424567) (lf 1062926485121990668) (lf 3424567) (lf 3424567))) (node (node (lf 121506840682645) (lf 702640708586242064) (lf 121506840682645) (lf 121506840682645)) (node (lf 1695945) (lf 963883575726997582) (lf 1695945) (lf 1695945)) (node (lf 16577880275) (lf 990902975072010314) (lf 16577880275) (lf 16577880275)) (node (lf 3514795) (lf 882798990016725028) (lf 3514795) (lf 3514795))) (node (node (lf 3959808043) (lf 95661806960664) (lf 3959808043) (lf 3959808043)) (node (lf 9076798002144061472918) (lf 14496292872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 1098959680723648520) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 900827137522073616) (lf 990900775847247910) (lf 900827137522073616) (lf 900827137522073616)))))))
set_option maxRecDepth 524288 in
private def p27665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c373475d8f761d723b0c7bb0ec11ebe3e487c68ed31f243b447078f921c1a372c7c90dc91e263ea87888d131f5434447678faa1d9a3afc7d50ebd1d1e3ea87468e0b1f5438246fd8faa1bf23cec79d0f5d1dbe3ce876e8edb1ed43b6473f8f6a1cfa34cc7b50d31151e3e185468f071f043c146778f8219da3a8c7c10ea118ee3ed863a8f371f7c31d47958fae18ea3c6c7dd0c751e2e3ec863a8f131f4c31d45478f36151a287c7950a1d12963c484a48f0f1e1c25247858f0a12923c1c78309491b363c684a48d971e2c25241af8d9606ba364c6c9035d1b1e36681ae8d871b1c0d746898d8606ba00ac68900291a1634280148d031a0400a467f8cfe005233dc67b002919de33b801485030af414043e188ea0f821f1c47507c50f9623a83e486e311dc1b8437588ee0dd219bc2d7066d0cee16b833a866b0b5c19a43b385b20eca8cfc471090d120e2388482890b11c4242518f83de463a8c5c1df231545fe161917ea2d319248b4515f8586457a8abc09d22ad45be170916e8913077424445498cda152289ec587227944061699100a2430b54890423f858a08fa1bec47f06f908260f78208841b07bc106420b83de082a218c47b08610d1e16f834687730b841dc429785860a5a148c2c305210a3e161828e841f07bc10743c185c20f021ddc2e107750c5616e8314880311f420043ff88fa0ffa1fec47d07f9095e0f88256842307bc108431785ba0c5a189c2dd06250c3e16e830e86230b7418843bf85c20efa1fcc47d07f10fee23e83fa893711e424d443988f610e221ac47b086910ce23d8432886f11ec21b516785c2459a8a8c1ef22a1467609a919b8ef21ad63dd86b48d8b1b140d75199889245ca8cbc04505d51d963bf87648dff1eec37f51958b360bac8c9c7290f6146460719174a31f08e4042820ca31b1abc3d840bb817a02ec01842eb85a60baa8c5c4710cda121a8c2c29d230946268c483cd07923cd28c4cf4707aa42221dec2e10779461e1539185889645ca8c1c3cd21154606332844b22f2074c3c0816b0d831c7c360517383be45ca213c1450ba60e84213517f8bb60a428aed15d1f5e3c2c1e38fb2891711c4245517d88fa11e42024f53a12a3d4c1e890daa2f71de43dcc7bb0f7145e623881d30896121a869cf5b213e0f2c86951778c7e191c30c517585a60114086914505d50ef62c383bc94cf458c53b829b14cd41ae23e85b3060e0ffa797cf2f20d60f2c82d43bd81fe0ef250bca270536285a8b9c4710cda121c89282cca2e3012436d429385860a4a8b7c0f5077d45b67e483c31f6145ae23e8479081145a632085110c3d459e23d847d0771093e0f6824ea2cb0f2c71d516385420a9c57e516185c203d41de515f8bb60a4a8aed15d1e1a0f0c788515d87a20f2c7e541998cde06628adc2e10779444603887938f261a4e3b986928dd744443755159815208da8abc1e1056611ac8a9429585860a528aac2c30bb60a528a9c14b0329454628e808d041d453e26584fe8a9b15442a684c285cf0b4c17350aba156425418f907aa1570c8418e90aaa29b279404b8aa493fb27f404b898ea2970c8426582eaa29301048a3c4d105d91ca63b987288d5f1dcc35751458e561ac638886b09ccb394473283c91c79450e8a183d3078e395a8a1ce51079a39928a0c53d058202a411a47a18f8e1f243d0513f8a7a149c2b042cb8cc20b2a244c4710cd21222379c7c10de544f607f83c084eb0afc13a513b8d1e1c8a2a4c2bb0a9144e601d82e8a26f0b7402f80bf062d44d638991338faa1baa898c7770d771f2435d512fa2221d1a896c5d70baa130a895c5d908c6187a894c13f0851449e29e8562a24b1c6c3bec77f0ef915260ef82ce8333152432b4197832e06c40cc512387aa038c08741f3899a07ca890c4eb00ba0c0288fc06f223b1b44347c7c30d1d446e2ed8656a23319bc30c511783d207ca88ac0070e41443e2f883d30b394436050817302fa0722885c7250f331ed43cc51058be61672341c6830f5e167239dc73b0f821c82880c4d5008a0f541764fad83a606bc24386c30faa1dd2515c6d50d5b1e7435646e18b821b7635b877f0f791b6e04180a080d303c407781c880030004034835900d200ec01c910c8c47443c36d4069807600e401a9100800302a405580690c460d64000467d88fe154c1be400984363e22000c03b00720024001834f1f5a141419c873d0cfa1b740008f688c470d6437046218c4218f431146e1807600e47da468b8d161b82399c6df0d0f1dcc3994069815201a403380ab007200d4740910500021b7c3438733221628aa889c63b0ac61f4c888c7d50f3d1cb636e87c30e7919e63e0873a800f19e43964001800e000427481f8a21f1f043c7510d86be3eda3abc6830ead442e00480012213139c17f47918cfa1e4237bc6830ded1cbe33e872e945700ec01c80351d123a2c1928e9114560e0420751078e7e1ed43aa42f385b60bca882c039006a3a52881c7c30db9440674483571d2d1d0e3438742a1ff198c2de50fd8f821b6a7d6c3591f5943ee3bd86a58f4e1a9287cc127025200c287bc0a9019d43d638287d50f890b3615d82cca1e706cc0dd8194a1e306d40de81949c8b0c6c1908e44a1df191431e814b0525375e8778dd7006a00e47364dd7a1de37b401f8dd6a1df00dc01e80431bb1) (q (ReplayFast.packedGroup 6 0x4b9666f92e1993a088410992e0a5c70b0c16292dca5c333d466d92df85860b1490952dd8106082296dc31f09ce4b6602c8300945728ac88b52d7858a092296ac3e722c14b4e1aa8ceea5a333d41118c18a59f15cc2cd516f8afa45ba966c53d0ac14b2e15e85cb0f114b2637e8712a58f19ac8f1c1db23c516160ef81dd136d16062c28580a58b172c2ff52c38c7e0ffa915c0b5245549ae0ee80ab24d6122a960c09d03c2065288ed11d222d4afe02b803b00e244ec17352bd83b204d435a877909154aee0ab85e10869499e32f9266a573470c16752b78cbe10fc8cf52b583c6126a921c1dd248509de2d7812504ed485e15681ff242d4ace226816ca563047c2d583e2a55f092c956c58b04d94aae29d8560a553111c2228baea35f074c09f8441235d4a9e08e85ad04ed44fe2e4913ea54b076409b40f981fa03e40e452a3832a454c0a4820ea3fb19940ec91fca543052c157818ea53f0b0c0a581c8a53b052c14a4341829a0d0421b529b80d648ea8dcc1df0e2646e294cc29b252f07fc8ed529582560722949c11300614a46140928b05994a3e0ef81ff0536174c0a291b9251b0a04945c7070e294a260419286a4af495c17452878a2a0832942d135046945561599154a507077c8dc520388be480a940c14b22bd49fe23481e322a549f638982cea3bb05540ab91dd052948d63c49234a4f702ac0e787d78fae49e687d80cca46f48dc066527783ba47d4067527580ae07ea939c06b026d49c628d820ea4df074c3eb526d8b9217fa935c37324d31d2c3bd51a188924682933d19f227344e42fe513f8cbe44fa932c2e105be10ca1a1c14b032505561a18155086d481e04b87de8e93481c3a452638d8e1d3a360c6c102d9498635a86c2a343149c8d0525f80ae13a4884525d8d8217f292dc049014149663c88784a4470dd41b984e724460cea92bc4ff24ab1e4439152538c9a187a928d139233d493e35a8717059d49362778314a38f17648e3524b8d7605b2924c14d08ba06528eec20d041214748ee52478ec21de20b4c10902d11da63b48776a48b0b340b686bf0e35490e05580cca48347dc175523f81561f7a3afc75f0eea122a90ac13d24291bae3758560a47b051c0a48030a42b0a9490a523b823a04da91cc57d22c148de35286c8a46b1e7c2b0515582964552919c1dd091548c68fa80cca44f122c29e80a90eea1dec89986a50f4a450491380cca45f18fc323861ea45b19c42ed861e8b6316c432b522b8a8a0dca2c0c5810cad48a62a28234a44f08742b0522589fe1e4436852238e861b2a910c5d908b6187a90fc0a90a7a1f7a90ec13d053a05b290dc2ab0595452e8a580cca43302a40665217827a48562e58280a4271454105521189be0bca907c661241b0b342ff920b8f5e1c52904c1ff0501481e3b083e4a40b01ac06752038bb248060a691c6a3ff040c09951a5a34a15828fec48b233604da8fdc53d23c319ac8f051f9a22e47de36c872aa3eb43ec24551f3a2661a7a8f8c0b506e947be29387dea3db11348db51eb8bc210e28f4c109026946de0e98097091246dc3bd81a50d4a03328dac53b2369479e0558375063e158a8f2c0a923c70b348e180cca3c3472c8efd1a70ac147760ab84368d8b1aec36246c18d821f428edc1450ba60a028ecceb7044640c28ebc6bd019947568e182cca3a7053421b51d18a760dca214c5c90851471e19f8436a36f074c8db51a18cba471c24447c78b961f1c29e81ff0f3e44cc38291a10469473e19f91cd82ae178421b4565821205aa2afc5650c52157a8e5c1d12391471e3bb877b0f5e1e948e351c98cd60b328e3c5ff0c6215828e2c1ff0469470e353871aa383077c8dfc66d059a46f638d91bb8efa122a115c2cd04561b9c38c51b98cda0b328dbc489226205b28dac0ab06e546ce35280cea3631e942b151af82da46b6898919ea357176421b51a98a760bdc1ba51a78e3a1eaa8d2d1590915468e35b871aa34306941405195a33e45663be87a8a2971d1c34f42378a8a08da35ec6a50d79451e3ab87268f431e842ff513fa33e17fc89cc7af0eed44a687d80cea247006c8ad510f813a0642886c7890ee9442634286ca9f5b06bc3c647df819a15843eec6a90f551f6e26a91948ee717243b947d98156033a3ebc65f089a467a3eac1fd05011f4e024910c8f9311c47d644878cca121a3e3c65d227d1f0e267910e8f83135c882442788e6109a3ddc03b229506662eb81988f6b0b048ac42cb85760b2a3d3c2d3228d1dfe16991388ee711cc894474d85aa44220f9c1e903e51c7e0229122859f0aec1674235858208d219ec2d706790bee16a82fa86030b541804277857e09da0fdc1eb03f507e60f581f8846f0b0411b433985ae0ce2128c1ed04a10b2615d82c8858f0aec16342e985a60ba2172c2d305c90bb616982ec87630b641d842fd85aa0bf217fc2d505fd0c0e16a8302875b0b641d643b585b20ed21d7c2d9075d10a6239842886e711dc1b9442588e61092363c71f0d8d1c7638f871c8e1f1c7c38746b98e3e1ae2354c71f0d5106be3bf81ae8d7f1dfc35f47118efe1d32353c77f0d4d1ade3bf86b6802b1c4400a46d98e221b6234ec7110d391a5638886948df71c4437d46858ee61a1234dc7730d351d663b987588f4b1e9c3d2474b8f4e1d2a39bc7a70e6d1bbe3d386ee8dcf) (ReplayFast.packedGroup 6 0x1ec41b2800506a2303c6328c61000a308407184d9008e15cc357c6af222d31e690d86890e2531961ea8c6184ce31421a8c2c325a60d4463283d107aa346c6888d2086a34b4c630835118f20f446474c79a5a631841a88c8f1b6e0f5497b8dce86a330642748d051a46322464c84d9008e0b4c60c81eb0ae6445c36787830a1a0d4463c4d23879e32661338c989a0b0f441ea8d05031a099c6e14d0585860adc68286150c26085c6dd4d0d83a24912682c2c3056e370c30b82171ba5318697182c318c20f441ea8d051a1a34460c692f48d5f0b0c36b86d50d5e1e7408792eb0b3928ae515810e98d703b42bb83b28f630d9400287b11a46309463592e319f131ae63582171a6931ae635804709b2344407191170d9e2fbc9978cf905a630640f580570cee01f41a98d288f630d943d88a6883ef30640f582c3058a07dc0fa86cd0cee1404039821094d3084c1108c1d25be31323d8c3650f6229a41108d5894d34cbc96847b1a5a629a410987b094d3084c97183d106ba341252ec32100e11ec69718c608d5b1c743df4365800a32a460a86ad194a297462a836504d2335453484d50092329c32682c30c8a09ec3d880dd25ca04540c4861d16254b9616185f5198a062453082ab15ed1ec613d857304a21bcc3d687b094d301241e483cf196e331407a93068f6316742f285f5198a06243d84a5d994e32940db81bf020609b452e815903264b8c650821b199e184453446fb8df61b32534c04501c64cbc26d8ca10b4609ec2b6857d04a232dc37c83cb25c929766538a5d07a229a46624aff8cce0b3a534d2e3194209ec10d87b10c22333a52ecca705864b8c650827b14c20a9c57b47b185861ec453482a914b91ec616182a7055a2bfa356c0051952329498182c304ca099c62a8cd501c601142b986ad0f621abc087815925f20ada356c4d5008a0b0c2ce85e5056e0564356810ea5f333542b984d5008a17942ce92f90f614c0e132826718aa0f5466a510584ca31526c8c4a91aab12e42d147c188260eca356c6ad0e4e0bb2130c68b0e5500163e08c15000a33541308cdb194e4b8c650821b199d00163e08c15000a0d969718ca0800b1f046548d55182a00149858c550586095c06e92ef196e0f242b8933306ca333c8828259194d00169778cb7079215c425c8d9119424c0c667800506c9441e33b86aa86cb0d941a98cc5196201f428684130766441c19d4005a606333c9778cb7079215c4002931518aa097c65393390e4e1e742ce85f506ca331299cccb7266f0f24176530389723644650930318aa097c10d8ca6a6074bbc65b83c90ae24c0c3d8859d0bca0b0c2f985f1194e33a46625333a6061ec2987d0fd03f135563e08ca90996332a3e0c7c109b2135c2698c291abe3564130932f261d1f066aa825b0f82323c99b804726654cde12e8dcea66b011c88b5333a22e1b5c981c729220135563e08d54a20b0f342b89104a5a3084c67d51f9a5a21eca6c8c2c3058a4c0a63fc04723f11f0612d87c125de364463f8c0f26660f0c1ae8c88a667011c998c1f325ff4be436b4d918f82011c0f986d70e520b4c9778d91186e0f2c3dd8bde9b23011c0f986d70e524bbc97f82ed07a20d746c852ff8dae1ca41e582ec8f8330a43e081f3008631bc971825f261d1f0661487c125fd4cbe16182c50a2a4c0a3e0c6d50f3a1f026a1c0d925ad1f063e0825d1abd1f069778d430ae2096412d8d2318de0f343e0532d8dfe1a8a995c07708260cea994c0c325ad4c9e037879309f94c96614821519f54c8e67d821725ff0d7c6ac4c33983a4bfc619532186560bca98fc4e709f94c761c78408a63715f48ad5319a22e47de8fb82e8a62f12e4108531581c6039465292ef196d4c4e01d82eb227601ba988d311099a132c65453119aaa136466547638642453a3a5c74b0ec54c3e67d82131a454c360768676a6170b0c0798256a6131b7409a5307831204528c8c3d523214c1602c8070a483490488b530381060842980c6cf03e54bfe16182c50a3a023410852fd8e561b640f952fb8eca1e32979c03903e5496692c84fea5cb1abc0875225807200dc62a51bba3761c0a67bc4cd244a07ca67ac4d7222d33be14e917299c311dc05a81ae99bb1cbc33d4c9d89ae373a62dc7590dad306664e8cdd1832316c670822306ae33d266ecc5b06b2338266dc2c50ad203641244c5b99b633bc66e8c5b25e60f3c67b826b25c94bce64e92d3808e13648fcd1f905d94b4636c911685f7139c17d4cdd99ba4b4467b83d519c20f4c96952e180fa143419d52d184ce4b9266fc48d080d337666e8cef19b7327416192e125a2337c66d8217042a33d460c92e98c2e33a60c682b699bb327402192f319ee135c88b92f319ee337464e84d719d2010c36b86d50d5e1e7497452f399d2327402192fb19c24bcc36b86af021e058c97e52f3993a010c97f8c9d09a633d49688cdb042a4bca97fd11719394bee64e804325f54bf61338cdea5f7136497d86d7222d4bee64e84d900864be639482eca5d3043c2ce85e525d14bde0c682c325eb185415b52eb82b24baa968cc9d25c64b7c96852e982b20b0c0b192e8a5e70d8c60c52f18afa168a974c2b719bd33762b992e919b933a607280e319d23374977c2c325db03fc2c38256a5d7179415b52e9858615b42b8825701fe33a2973c48d081d))) (q (q (ReplayFast.packedGroup 6 0x31c7d6463b8652359a2bac6b90f3504ce93081328247097c17c83a306da01046d484cb07860bb40918cd90e561b6402081f282470be412f83a306da0f0c0208da90246132c998450f815649da091c2f904be0e8c1b683c31b52104c23d812317d60c845af412385f2097c1d1836d078601046d484cb05da1c843a887230f22127c18c84ff1b5216e42db84a1179a048c5f5436da5f236a423c847d1a82358c6a384c90ae20f14287840d0aea004c1b68cac8027104c16b932b0e821d0c3ab86cb00260eca2bac4e919c90db62378bd30a1236a42db85b90a1618ec3d28505093e00fc18c83c50ae213245f981230ea61e442b084fc82471424237850b0f1a1d943be8319082601dc23c847b08fe0eb41d9800d024603ac1f2857509160db45c7457582ba031c34880988a1f358c97c8d47078a104c1d443dd85ae4d7c076868087470e8c6a643a988f62e9a1d2c41b08323eb21d1c2f904be36a4265804107460bb439586d903e6330a1d1c3cf1b69097e17c825f007e332212fcdc71b52024412f8367268e369212fc25f06ae354a12fc50f25f236542b883a30992360403b82d707920bb439087510f060e946358d1d1992087c12f8d32874b4be46ca82d708fa11fc1d4833116fd0e8e2748cf085f302446d492f718da0e8c17c82d700ee0f746ca8d53099601041b3850f128a301419082e90e421c8c33c879112960cec1d285749297136c24f8501199213f410f85570a66184c69949459b5231b41d182f907ba354c02084cb25ee365403b82ed0e421d444a58c6b1289252e28792f71b2a0b5c1d4894b01da25124a5c75125ee36541d88577128b098c68e43a9875215d633b8cf100ae3012287c1e919910f76048836707ba15d41e184db195a085410f8cff0a1e349a2bad2f70ae90f76048836705f24bdc1ee84130aeb136c65d821f042a34b4680850f8c2615a420ac5150a650f76048836709b60be403b92f7082a351c265804105da1c8439386790ede0cec28083dd08ae17949ac4415812206e40e0847b082a09ac0ca8d2702ca2a4220ac47b01220be40dc81c10996010417687210cf24cac1ee894515210f7617c850908f211ec5d1809106ce147c0ac815d089a4cf42978ba5074f19a48d242f9a5ee35e46c08d41099601041e182ed0e421d441ee82f918d6098c68b42f99b024bdc6bc83c31b12010426582ed0e420b6423c847d08fe10542ba8b9f1706252c1d383a9015e35f45ce8d6709ce0be43c186770a7e01d41b987110a1d2e7623c832916c20c845fc45759b0202440dc81c1087e11042ba8a99128b09ac0ca45758c2634ac10f8cb487bb024428f8366874736a426f804d05e60c641ab832b064a0e4c1c88d7d25ee0b5c03b8da51b1e0f746d78c011ad6141401a805909ce4cac2ba87450e620c041d19363002915d639f935c87bb01dc23c847d08f611fc2098ba3170225145ce89d5174a0774055853b0cd235ac16b846f07ba2f746d7848b098e14143ba87470f1215d4911536383d2330a636d2f7012206e40e0847b191a31f40c88c83082631b49b18a9098db31f464692f71906104c23c847b02ca31b49b28ba3089a2ea43099367992e088c62c5365a5ee320c9b1c3c318e64d869a38c86a6bf104c635535d8a0a4cac1118cbaa6b7145426d861326b315a429953578b761ee43c546918d2201ba9aac05d09d60bfa340c7570d014d4e0b08996a6a345ec2e0534f823e076432f919d233d4d3639d87a6a69714143aa87570e7e1c9c19d80030f4d4d262f88ba8a68f0cac8be534589be4d0e02693208d071a0c3935341812206e40e0847b020605840c88413078e2a4299fc4b907814cf623c847b15322ea42208baea67711ec23f9339811a14741a343df8c2a11b21b6c3df07ba0db41b58fac8167008405040af815e02cc33b410d821a46368c6859ca66b187c942c2670c3136a623c847d081236a2914c0b524512ede23e847b087e11245ce4ba188fa11ec5d0843d176d1a6605a854525091a4634c8690a66719ac29d81db265f46c4167530ba2b2158a983c66b059146c68d88718a6070c6423e847b08fe36a460084f509ee0c8418f8d4d1ad60c441878ced00a2008401184b1096607ac1a383c11afa363c1aa835706b20b5c6d28daf1882104c282803500ee0cec3a28743002a1b2c07280ed0ae2321c68c82631b694be623e847b25e94bde2be9166a5eb03d41dd4c658ae6038c17587210e561c9c37986b118c94bae170913ca47f075491f52e98ce211a495a52e595324b4621f8a90852b17840ab8294a41b19842e4920ca4ff11c42248595090e45ec2de52458562457a88dc66f2235373e92a84fc9b8701740fc4db7842a38826afc4a10765353e2ec84308d5f1abc1284439829a10e2694c4e900ae07e2691c07706713486273831f00b20bfa19cc5050671346e27492749a2b139c18f84fe9a23440c33d4d05891a43aa67dc3b119330f6c2054c8f856649fa644c03f00723782534ca6904d63092637d1030da131963ce82510e3e0a942ce4c6189b24cd23d8c667059a1ab42de435185864ba2002c7b106a200146374c2189ae15cc88b824f0d5f1bcc367400586ca00146148c2125c633ec1e98d4f031a0f4c6a782c3056e185c10b8d58800b001468a80e30d5e15cc61046af8d5e30861338d5e8d5f010c26b86ae86a3) (ReplayFast.packedGroup 6 0x3f8470883211f6d471e0ec8cf09b1b19946c6518b88be18628bec157052d1b862d686e119d545d602b8d808c4713a4694862309f9446e33381d722351ab60eb82cd0d5a1702734cb3b1cb747045d54e459cb6391471d4e4b9c9639a418d8e42a2cf01ac732514f9e722fcc7af51498b5a04747d6513f8cca44f60ec848a8167005c05951218dbe1a1c890513b863a360288dd2a725920b326b5c6631ad5441e01b8e069b9f0a141074dc783ae46fa6d2c31f064241fa3c9c79300dd367601380a09b2b34a478e4d8da6a2122a6c4c5ad0b81360601d806f1af344ec3bf4d6b8b5a15762ae85c11ad31ee43d14d678e52031a685c5ad0dfa342a6afd107021d357601d83211a83015c69483df00dd34ce2b980e304a134766e782e89a2f09841744a8b81c62a2a685c7b70b790f760f683dc88af0f0c22b4427887a109a680c43b268133fe32d927e99e310fc89f4ced83a64aca675c1d52535339e2f091dc8f8f0a8c3e34ce583b647923b4c4410ed11a7626d869c8f830f1c3e04a2b899628aa670c2c322352ede02082ec97432edc5d04cd985823382669c441255132d60ed921899470ab48f6448788e2121a284c4d90a11325e15391ca9913011c644434188c20d02646c1d1243531f60f1924898ef117c8e34c6d88c24802634c2d322911eee16987ba98c7052c14b40c78996031a13ac5ad04e910d60a6843498bf01841884c59837606cc0c84c1388c20efa5fec4ed06252fe602f81c897e70f3c1ea8f5697d7038c4a54be589d207e25ecc25b04b2064a5eac1d702692f4e0e881db03ae25fa22bc41326be115c3aac76d0ea92f3629d80ab0e361c6435387110f4a479c067454b8a96130a5e5c5270cba15825d3c0ab0a760dd25cfc083041d2e7632086490c311da609f8a96884f109c3b4848496ff074c0b54a9783a605b2548c1d1012e02ac8eb921c951715cc127475f8cca07643af92b094570c6c8cb47c181ca1f024a5c043145525169728a928f33136c28a869c8ec7104c6af932a8ea74bdc1e393471b1d1a7630985328d23061c92d46818086445a31dc3cd0b35173e02282eb0e421bcc071824f254e45d22bac4e90a1745ac67644a18f3214aa20bca4b054628421efd0fd0d190eee023924086db015c27f862303f1097e041820c80b70154609805b06be325a02dc05518260eec6d480551826097c02d83de84bf31640f484a1082e326c1b68da904be133416b86cb0e524d846398509808e0ba220bcc5900aa304c6d483df082e133402391f703e5128e0239318882f016c20b84df18e51286282850718fa4cec63144178632016c63983e180960bca1efc35918e50eee1a78c7c86db11f423d85710ae6320c9758c68831736242098d9c81cf091c299405580aa0d340c580e706da01521d4c447089a2e8a1b6d33b043a328a180d255229d062e66980e780aa4cec073818a85ff08fc124418b8446085468540e7869a0152063c3210efd015617f8055018e0ea40738d37043e334a073d2f90602062c1aa8da91aba0db466992fd01cd062e0c5847908f60f7a1d4c22307510c061aa803f06010ea68b58cc2874713a427e436d899a132c6564301808232b217fc35b00a90be628a820e81cf0ba4073831922f904860ef866d059e44948c540e79a9a36d499b8d8e818f01541ad936680b70c845f24055812236a40dc81c108de0be402a8c8d18fa2f2c0c88c9b05ae01dc26480e718e601041e782ed0e421cac39190fd0cf21a5434e879104be016c19d84a30a12142c62f8be500ae0c840638677229e01c40fd81210b6e16e42ba813480b7097c1e784c900820bb4393879d0e42001c16b8bcb08fa11bc23d84130832320c170913d18d207b42b992cf0b6e16e43c1850906621e343b2830107c20f8c18d805b05fd0c0623c847d08fe2e342208a8a84bf13a462f412382462e9a073cc9b1b52039c643415b8752048e5d68441152d039e26480e7190615c41e2832b02b631dc273812282b711f423f830f09c6048e00983570a0a325a073c47d08f6459c1dd84ab00364c8202ac25f05f2015407392f9268e36d4325864308f6363c1e2841306ae18649a48dae81cf4d1c6be405584be0be46d483a325f20db416984cb008201540738d791b1a0f0c2b882ed0e42048c3c181e91969048e2748ce681cf36a426582d325f211bc03b815b17b2367c07383cf06421eec09187210e561c8c87e86790d3a1e4419d80c719d613a402b8d1b03f24afc27f84fd0b5a14f408e85b90749056e02083c326561cec17640e7a5f22ff202ac25f05f20e8c1b68da925f2127c0738d791b3e01dc28285090a1636745fe804109960f3c17687230f221cac34a8721000e4be45ec847908de11fc1908055018615a41cf83291ad2016418084ff00e216dc2dc92fb256101561e781230082132c176872b0d3a031c19087230f222f64237809902b61d8c98985b70b7201547d641238642132c029863a81cf128412f82f907460db40208da9099611bc1e182ed0e421cac00387510d3a048c5ea8d8d17f20c8420b83b3001e003407380eb0b9e14fc063815d0c770314989415da4c60dca063c04102ba031c04c45cf88f611fc690863b16ad105e1908bd50082132c1e182ed0e461e4439090fd093e11bc2e7841719ce015c68d81f9257e13fc98984fd0b5a14f408e85b9018a)) (q (ReplayFast.packedGroup 6 0x4f9e7e58f11079a3f7a9f2c4d51fc54f8e02b80591ed54f8626690eca7bf0f2c4a553db89a2132c7f053d1899a134c26c90a09c4b15c42b98e24a7274e4c6f88df5079237fa9c9d39307aa0f2c72b53939c860f3471c53758ae6167299ac7210cf20cea94ac5710b39242614e9392896b244448488d9230e21721fcc4b5266a0e4c1fc52639bba085c6ec51d9842a40da6dbcde91b6e38427f5c057223d1b0677b8fd7042a40c232ad3db042e47621fcc45f048e090406c84b527a2030c32a86530c9e036c06a838506aa4dd4360939107f239149318feb0a2e0084013808925293fae9ef8feb27b73a4410e8f869fd74f6c7f553df9bca087470e53db80ae4f6a7f5cfeb042a3a929eec4d3098e3f529edc4d3223f00e488f9116a7b33edc812821320b14f5e1099070a4c7425c85690e124c639729c8cbfd2722008c1df47db80b2015c8004599808a0f543ed45878ae2166207fc58701fd4f560218df0a7a7134c88b53d1872e0e4c20753cfa79e08741118f7ea79f3ac410b8e88a79b38d483b8fa720b24bf601d92fd018d4f169e28a72a7630a744644a5f94be29ac1508af2a1534ec485453358c92190499a53cb8cd24c2a8d8c66b2362472a9e4c1ff0eea4f1e8999228a78b0a8457c4a5f854e0a6c52f5393827a3432854d0a927254f0e76782231f494f06768901d042a3e9a532c2a7053629929dfc1ff24514ee695984f926154e7e27c8562a723193c276812927291b0632a86530d814c067a483c91e6d2dfe09f844116fd4a4e87e9300a4c701649c851bd89b245d28acc8710882257a2c4c6490c9e1622503c66b059d1ab68ac855e896b144412082470d5a03641c2839707260d6c25a939f0aaa13b450382b52582065c8798149028e044c05b8030940f147c29a929324c6281c8548665234a46f29b7cedb1dcb0c747725293944e2d345a481d9074d46f633291bca4c714d493151bd95b229d49b78b3a940f289450d8d6b140d05a60e681688d5b091c12085110d5a0ad406a80d9070a11ac96084b5273e155487981970292051c276806325251ab61cb82470482147c9d8838507261ab43368aeda37a1522356c5352772199c16787170e361c6435a87110f4a15845b98aed1546293c5628b930b5a047415391f10d5a0c7c09b53bd854e0a6c53153bba34e47229dccaa5054e2b1c5e191fb15494dc68bf937122bd4ede10a8fd2a76b19ac2b053b396062dac94c8abaa76342a40eb81d113f1499e2ca844924cd4ebe20088e883f701740fd4565889e15929d6c10302694dee9bd9214a0d741ac26151d388ba474a872c0ab01522af2682cd0521c94eae0eb81cd13254ea60ef848aa74f102419653a58f5e17e207fc0ff077d4e8e22d8618a49301749244aeb823a2baa3a4c44d0e914e8602380431e694e7e25b84bd0aa94e7633382cca73703d408a53998cca199c5a340b7816e018a356c6670d5942a60ef90a8a72f038c33b50a983a607644f8506fa126396418e90a89c5f41bc82983211c5d4e56276830ea71b129c9c64add823e047456e5393944607345395391899636029c7c6670cd62de2931cb47163e13e4931538d895215529b6c4d11b0112d625a936ca717427c874831b216942c627c8e61010342c418e909a80ff020403f81c8a713017c18951bb8b560bdc8dd83e48a2f145c1065387811207229c2c3211bc94e0e0138114a70307bc0f888eb22fa22d29bfc11d15a94df6333816aa6ef4ddc359537ba1ea4b128d6c021062544c622591308f93110409f87c899db11348d68cec8b7f35a42df416b854e0424222816aa3d3196c0e681090b2a4dca8c0c1cd23d11c0e31381a30e0516262cf85888e0704248c046b784ea1c0c37e877d0d6e1edc243813507a616f29bcc7110e3500960128312a6ef04fc3445375896612e42aa416b839a05ac16642cb8212075c155844f059605ae38b871b0d6a1afc0b55373823a16b4984537182a608328f2d1e50d854dbe08e8626a6db12ec2aa536b83b233fa9b4c5110a6505ae0b581348a97153c2a553678cb616542de536589f236221fec049022904a61fe83f902520c4a9b1c2e105ba0fe28cec1f105c2161c261462783b204248ce91788b873efc18e8fb48b7f170c31385bea6c305341df535f8b2a17f29aec0c103914d4622f8436952f2a5c24252eb87fe4bac1fc5349810a08329a0c11d15b54cde0ec811d226116be05a81250b5d4946197922a8e93494496245af85ee16bc3a4533181ca252a990c10902dd4c6623191d2a6134c242de52fb8cca122a898d19d09092a5e8988a969ad713e46b55121a242370a3a4c74906e91576331855ca5d7049c1df52e5823a09d2347c68f0cf5054621b843102a2456a967c2f7259316ac1f252b38cd2122a954c11d02694a6e3348482a4ff116c21b51bb83520dd2855d1bb254d39168558e44a23b0c8418f8faa80db44740364cf789ce33da93bc04705d91e4e02c8793263d48068039201216d498e5a48d6b15ad49569308134a49313ac181524182ae053c1df46dd826e1b742de5223a1fa370a90ecdc3243731bc88b520198de370a8fbc039007e37a28f6ceff1bd20c7c77351e79cce428418e90b6a1f7077424590fb0191370e2758dc28d8303e41df46af827e1b0493641718ae61aba0b7c16f033605c20b5c1a302d5479637f8274a3bb) (ReplayFast.packedGroup 6 0xc8418080c68a3b34843998d28811b023428e820c997f15fc1df4c3d83a2281c38d86a703b602ac357c097019916c60ed82a7012e4752065d1c301950d8e22386ae86a30d442d88c3c86a34b8c6818cbf06a230a410b83631b550d4617183511a5e16c413580048b6316c46d592df1a06085465f4d2f9a5e36cc94453cf81ba0efa944ccbf1a5e16c46d582c5251230f26d9c21f197d0d4665f8db3279e0d426d0c3cf176d0d4665f804709b216c46d58c3d27ca34bc1a88da118c20f3c97f53e58b6236ac1629289a512084c68153cf8b6236ac96f82151a0516c62d88d0325c630f41118cbe8b63085c65f419f88fa16c2068c58104ad032e065819f01a14e1e33187170e321ee43d2942d0b814c9615f811d0d8d4c8e7e983d31fb14c2e330813f088e3432647c5db0ce2323c159928d86be187a8e5c29d239604f494646ad86520df2231c6ad09110d4e0a6931908c644ac1a98194a52b162c30e524f841202149c352278a7a4426334930b285d42963349226a04b075c92743e581da0f92534ca6918293af674b82131d7936fe26593e49ab3429483d4d5383de08fa688d3cf204a3edc10a8edc995334440fc4c299952354c61492e32645354e654809104464c9496f8d589993075c0ed898a8b5f15142d74c05980a3322623c1eb221130166028c470946354a602cc471aa630141908da8988f0d64623822306ae36fa8c9c3c9176e464c94a548189ae47e494a50a5a15e0f2485243b38ae20eca892d42f224a281aa3fc14d03c611740c95377a6ee04d2a3ec7d10bf551ee2fe920b27390d162ee84c3068a10daa3cc7b926cd15ee27c85ba886b15ec2be8434a8ef055c2f082928fa31f4438e82cca4bb366c1e58d5a8acb113c92e8564a3d7055c8f5547588e611c45d145dd8bba177c2615473809a0bca8a3c4d5228d51c623b847317014e0e00c9382a8df11dc2388b82800711dc2398002a8db0f3c6d1546b82c251a63a094678ede114aa32c72f05f5518e02094510e760ba2a30c47708e601f4286833c860b11dc239847508e22ed41828b8ea893514ca249454a8bf008c08a545da5aa366aa2dc47308e211842338b6a80071cc4003873f0e420cdc00182e8a8a311dc2399450a8b30f3ca2ac47308e251528a3c3c905d6451c1d6c47308ea15c41d6475588e611d42b883c528b21d541d6545988e611c42f883c508a1515e011915aa8ab17c4228545388ee11cc282833485f711dc23a82faa8a301dc19b544fa28e0ebaa26c16108a50ebe239847501ca0ebaa25c337289319e43b5506b85b60bbc8355247800e4b6a8f2c05905f90f962bb824e8677141419d40e1a566491c1f240df81c2037c07191e4a23b0ad4310501fa03e408c18f8e188b87512488e85c2a893383c703831b1c1149c614392708aff160c2bf8656a88f0f147d74fcb87923f2a788c3cf07aa3c4287ad0f5050115e62bd85790cad51160e782ad012e05b2a21c5c9088617e2a20c1db287f0aa41665207839e481aa1ec111022602eaa1dc1db28730a6c1665139a272120a11bc0b5046d2dfe1558b7e95db19b457654378e361df49195435859e06a438b86b524e550ce0ed924f19d54ae60ed92b89ad335a49cf52b9a572033aa18c11f0b56199c16787170d6a1d843dc8bd525620f342de52c9823e4b22939c1d524e550be3349232a85b18d42b144218a8a0b0423987170e361c4c3b08cd90f1210841f1529d855e4a72a15c113013e065a094c4a7095604a497583bf00460c4aa14c30f272a509e2778656a84b15c400944dd89ba0bca86bc3c3079e435aa11d151047d16fe27c85bf273d508625382f2a83f017c188541d83b60b32893c4f9224d506e0ed866b179a0b32862d0c521d2104c86b539f8cc64e7aa0cc1ff280d1a8e3dc86a2a82f076c0559415a5720332833c14b055e064a716d05120ce0c8471651bba1360f1c84647658eca1c448dd4d5589b6355429944b78cce478a012c4b70049504e29d93f6a3ab4754068541181564b1aa07c4a7096214caa06c21b1f49502e0e782ad012e1aba9dcc663277150263338aed83be2bb2948c29b03fe19ac29e9409046a067c0d29290a8131bb489987070e260a040cd91c8a80f48a491594058e221bc28efc66b23be0b22a00c2dd2801500e334865f169d29c6225843d14e14f6e26c93daa75707549d553998cc64e6293fc5d924fd47c62a291f0a633176498c43418bbe0d02940c2b325010e9623983a482bb11dc0ae53cba7964acaa00c4ed09854f069e08e839d0650028eccfe123b23bfa741c225043608847415401a7f23a1c10b8eaea7f3088c9fc5053a0a6128c7d053f39f4a3b3c10a901aa7db2ce45378441166d468e09b91a3058d1db622887258eda1c9275ac6c11d6a4fb410c8e8f07923a6275ac21f04263ad41e48ebe894713642514eb19d0208647b146c1a7e6084c10f8eb08cab195436053ff83a2469a8cac669232a15828d3d1a7140d4ff610f8ebca7f7133418f8059223d44c60e9810922614fe610e82251ef9498e931821d0446380a9e2c4ed06f215529ded3bd27894fde8d391c8a7eb0f3c1764de39bc60c6c6f350b986420c7485c51a7a34e4ed29f9cf7f04323a229f8c21f04263a6a9f7cecb1f42085480b4ddd842637729f6cf8f1efe0f247c253eb879e0f0c72b53e98432380a884c05d2211)))) (q (q (ReplayFast.packedGroup 6 0x11ac22f846510b223b447a81cf027e11cc47383830722238c46d94a30eea1dec3be87470d121a941ba8373022e0bdc47484010b4a23fc332878d083a025c16d82e101920c7476a48e78f9e240c00f802b113a11ac050489d91ce1f3c481852f299a033c44087fb01520b0416e82e11a9e523c1ca88ed012223d41c1839108e6077421e88e311b6227442c8485027e2a5c3ba82990e8e1a249178375022e0bdc9d7489d81221fec3e78903019e220401584bb041a4554a4181ff116d20d60ee80cc8f9f1f3ca568399113a20d447a865f2599227641a88f5113a216421d843f29514b363fd81dd233e1dd441a88f5019e220432f847129360b04a6692cd0f1152b629388fa8f9f20d447a889d10b21f3ca4388ed087e533432f84712936033c44082c1259a529e93c878ca59b52b447f47cf906a23d432f889d10b21f3ca5388fe8f9f10ec41a88f50cbe1f3c93cc77d0905487e0ee9279233d20d60678881298e532c1ca883511f6197490f851f072e1fec96687a9071e1a9c90288daa43f227442c839511f6197423394c7019e2204a47839701221fec293921ea98f20d40ea94c6913b533c47a889d039e531a44ed4d111fe196ca4d94cd019e220416094ad299e23d4a69879b027a2272a69c4770702238aa68d4d1039a20d2a68d49b05c20b7c45b91eb11da04fc47f865b295a033c44082c1299a11cc3cd889da9961b1c44e811d1069526e16f82e10b96526aa67d4cd11fe196ca5680cf11020b0416f82e108e2074c226919f0eea1df43c692cb2935533606788810a7a151447d838311c5532e0678881015202d43fd94c9870a238aa63c3970ff5116e22d8d4e819f090406754c585b60b7c04e94c388d60d9aa60c83f23d620c23b4c2df05c222e48f5890c8d7b1af43b454bf823a22aaa5ec51f0ac14b1629392c4a97719942414d699036200c29d87f10ffe13e43318d691b1152e6a5c896d0cd225d2a5cc6630cca25aaa5bc97911aa25044b3897d109622cc29d8663057a051423b80ab0ba652d60ea91489bbb377c6ee8dd89a9f0b7c1708d4ea96714ec1d354b1815614ec15e85d3028a4522a57d4af089e11344a754af90ce1124437549390ce524c42f54ad8b5a2272a55c1dd090a1dec3529242a953521c47654a788c223b44738595288552961129242a94710ec24240cf8486033aa4fc45d290d42ae9dc88fe819f23eca4c88e30ff608b4067949f073e23fc18c88f50cd2077416d82dd106a44fc3ba8747174e0cb420483db224242ac44e549f871e236c0358834819f1fec47d949911c602aca4f88f503ba033ca50c6a50ef650baa4fd49911c614ec055949f019e0e3c35388db0f524e7c47f549f83aa20d2a4ec461290d52662a99498a93722dc2e491eb11d9526616e82df017e0df2853c1bb0366064a845c2db05c2525279bc2db05c23d0484583cd1e6d3d0616e82e1292e0c6c85383cb1e81525e86783cb1ead525686490930792437a004d49500123f72837c2db05c2432484983cb1ea1255e4ab906ea92b084c1109032a0df0c6416d82dd081e41ba4abd48705b60b7416f82e1292a2574239844312e219bc2978367245e187c048809d0706176c4098937119202ac15e814511ea076c14d80cd246e478c34f81170c521d1c200837505ee255aa4ad48705b60b7c224843d12ce19bc29783670c3e02742ed880b118a23b4a16c66d2859524e41482db0fda01ac6fa8e511c7a0f2c6fc4e51878e0f0c6f84df585b60b846fa8e5107a238e2a43c14d24c94f9616d82dd213638f4685c31f20f904ce4339485129e04cc41e81d5072e201a099d485129e342c09c814b11820af40a6894908e64f940cb810307020e3c41e8397125a242ca468807015601ac0995485a7ca342c0a68949029623040de9487100e0774a49895505465212a49c1dd291e147c29789510cd24694a48c2dd05be14d429d837d1259523e16d82df06cd52260ef829f19e1521e9f28d0b029a25240a588c111ce0b6c16f81df0cda0a6c9478887048a254416687190f4a0d9c28f8385276a14ec4965483a48647cc91454378a3e1f7a9f2c0d91a16201c47393e5291a20f29f2c13903b6052c46082bd037a4f440a6894908e6024491b53d185ba0b7c05480ab27a1342e4738d0b129e520c04893e512aa0e54960838112a2201c49682a928214f9641e8d0b129e078c0c98103290650dc9f2835f0c414f960eb858b27ca254aa1bcd0b129e19ac1ca89509a1720f40ec9487286e230492288a311ce52243368d0aa913176c30e866f12a244948ab88069a17162c4a98d0b291150de473866d258250daa46c11d1145522e14f92828cfb02fc33e5487a90e239aa44c24b25ca228aa43c95524ca52244a45483a4ca25240cb8195039607840f188e7100e253ca4188c1290e2554a44c43f0241521e4a792450bb6098c30e866f224a25428c9c4d52325521616d82df06ce147c6785483832a078c4a788e70cda0784a1bc807285b50dca1d53e5a6e6228a9e8c92d0cfa221a2c1c58307714d7614f9266a6470a7c96252fb81160d1a289c5110a26195a03fc07f26b9266e153899aa5134c8c78751d58afa0efa6d9d3d127b63edc2638fb49b57011417442518ae60942697c4cb09d23472681ce9502c23c4a1ddc4d907751d2e0ee92fa87c716ac08f853b01560dcc3a583e28603) (q (ReplayFast.packedGroup 6 0x199c4a7886f1daa111468647cf8f9e1fc4433844119de03223f8c52f298a201ca1680c88f9f14bc13c802b097610f43e7846b0722083c207902d1fa6085c86e47cf887a057433283830ba611cc15e87cf20de218c09080cf109a1514a534427884e25444b58961087a032414d9172884f52e4213894912ba1fc44989499070a222c852880a8fe31fc4899853b103e4ea43c0871d03be50e240fc0cf111602d48e247f18a761dd43cf9179285e21ac40594bd2989109e15e85d3028a109c45584732972353c0ae916d0f121e7c3cd8d4f103e0e4c3f8481f9026221442081d526491fc69cf89148fdf16b44514427a972109c3f7839309051fbe2e98473057a0574403843d0fe216b43f787890eea52ea3f7c53b0a7a200ca4c87ee884f05142e98473057a05740ee942f0eea207c2d58427108d207e40f815c908f1e2429d853d152e24b240fd42f0eea11cc40f88470b5a1e2429d853d125e5264444484783ba449485280cf10f1207ea1787810eea077416e82e1103e21cc3c485a50802045c36380a90156211a439c53b0a7a211e450949910f1207ea17877503ba16b43c4853b0a7a207c89280ce903f50bc3bc87b926ca220a3e7d18501911d262d688a68907103c210415d82ba25b43e78975108e224424190a5103d120e423889109061dec3d2877522661d244b187cf12ea22dc0ae94b912da0e1449f85612452147c293821b043a25f48d794c510e5211e0ae84830f9e52e44ba88b70ef61e942b087cf12ea120c3c0871d019e149c4be889d08d6211a44ecc9710e5120e0ae896d12a61d244b1843d0f9e52e4241484782ba25b44a9874912c610f43e794b90906211c3bd87a50a3e1f3c4ba88b702ba52e42b0484782ba25b44a9874912c610f43e7897505b60b7c1b38091013a4a6c40f877b03ba1a94066924311391d263a4949d10e51d260ae896d06ea25f417082df23d623443e789752972074c15285270e911f3e0ae896d12a60b7c17087cf23d60dd4468897d0cbe211c230887303a645e4152813d0eea1d246768705043a4852423c15d12da1f3c1ba897d12a6112445747cf92c6211c0ae896d0f9e254c21e88af897e12b42d189232115211e3e7815d12da254c4b1843d070624fc16d82df0a5e0d9c1cc80912956207a3e7c9630f9e11ac43980c9054e05744b68953087a45ca3e7c963097e12b42d1815d12da254c21e87cf02ba25b44578103266e211a3e7c7cf02ba248e1c8840e82bb0e541c78953097e12b4491815d0b4625f47238963293e21cc2278459005e0b6c00f82dd2716045479b4e4782ba25f425f84ad0b46248c4a982db05c2110c42386b3072e459c40f46b3891a10820aec381127e11944ba88b7115e211c49182db05ba0e5c40f806b02ba1a2671e8e47063639820aec397103e0754055811d057e116c4b1847312a611144398c8f11a205140ae868908261acc8ff8df484eb204c4428473111e1bf4344924504ea0514125928111914b3e4098885096e032217bc7750e8e1de43b092cf05ee06a41b8524590de223c409813f110a1a228cdd19b090d1fb63bc86ff0eea1fb49a792450d1202ac054886329322132922c139028a214c922824b25ca213a9a7c2bb0582033c42650a583ba429299ac89f09f222b2965c2df05c21e2496585c91af14b362d6882c8dbb25b48b68841297e0e641c88813122a075403586dca2db16b4455489d903e24fc054889c910b02ac0548884a2ab0b7c17094c0a197047445950ab8cca16f483dc5ad116541be2d6884e9f930aa48b94f558a9203227a2d3a50eed0aae155930a9dab4ec44374eb78cc24ae2447c2bb0582033c4474d7992ba47ac4644d4f8a7614f4442c9372932223a441c88506fe220a6a4c46b10dd2a5ea4c888692070e3c48548ff8b9219842fe48fb812e343247ac8f5043e084c75b48f59d2208647c348ed8382195a474c2231f411f2616d82e10f9241bc1e383d121111f2616d82df05c23cd47a28f471ea2104c1e187c891cf033c44348e38d060b9242fc14b051d216616d82dd05c2356418d90cb0792438a1dac47508e60ed219ec0150e8a0cf23e4c2df05c225246a79265290e10c44aa81b10c7a126ca57450d8cbe1f22210c2db05ba391421084a308420b7c7e2885911c6217c42c802b09760b847e48fd30a1a104c10782790ed1217e01584bb05ba0d6c1ae8fbb1fae3a4432a805926da089404b820f1f420abc42f48e38946382a210c2db1c760b7483d805905c242246a48d4b10b23ec444f8923019220dc84a8ff7007204742d6866703ae4fec0f982cf0d9e1c5c00390fd0ea21ad43dc874d25b634a45ea85bd01561084a1880df0765236e21f934e916f14f429d893f113b526444848819af201c242cc2dd05b60cb20fdc4eb03f5143616d82df05c23f247d88fc51fa6382c8b68f87082600ec173807d0a1a4cd23fdc77f04c2370a3e7c2db05c210768c490991eaa0f2c8664373857e0b0443c40c9819e22043fd88e30a8a0dcc47a87cf10b2074c20e80c9073242ac47d47fb870a03223e7c0c929921f3c48180cf113a1fec45b489d819e220405a85450f9e240c1b988f501920e64a6288fb0a3e19a40ff86eb04691fee01584bb041a455220ec0c90726236a1bac45f1a9d0dce1cb80c9819e092406788810ff602a43e7890305820b7417094cd113a) (ReplayFast.packedGroup 6 0x3ac22494bb0eee1ebc332836f05ca12fc25685a30b9217f41b8837f081d0dc61108fd886df0b94075815d128224dc22494bb0ef21ee445082f78b5a4d9a172c24501d612fc25685a30172057416f82e1072a0e0449d8941117a13e42ca91eb21c624c424690c4848b0e3c1c0890681d702e40ae82df05c21fbc460895523d6196c4a484730b921d94075892d08420912075c95505c20b7c05c88c123d625242e4815d0cb603ac3b282e105be02e446091eb129211cc3f7815d072a0e3c4a8881f121503ae4aa82df0172230425f84ad0b460b6c4a7846d10ce0abca42836f01d6421c827835b0be64212075c36f02ba255417082df017223048f58949129e10fca5d87750e8e1d9c21481a506e2172421280eb08e6196c3f787650f1214ec4a885430a7e1de43dc87e305a216ec2c9858d0f061b2c390875905ca0bdc1d845bb82ba255432d87ef0b760e4418d890a86df253c236886702ba255417082df017223048f58949087e52ec239865b0eea17243f787650f12151444382af290a14ec4a885430a7e12fc25685a305ba0dac1b7870f0ee6248c857477382ba196c3f182d10b2616343c1872105da2edc01d90fb0482201a387c2db05ba4204826835b0be641fa236c2e105be02e446091eb129211cc0ae89550cb6253c21f94bb0eea17243f787650f121ddc35d8767097e12b42d181590ee611b4387476585760b04473470f85c20b7c05c88c123d62524198843f0fc6057416882db05ba150c1b5854520fa42d444385930b1a033c3c18b7f0e42440236ec5ad26d512ee16d82df05c2420c85e83c9218109ee16f827b2181109e2d685bc854b191c30e427b891a42fa05cc27b072a0e5c05c883d1106240a05cc27b01720e5ca4f815d054a03242e5829f084e076c0eb87e8884f165432d82cd28f61c5c22187b90e924d9a05cc0b9097e12b421385a310ce0a940ae8595019209e416d829f05c21f3c017801f022910e61c7840a84f709ec05c815d054a21bc4338595295e196c2e584390546499c2fe819b833643d221cc0b902ba0a9443788670eca033c0ff884c84f710e4a43827b0dba253a13dc439290e0a9413d8949087e1c3c064427b82ba0a9432d85cb097e12b421385a304f200bc01584bb0b2a11243b280cf04ae0844822903504f644e221cc43b02ba0a9432d85cb057a200c3f7894f08e210e2401c46102ba0a9436e80c90ecb172c0ef935c8e1f0a7c8b946dd854a05742ca865b0b960af44ae84730d731ae436e896a8d7345b432d8d4f28f21e2a21cc421125a49e438d878d0a8a221ca4580ce884352641c28383110e201c4a8942f0a7a44321c5c38f08410a960ae82bd084e02e443b82a5087225c4a4f8967071609e41ca8397296e209a1c5c47320f652641c4889512f2200c331879b0d72212c1c3838b219624a49398826887310e421380b910ee0a940ae907b12aa0af423886650e1e259c21e94bb0eea1e243b28941293220ec44a47658a8a225414d80ce887310e4387c4270172527443b4439884e02e443b815d087225c44b388470eca225438788038a8a14f44a0838912f11c3e0a28473054a41ec15e879b0e1e48223b2d07b2932033c4a087650e260b340eb884a8ecb11cc15282bd0f1214ec4014439884e259c0a280b910ee0a940ae8955087a52ec3ba87810e0a0a0421c871d2506033a21cc1ff11290a9616f82e10b8a174c21c8966817303240ae842701721d944b881d30cca0af44aa82a5233e1e0438e829d250520ee2a2853d12820e0c4bc476582ba109c05c883b0eca211e331880290770b7c17085c50ba6259c22c84308ecb109c05c8765070225023b2c42701721d94401c39512f11d9621380b90eca0e5c413476588ee057421380b920f60af429d813d039e02ac7d690cb10950a9683d82dd05be0b8421d84450896259c4b8926508620e041ca81bb0c8e17144a08979080211dc29d866312b20e3c3c68765125102e60ac82bd02ba0b7416f82e10b96196c05c843b295e111c2278397072a25243f7880712a249942188381037606f4323892d27a2524420084770f1a250c1c787112352242a05cc803017220f2122c381129d02e640187ef054a057432d85cb027a0af441d88872932033c4968c8d11f611dc38988070f1202e4a48824512a120eea4681cd027a485c38686bf19b251144968385100d200e152815d02b212fc25684270b4609e401782db003e0b842ca81150f9f0adc797468f8d1e01c2213c375084e0e5c3e74421881610823e7c427057a1f3c2e98803072a0e3c232814508e6057441d8863108e220e0ae880712a2228c439c6630dc313e43704863923a1ffc44f86630a7602aca5a484786d20af46b480ab03aa01ac41f88ad023a4984675483f85b60b7417084f9216238fc1e18e52907711cc0ae8845259a20dc331881f8a7613e48894803884e0e5c1c0815d10060e3c1ca883b120e24ec33184f90dc22282405c1d7140d1fbe3f7815c8f9f05743e789610cc6109c1cb838f1016243427c88a70dc220fa3e7c395084f057421387cf12ba19941c18931103e0e64405481fa4661dd43c091330e3a50ec06793bf11151fc69f88eb08f9f109c06487cf0732204c1c189370a5e051413c82db05be1fc41b3843b152235223f8c399072224544a7815d01220d743f8895705324b3a3f8c09102ba))) (q (q (ReplayFast.packedGroup 6 0xec6048890887331974962429782ae0a5a1c5c1f103de0ac48bf43758cce4ae21b9c6030c4a18021b8c1d701960b3a1b7c5ad023a1ad437f87b9026a4b942de836b82064aba17bc293051e0bae28d825e85cb389471385771cad0b862758c4685bf1114227844b177d0b760e981d1039e26ea14bc1f103de178414b42db83a2073c3fb42d197a60b1a13ac66b265d092e1258e29063e415a125c31d063638ca0aecbcd140d04ce26a82ea822b0a6c8df40eba4c636da067c6490c390326190902681730aec09f8c78805f0abc0f0809d22a500ae05486c52889007e17082df017247ac06480eb04ea07640ae866508e200ac067802f05b6007c099811510ce41bc43582e5090e1de43dc85bd2312103c427811d07261fb2099c0b90192033c159824b08d604ca125c0b9019e4a0412582e105be47ac075827503b2057416882dd114e1c6c21e877d090d0b767aa827485a3076433285ad023a1ada05cc0c901d609d40ec815d0cca00ac06780b905ba0b84460885305a20dd423588c5087a121c3bc86b50f7204d408187c908120ad48538899080216b431f8647252a16f2064c15d04ea199407580b90192230431382d181d602e408e889881930b8416f91eb02ba09d433280eb01920b44153870285a309d44a48441024109d6064802b05a2204c07581d5019e0dd44ae94bf02ba199c455827524f90506239814085a300ac067837512ba03ac05c88c9129e05748ab886f26fa0322075c0eb07260b42172c2e5087a112c43542e590de11144ae42d1805621043f481dd01d603248928391108909ee01d8880848b19942de40eb890600ae06780b9005e007c015883d106245540758465022a20a41c78445106e3d049f2402b872e0e3c06784650055050608493768057033c05c815d00560b6c00f82df02821ffc45c8395048a0754075891d014214ec055827b0cc60d9c04b943682830e5400f8141019e116c0ae802f11060b44075811504f604241728961103611140358df885cb0b6c16e84f921620f0c79c42d18172057446682d10fe9050606780b902ba0e5c2328395071e050464788c1117223343fa883105a301ac41f4141803e033c1cb838f072a119416e80b902ba00bc16d811504f6050441e9155108a20dc22290b084f700bc00f81152925050605c81411106242a0a0c2db05ba0b846fa81091e7e3ccc7a4831d088a1da2075c5db0ce20acc234928103c6052c30e82630325033e06780eb12e205741ca884b072e25e445988270cc60e3c370892881d703ac05c814106d6113c17b827b02820e5416882e5017205744b0853b114e35ac1b9436b84f60504075815d0b2a0ec213dc15d05ca11dc32d85c9097e12b42d180eb0b2a0504221837105a2510c3e2836f04f60dac3c485ad0716437c1c783988717057425f84ad0b4603ac2ca814108860b441ad8d0482830b44075815d0b2a196c06782e508ee12fc25685a301720b7416f82e11192223c8b691eb12ba110ca2181410f8a4b2c1b584bb06b6431a168c0cf01d602e416f82e105a2110c6bc82d101d6110c2f4844f02ba165432d82e508ee12fc25685a301720e541c7876905ee1d244b0853b09f237349ab42f785be0b848f5949f10a50b46075815d0b2a0b4417b838b0b920ec61c784bf095a168c05c82db05ba1da4359938a871712fc25685a301d605742ca82f706e209ec172836f06d6196c23b80b905be0b842fe87c50f1216942d6889923d61d241c5936308060e660ae82df05c20e54246933521890dce1c7876886e336c42468dc086df0b6c16e82e11ab2123485a42f781d605742ca865b019e02e416f82e1119245b48f5895d0b9217f4a3c87ca85a303ac0ae85950cb6033c17284770bd60b4444786b885a312fc25685a301d605742ca837101d605742ca84bf095a168c16d82dd091a427c9c584a31fbd050685a835b2175033e0ae80eb07321124a5d87790f7202e406782f71131033e0ae80eb07321124a5d87790f720bdc17082df23d605740758399089252ec3bb87af06de199445385c90bfa050415480ce828312fc25685a306de0574332839901d61124a5d87770f5e510c2e487750e8e1de43ae877d0f020b9423b82d105ba0b841b988790a8a02d491591f10f1a0ccc19885a50b56169c2d488a5080220b408b81d90d8e107c0a083d707b2400c2688045188d0e661b7815d01d60b8416f80b911aa47ac4b3843d29761de43dc90aa86df0574075859505c20b7c05c88d523d6259c21e94bb0eea1d1c3c0907b0cca0b9423b836f07260e44413897903ba02ac29d91d111660afc3c48423264a212a1b7c15d01d6165417082df017223548f58967087a52ec3bc86b512520dbc1cc8827116633ac425436f9252057407582e105be02e446a91eb12ce10f4a5d877b0f4a0b944bc853b273d0b96075815d05ca0dbc2ca8941084225c21b7c2e50172057416f82e106de0ec4464888f22da25c41c1837f23d6196c4b5891512ba353c27c84730b92444a1d8c36f05ca03ac25f84ad0b4602e40ae82db0cca108422483b129761ddc3d7944306fe103c3b4885921311086a4c815d112a0e141c1837f104e25e449484f9244d0ec60ae866506de526407580b905be0b8422494bb0ef21dec3dc87a507620e0c1bf8769084247ac3a4857b12c1108605c815d119a449c43e43b182ba) (ReplayFast.packedGroup 6 0x66c05084830bd604540f7829103fe3abc16d885706c3025c3fb42db822a07fc2d8871322661c14914921707022182148c19b02de00ac16d85ea84df066c0b7802b0bd60454137839d052207fc16dc42910a10a4625784bd0a66066c01584830bd607bc80e8527119621c447b921525163232137c19b02de00ac2f58115051e07fc123826e851f214422688c684eb215c22688f084df066c01584830bd612bc25e81ef0a66407429383b112d1066e25784bd26b207bc2418115033607fc0b785eb045a4f0480e8091013a17bc124839107060d64012901b201e404418d88d919ca1ff20cdc02b0bd605bc25784bd04de066c299426f822a00ac2f5816f090608b40f793c1013a09240cdc395118e112445f416f8056120c2f5819b116a05bc29388cb072a09d20b7c02b033622d40b784830bd612bc25e826f26b241d2137c46708c2231c46181df2419066e0b78483022a07bc0ff901903360d6c80e419b83de120c08a81ff1efa07c480581590bd613040168e830a52062478f80e306c2304c80793df202905be01584830bd6045401481ef003a05bc42b885103fe172c948887103360f5c741419b8b961984991819b241d05be01584830bd604540b788b503fe04f4147416f84de00ac24185eb022a323438991330e0a485c148816f042e3e8c22c8275a2e6231a0b7c1150bd6323438991330e2a1c1490b82910f5e1c6c35f802b09060dc416d827502dd0dc624185eb1f4608540b742db890612bc25e81ef048e14cc9e0836127990a460158483022a12bc25e81ef245222ec148901d070614ca148c02b0bd600a40f7801d0a4e3a0c465838d014109be2f58483005609bc08a885710d221442e481ff25324a44385870510e21bbc38992290b620e34430426f8056120c2f5811503de09bc47588c30cc207fc9bd890904463df2137c02b090617ac08a813f04de22d40ff828fa42e1c3438587050d7e1bbc3e2944507321fdc47b838d2452237a137c13f090617ac0f7866103a234349fc920c805710840f881ef051e052c14b85eb00560e5c073c2db089a09ba015c1f103de0a3c0a580e70122108401585eb0cc204e414885c5052e120c686845b048e0dc222dd20f03be0e5c43640e781ce10860f881ef051e052c24184af005212f400e80a126b24f0216dc869087e21b2137c44712b500ae0f881ef051e04e40a58297090617ac08a82c100520074475889b10ae11cc22384210fee028416d809700563a7c1378ec0884307c40f7828f0296215c2f5829711d6111c239889b0522171424180e706be108424185eb03de116c80e8527048e23da22dc115090617ac16081f10462091c47b865d0a4e17fc81e845b0f89039e24184af097a07bc07393c0890717ac0f881ef05520ab4241885f10ad17ae0f881ef120217ac14d82a711a6217c43a45eb920222c4424897b03ae199c9ce85e986de1c5a139c71322661c6c16080a903b61ed413981ae8b631984a0e8c8d0fd5116e138878882df07c40b7837302064ab2214c44f117d10867f38f67042e3fd21c5c11503de07fc1518fe684eb214404b87f2822b09d408a88f10716090c1c5824104ea04544b4838b084224cc29d842903de203c0ed941127ee025c29393f910da0ad44b74429822a09d41c5829908b6231c14d88f0822b0e2c12085b103be46fc214838b0b6216ec0ef829908b604543f945bb83be44922d8c38b084209d4121839f08521fdc46f883311fa14ec0ee866903de44fc93591a50ef60cbc28f85270d4a24049218091012e195442b85938656530a214c38b0486205c1c5824304ea07c447b8593052e116c4af829922e610a421f928112ed164e47b81dd08da46fa2c6c43d11c909fe13f826f04e23eb225dc4bb233d15ee22488048a871984a20453f81564ae225fc44b10090a763fb87f3053a1faa25dc44911c912de29d91a6876323dc3368977119612bc25e853303de0adc43893c1089a0ec2222c1f103de318a211c44512b6108c4364445888a21a421e8864888b11042258946885345644b44423888a253213ac38b048209d21b8c37110e225dc985895e86e319ac293887512ca04fc68642758716090c1c782750842108c1b8893911ee210c055806b06ea25ca1b8c42103de10a446f883903b619ac503806b06e21c6495c80910f4a028c9318d530a6a4ed2214c53b02ba20cc0ea806b0fb21a9c3d4939f11f905760ed866b02b9108e1c58243071e108c13a842103de241448c88d9015614ec0ed91a7140e149c38d89250d4e033415a93f884eb108440088170ffa1f9c3fb81d70a7609d427c881c88470e2c210838f004a090c2578029003a0bcc05084bb085224143fe885d1232108c46c44298852200449c88df10c224f4335809709f24dbc2d844298852205c3fb87eb103a14ec27c91b0885307bc25b88f710ae23f429d82db012e13e42148ebb042e3a5225bc0ab283621c44b98097096d12ee14c845b095a215c15088b4895b0a6c1538850890f076c503448392020a8c45a446d91ee0a6c465445b83e207bc1478291037a19246a944298156504c42b88fd0cc6481a212c1db2825108605f85531aa50e2e1c5888d072e09241c5839511190e2e210838b237e21fa211c0972821108643f81d71055107e2b4824887b3036405043d7848e02821c5c87f05360aa443d838b1125)) (q (ReplayFast.packedGroup 6 0x5b413991c110ad09ce0ee800905320454139809724321a943bd871924de4a0c48088b50bb64e020b6c11500120a64463886d012e0a5c0e7921912b61a8409f86bb084605b2160c6bb288909ce0ee80090532045404b86bd243108de0ff81fb0a9a1fac40787f3052e20242208009053245cc3fb41ff846e07ec2a68009053204543f58801101e074c09e81ff24521bc4376877d0e0e482431284bf233d08de0fd854d022a08dc499886d03fe073c04b922923e6486211bc115015207ec0048299046e218446f866d095908de0048299022a07fca419229012e44cc8dc885683f715340048299022a07ec400880f0fee4a0c8b9871b0e2248ac19782370af6208a11bc009022a0acc98c87f3251e20220fdc009022a07ec11b827312de24cc15988c703fe501c914832f0dda4c64383929912b509ce0048299238108de0048299022a237c48082b3116a07fca039229065e1bb498c8707252e23aa0fdc2731152226c0048299250645cc38d8713089210fc38891331256045491591f1245208dc97087450d1607ea139c0090532045416084bb11e224cc33084770a8a3394a0e871b0e261c5438891330f5e48ac914858d118e111414b85c512b608743c4926d083609ca2c6c1ff022912ee0048299238207740048299022a237c25d88b5052e23ac95b8cf10eea1dec89986a52452087492144bb8cbe077425d93c9022915860ff86988a9b0454116854b872a0922236c461029a11b2276c06117f1130e223940a895b025c8f1448387b20642236c1e1221d116e2d386ca88af06a409b4429854e45ca210c1dd24cd107e2769426868b1ccc6e1401f803e0d1220cc01f0bb90f6600f923c87af007ca1e43b1803e152a1cec01f0a990e6600f912c871b007c87c4031803e00c21c5c01f09850dce905837286e3085c1118e9a86c33a0410e8f62867b3fb410a8ea885b7075c8d1429d837e23b2148c1db059d0a3e151839884eb19b49d442718bb24d42137c4d51b41093626c8dbe83eb077c664419b8cda500a0b7c08324e102ee00f822d022a02ea073c2bf229102c63339364805b199c6c4402b9cba085c70e401d89a214aa004c1ef022a00ac0ff8009003a15a480d93c1012203641ca839107060d64012900f20220c6c3fe89112906241200ec1ef0012045401581ff1efa3f9c07480c3003a02749e0838507260d5c012900f1c2e404426c8057227500ae08a822d005a09240158569005a07bc0f8917f00124f041ca88c701221fcc08a88b50cda3392016c1f103de00ac8bf8397118e00b44658669022a14f400e809d00123a0c2b087ab0e3a09ba016c01d013a066c004c0b1022a07fc00480c3003a07bc04e8e830fe207d41c28393069a0d5c01286c1005a087c26c8eb31bba0c747f5402d803a00ac23592c1029a05642f284c103e200b40f78f7b1f063e2422b83bf1f0902c608a80b10a7a002400e81f103de00ac8bf82c1013a0e5c23592c11d061fc4463814d070a11c433488c3117615843d4879f0e2244cc9159229042608647428e93112e10641389234816307c40f7802b22fe11b4123800981620a6c01580e90cde007400488eb0a5e44aa004c0e9072a23c400e802b03de14bc235858d001102c60f881ef005645fc46781f103de00ac8bf882f03e207bc015917f0162199c45a40b183e207bc015917f112e07c40f7802b22fe1fcc0ea88b50bd20b3a014d13f06de1de200ec0b1072e039c08a822d049200a400e80a10335039e0f881ef005645fc07384ad10ad039e07381f103de00ac8bf8115045a00a400e816f053a02849e0852f049105be1cb80b081cf05bc06181ef0052007407380a10ad24f020f3c6712441039e08a80c301cd05be15081f103de00ac8bf816e816302c40f881ef005645fc08a8029003a07fc42888c703ce093410a821704ea02843f993c11d3e02a41188569119619a49034275848e07c40f7802b22fe21440f881ef005645fc45a811503e207bc015917f23f6232a126c1e7022a07fc014801d1ece08c41ec824c84df4a0c45a424d83e207bc015917f10a23a0c9e0852f1196478445a41e783e207bc015917f022a07fc0b7c851054e22d2074c11501cf08b412440b183e207bc015917f022a02c446388b5095a039c9418713226648a41c288ba8163079c15080e9022a091c12688f10fca25a464b853d25221c4c2e885cd226608d405880ad02dd093606c81ef048e0454741824d11ee14f4334838511be1bac914424d83de0a8474181d3027a4a0c3898705050218c41c2811525061c4c8999229048e4fdc49c41e781d221b40f3829b10ad079e0f78115048e21c47f3853d0fc2215c70b92832522015c38985d10b9a05bc89980ad046905be0f78f7d03e2402c7f381e72036385c27484cd00721b2c3c286852206093493a40e983de00ac08a8029003a028474180e701d221b43f5816f10e2066c29781f583de4ff47c6419b805607bc29793c082df14f433486eb228103a60f782a106c23aba073c01d005202840f881ef005645fc08a822d095a107c9e0402b822a07c401481e703de00742f58483005605bc0cd826f01423a0c14880e704ea0a3c20886610b6207fc1c585cb0e261c548058f7d1d5e44cc38287af007e48a490b82810bf61f8443081a501d2050c610833f046a07d4809854106790a46137801d0052) (ReplayFast.packedGroup 6 0xa1c10547eb89d6456a3f2c7e51bc60c8477247e99cba1f9e84b832121c103ce26c80f28fcb3b4c76d831f1bc11f8e3f18fb307a63ee23f1c3d107aa3f7a3f0c3d10a991f5e2a683d521a5067e0cf85b30715130e32d84c28fa73a848908ed28f9f3eac8908f68860f0c1c2784421881e14bc20e43df83ba10843178cfe80e30f7c03847cb863e3b8a3e4cb1f00d6288a1fac3f5039115ee2bd843d087e27723e2c1d913050fc6205849507e207223c3c20f09621e1a3decf5d1e760c846fe449189d603e48ad4185830a12440f2418d831a1b6a3dbc28502f20ada3dac41f06251eae3d58f391bf60c747a147ab8f560c8418d8df28f5737c418f8f308f1b083c25c82568f0f12e42da4773a902423a3b4ce0b1faa0c847d847678a2a0e2a3b2cedf1cea0f4c76c47639f623c3c1e88fd28ebb0fc42374115845a0454162820f071a1d223a9c28501120be23a4c28503911cce15891508e3f1824307846e8c873b3c3218ec88bbb01842ee470f94ea0a8457d470ba31a043a381c3211c391bc61c68c5e8dd7479c6d28e4106363922370c03b09961e4a064d01f0dc2032470d46e186360c7470f46c787ce0c42362c09714d5194e125865320991af677a93851dad1ae64d682a313811ace278839885ef020c17b82088c4b1ae4359418383061894535418385520a9c543417b830605ec0e446b78d6e0aa41538a988d730aa44cd46578076015c32b46b7967e0ab453746b393260ab44e0468b95060a9c590465780de3604346849d261d194e82e83211c55192e1ea83ba8c870c846ef460189ce1802316c6d925e518961568b248c070fbc1884601899634722ffc05709d24c9a079c3d118fd035e079803081a7035c06981c88bfb17f474b84c71d2917f626684d31dfd17ae0de81c3020114661cc8618894b03dc095442f89ae1a0220cc5eb08323b9c10a90288833085c1118eb2868f14641a3428d885e0a72108c419086d062e1468210807b03940b0803d03161aac087400f899e141416b84130ae21e1c252873f0eae003a2f9c2210bdf087c77b45eb9d163f0410e8f808bd33e24749821d1fb9053e0a9814f006117761fb924c8b9b0a6c8e04295852a03fa2d8c67108ca126a2c6c4d924ed02ee05d823e8b03132488f457f86420eea2bcc4d5232d15d61ea871f228a04ca2a6c54d0aea3d3c1e78f328aeb0f0c1e28f3c8a9b4c047ad44ed8112072202ac05509d9107e02a841e80ff015403f451380aa144a297c055197d142e02a924e81a3015406844eb80aa15fa25fc0550af112ee02a942888ff0154670447d80aa160223dc055253d03e602a80f888f301543e9419980aa0662034c05500d111be02a8656839301540e443b38cb64d7a1d4c05509da0c4a1d0c4eb0f0501568b58cc300aa30141ae835b1882088c6d741c789aa46420e0c027041d062e33c87510ec5056e99f8346801f0cec00783b280f7135c9ba405b899601141764055a2d6056c0e0850b03d636a42ba805b00aa162c23793031a9a2f7460082d30f76132c02b803b257e1c84391931321fa1e440ea8d1b1a5213f408e85ad0152198c98485bd01be1ef43db8677035e44cc03d914082b701540c5847902b5016e9a381c700b60d241ac81c125ee363c6be8d011881071e0e081c70876192c321826b06ae187a02ac3a107520f1c02a916b06b231021d0c3a907860f1c32581c70c8610ec1d0861f038209ac63943a98c96071c321843b0742187c0e092f70752351c1e8826b19050ea60e092f707520d6402a8c3a87531d4c0e043a183824bdc1d0916b1b1d0e861ab83c3038e07043098d27195a087c1af8c2c8383190c325843b038e070430c41c78316071c1d0933c838f11e423d82df038e10f42218aa6838f11ec23c82df1542112454e41c1838211f40e392f907520f4c02d43a999360f441d4447d878a0f0c1d4c3571ac5071e6cf83cf06ae351a0e0c64b0c8610ec0c583a1267a18742978653038e11e423d81c105622a4c5d18bab16722c3c2e991cb252207f411f8abe8743062c23c847b07424b4454943a188f211ec1d441c18532062c23c847b23824fb20dcc0ab0a7647ba0c5c18b04ce45ac0c58259037205646da8c87198634641e984d717d506e6132818b838210ec0dc81950a9a062c04892c108f611fc1d08449087a2e442bd81dd015648c43328bc08743070421d81b9032a064c2a6818b17420e84960847d087e277423f8b89015607740e08a4b023e06e40c981030c9611bc5ec84bb052618b4589814524a911f623d8ba905522cda1d0d2f908f634b41ac834f06be349c6958d370786104c9a58ba918d617c468982631a75062e0e0843b0372065423c847b03160e841ac834f1a4e12fc69543a18a9a062c1d0864b08f20aa4151858d0826110c23e8b0f26764a722c6c47908f62d0a0c5c54d087606e40e0819325f20654696858d069e0d7c0c582211975163623c847b177e0aa45a1447d88f234ac1548b38874311e423e847b17722efc1d08bae8af7275422489e08a9b10ec0dc81c1032a192c321928c897f104c1e18ba28977047c95e4445877e15f42ea861c88471fc47f38e9f042a3d9a14bcf03042a40e2139c1d5254e4cb4066416d89aa0f3c2f886830f4d03a60b6838301d108de04b87d683ff17648c541fb843a3f920b6c23703fe07ec2a680090532))))) (q (q (q (ReplayFast.packedGroup 6 0x24be0ee94b2819f1904067492d9d2a4b4c76d40d181ee0342152c63f054924ae5e991a682ff0c2c420417782fe05dc0e4492993724ffc4ec47eb811e0e32289d08122423ff21fac26d052a1072146c28d0c9e0fcc3f5428d8a264f143f5828d07e924961cc861c92472a545378997084a2a2248ec3e71191160e2ec858292334e1c4054915889e110c53f4909849a135c26690a2920b286c5358b2323d22b42480cb3f17662e2421289dc874f24045a583a7169d2406576890091ef241447b8908921b2d9c53e844716bd242e7189055064241ca483d0d7120d0f761ee94949213511c7dc4907a11a0f1485149059fbe3f2c7d94903a1d2426c1e490ce91eb4fac71c83c51c850f761ee83cf11e90f761ee9098886705342194901a34e2f1247ecaa708862a7220bc19b082e4af4576937e91f7096c14a854c91ef0f3c1e18fd091eb0f148444295852a4bb2478cfa31e120584743486181fe21841df48ed9c9642e4840831f21450a2e549809713ad070628d828b03820342465c05709d2232a475c8eb16960ab453948eb85520a9c55348b38dd6088c2e1423783ba08da369c6c522e622ca1bdc37b075113b604284ec8943128436948e980363672473d3490e9123965e9920e91c71bac06482170b851b1636289b491bf01ac0ee9129227920c65a5829b162d208e418882291b70f9c9ca47a79bee0f5472f401d803a1e9a1a2c34526a9236614891c31969234e121808c8d731ae415488d291ab0a8c1548af891a7270414d89b291a30a8c1548af4803b442c00e48cf888e2ef2458c8b114520a8c50748cd837a018a465d11109f91c0e81787032041232627583b8918f1bac1108652918b2c1c59185cd16e9230e7c28e8f043a3f3a33ec5530cfa02fca1148c1851a072245fcd291ace1b7a45ec641017522ee7eb92f318de34a245bc553116d227e1909096903f227c40f8221042e405a44fc89f1fad22e6705831f1f751f2e3e58de4916f02fc11f48b587060c3a459c9c7012e2a02458c2a905362862457c46f083e16d2456c01728bd07ee74c81fb1f1d03c62938a5681df0ff49c180f101de034c92d48ab81ee095a454d383041d229e29d8b82914b4aac8978ba691472e9c055914a9143020c28bc23b0a2d227e7c3821b1f41227650382cf11374e645e1483985be112441c4899843e3bfa44bc53b1631205e77a881721c122469e19076910f3b6c7da8223214117ce25c88868bdf17bc44885f2912b16544384893973a1aca448c22511d120ae26b90ec8fc33a0c41547d7a516476a387d0ed04463c021b1c65b06c506ce0dd81b281f706040bc81c881ef03dc07d460794ca1c3a2a6c7d70a9a0f4c3f0453389b6144c3028532868f181c2ec834706cd0a361468868910b453c442914f17e60f44874488f836a0df243eca6f13ee2a5443e8a58911b0a2498b825690db146c938886d041d222e2258449150d0f761e190cc80eb01d41ee4889937204844eb4887895614ca442d0a307a6426a441c0e310fd06ce0d9818e8dc30c6c37048818072445a256c2a7095902e60e880b890fb075c43e4793863e1e4a378c0250de115d60228574884f199c2134141839a050243fc1eb195115960e68564817311cc05c487d8a7a469a06fc2bf01bd21ee15388fa90f3424c84c83d31e691f861e387e1212121de3328b5081f703ec0e44875975e2c3c14f8b3890e31984a3e486f944e042459e486d851609b23ebd0d30fae460c2a6486b871a0f9c031486981f214ba433c65f1e8a467a432c31f23e1067e0cf846e90c719bc30f48618afa09b225ec14d0979217e0fe93c68c37176c30d485d8c92187a42cc111022600c225ec1bf053a052c25e48578cce0b22286c0b50a19053e1ec814e8bff13242ff42a195ee0a8453748539d2608647c44851843e084c75c403d878e00f21f2cea307ca3a72424d2df1091213e80c8ecd042a3e8a2d1c4db0b4521365348004909723d49f74849994e309410a8cf8908f113453e45af964a2ccc56d8b410b5e2ad2422cb351672287c59f88db166d210e5928b7d14722d9c5b8937d150d21062d984f0860f16cc183483fa05a4edc7794153811e0f640a982b6907b0934471482f905e088441782172035208e4118e1080db00e4036483ba28637f241cc43d1541206e40d8f76903b207410b82211fcd208e4118e20867b0cf47bb4837902e3bd2419c21704463aea3c9c4cd0f2520c64188e0304363812418c2170442385a417d40d1f1520b60c1814b097d1e4e01c879290574f0475e8219043e3e322f9ce910be63b2a0a7c14f056d20a625384b30b45209e25482f29047084c71a481fa7ae40c22f1c2b704b2178a40ecf6304363d9a40dcfed04263fd2170c2d505c117be83885ef1fad205e1118fd490273a5410e8f8a8c07015430181c8901f416471a832120ed20262078654900f382c402c2231bc9200e72e90e11fae4fec856480196362bb45b04285850e12c4161841f09620a141d447ff80c60f62258c20b041212c48d644bf897e2c941518af28c3719bc30d44bf85520a6c584447d897e11f413647fd9472286c4f982ab14611fde4da89cb223626923fac04d09b91fce0448dce8fe30f4c71e47ef8112083a2e0c6630b811d263a4850a850f146c14345e38bc245f225ec5130bc512be25e84af0a651fb61f6840c850f) (q (ReplayFast.packedGroup 6 0x288a30bc217201d168e8288413209d155672f83cf1cb10a8e75082151fd105468e082a2811f0544047859f0c0a182c26d856904920e3c074839d058a14b4237838b033e13bc9d343098fc63c2a16fc76509463c4474c408f871e15a4014826502a20d7c6eb861705620a6428f831905be0dfc3b1808e85bf0924116824d0052099414c851f0632102419483db12be023c4a981410f9e144c88b83d30d9e3cc49118f18811f023c0fa8101167105462b485f30b4615a41ad837f06be0e3c28f831901d200a414c8265009e054416f832d0612053c2aa8763011d15560e5819121510b7e0a883db0ad200a41328299069a0d6c1bf835f071e147c18c80e906520924116814105be20f40e5808f12a6144c1e98f3122423c62047ce690fd64704047842513ad0b7e14c82b7239a0b7c49841518ad200a41328299069a0d6c1bf835f071e503c2f9851f10a214d432485110aaa4c740a883b90a9a08ec49b883f055e0c12428c569281e17cc2da838f06fe19d46aa840900520d44132846f065a214412445f98c5e17e2261cb3d167e26e459b84c314dd1f160eb81db131104060ee87c4814303a401881010141214618b8957004221b21fec8e907f921163608f98907b013c62c8191119a120a41ccbd313e11f4e238847508ee2e322fcc65b0bf11d9e483890285bf0b7c20b45eb847e17ac05d463fa0da41947659061007a3ca2080c3d9020115ee2b683b8837319740dc454f81122232245c4d7110105fe2a7817e83e31984a1f40d783e2035a0f7c1ef0ecd108631f842082a700840a9427f857a09fa1f8c3f1081d10ce00b886a822b0454106400f878a003a20bc945107223f2182c57b128a334c04b8b81175249ec5d142a3914e477a0cdc2a70fd5052629b85390f05050620b84a3121100a61c78357069a0dfc1ad81490632147c19682f5005242a4829814114ce4ef49cc8aed091505060cd90a9239a176c30e865905460f7407f826d02060c142198851144626ec5968ad71686047405582bf028110ce41e8a7109164cdc513430595da0a9c42842a38fd62bb41538a92833742a44758aed0336122c3e98958805305241ab832d05ea0924162835f071e0d341bf835b0632147c074942b032e044412d8029019e4c6494080bb060a0be4010896b0396414c15183dd0a5e196421988310916288c4dd8af9168e2cb456b94b11685122e24587790eea1d1c41e836f130628945d38a1c907b2b64a598ad290632bb4167829b0e2e284c1b78ace886725642198b490fa752cc598443395da0a6c58a42a38fd62bb414d8b0e811f2bb45c14029832e044487882f5063203a4829843306120f644b58031011e072c10288b10fa64e6401488d5106100a6576802915960a8c56d47d38fa60a8c1548afc8867040c074884f07ba10cc41e884527322bb40fa82cf148a250438b485194e62a8c4958a8e82ab47342ec815505f11d8e3b184a310f1213e49e84ab22c11fae5938b3b29662ce221fc8cf154a2aa421f8a9e860f4e341834149871e05223e9cb9b179252cc5e3455d90a2214c42741c38376070c3f543a7853629820a4c35f02910c1e0679368851b39e477e83cd1ddd0526195832906b610241ed81490632147c0748249045a24bc1368103074e17942968531019e0c1c1c5856d051a254c2ae87cf043e1f4a1d3c22d215221d41d3895328ee25a42ae883911d524be1958249045a0ca41ad840907b6052418c80e904b624bc2f2852d0a62033c183838b233a15b42a6828c925f096c12482c5045a10241ed867510ea153447d83e912d921d635b83bb0ab920f65d689db176224bc5c34629a7d238120a4c35f06ae05222fac03925250526126840906b6065c088810321e650ac0748249129a08b41ed83190a3e0ca41a6806312d600c40e58149040a145411d8307074e1794298838b0ada0a344a9855d0f9e322488b821f0d9e3b4c76d92471bc10a36126828d0a261f3c2ce8c8923f10a36251883d0519105e83e91211ff10e9e1168969082e144c2ae85f511620e9c418862915da4d0495e4417845a254c1dd841710e925a64848969043e128c76c496d847625724b5c3d9032925a671890551fe622fc8394967916e09224b2c51708dd233e467844d08822f024b1c467032d0eee1dd8e051ece22fc7d249618a2a4dc4909495f8cfa09221fbc3f7039124ae29d892a92bb0704237495b967a2bb45d6423d847a0922428c851109d1ffe87890f30ffe06524accbc315da2d3247ac8f51cc9255e89b823e829305240474931924624c448049479ea2437c1e690c8927b4bd40a6893c8af715ec4a34955892619d24a9c4a312120f3c146c28d1f8524267de91211ee50936484824d1f7213247da4951998a058462a48c187d60fa4460494fa0aa4b4c7d1428da2423de207cc0f90519063e0f1818e8abb3fc4890904c810b16ac2ae405f810a017c060417782260e340bb494d87ae24ea4a4c6312329251e4a389d6919f233c5e3494793ce110c4ef494383b200a24a0c6b50ec204d49648aea8fef1fdc4c2493f807601146f6493da2c24bd42598210927706f40da818e926f240449c89371672477c5d54937a38e24da49ccb8113aa2cdc2128ba4926f284450f9489148524ce8e08b1a80eb00d47f8900f2076413c828805700e924c6226844717762d0c5c7842513bd) (ReplayFast.packedGroup 6 0x4ad40c880230c821d4c05d40b781f20a6428f8923016e183c15b8901239a24e426184470b92239205bc51f053203e449180e90936072c0d881110c6214d405b82b71202473449c84c3088e483a05bd27f016d044649480970d7a2d8c9fb8b1a81f321e4442928925fa155205bc6090a62093409588c90976391407c841d00eb2d8c53e8b1b187a2d4a028c02912c60d5c1ad8381069a09b402884990ce201d41fa8295016d01d6a078515231e0a241d48e4502a1014624d81b1036a014406782a480a309b417f81470382187421b852f083a1adc717815080530d7c2b4807500a20994014835b073e1fd4132802904b609244b385530a2a056c21081112546072c829837921de51dc29783dd10010de6462939910622c7c1bc8a1a8843414c0fa868b15da19a450d8b2306f3250c568407580a209942b480290fea01d41bc835b04920a940888113117a4ad21bcc4650b62033c0da82fe80eb099402885690a2a01d433892e908ca0de21ddcd291c750c5e33884650a62249203ac51504ca00a43fa835b00ea0a960a8815b9c5e1af410f876882a3060c829407583c64a8a028c357011e103c028815b0ad2123413284930c3a175412d82a5019e17941ab824d011e03a41a685310732138c12484f1047e08b496a81bd07ae108c236805703f21b7c87e87290d9e01d42d7877f27e64bcc7cc407588da15743c68eb500e901460ad848d092a15a41ab808f281e17cc1a6838104b60994124822d0842054496a83a9062e01440a684230aba11b41dd876711ee17d45f243bb80ea20b45af83bb0b4501d603a832125a624b49f982191f1501d636080750c8511b66ee8629042a087c70b442181d20fe408987fe87f3108c064818327e60fe464c912087f3413445f8e2a82b7124c246849504ca1454951815b06f318742ed88a882b7099424684950a2a4a8c249856906ae023ca078381231e0c5c1328249045a08ec0ad4317915a05420adc40b270623041ed85df02b6210c0a0891512190b2e8a88366813b3fd445f9058804b0094120809d062e09941fc81e106b60b2c1bc43f9804a0994120809d062e4e0c943837987260e5c1704317804a02741328802813b02740778024860f14f42df42e1881e212a165d0f322a6142a155c6351b190a8e17b814b25b90a762518e0483eb2c7c1538a80833720f45a882ad14ed05461898403062d04ae30786090a5a067a07cc0f909463fdc7f58e3a81f33ec47b891751c1503de07b84a3054608547f58e1881ef128c1518feb1bc1036e51b82cb150903565428b2316de0aac5be40d196422a0c5b682ab16f50186030812a804b00941cb81f50a3e091c13680d101f2035412080d901b603dc1c9838506b60d340cb90a9081e212c0aa88610a9a18fc0cd887c828f009c12982f881f30d5c0fa40d1804a09b41cb81f5048e0d7c33a8393070a0d6c1a68357032e035412080db060e03dc0688ce7081e21842a680b78d6e18fa012c0d903ea0d5c02783850726036c06a8241048e0d6c1cb8025056a11b49508c59032217cc33a84af242602dc0a3840f272212f4210829d0f8d00961c9824105320e141cb81f506ae036c06a80d901f2183c304852d0a620ac41fc9213081e05440cf84b5004a03220a8c4bb0922391445840f98726090414c8385072e03640fa8357009e0d3406d80d5048e0d6c28f940f0be619d425782b7239a103c1708379050a03e441f854d02a10de614c80b71c8a4bac09388b10c9e1082170c30f1c8a14320fac0d50482036406d82e106f21f8413681f500c212941f785ee86f30e4c1cb82e101b209041bc82b1070a12c44044379872e0b8406d80d9048203541238675106e0de440482870e9217742374837848e19d41428808836706cc28581b308f50b8617080d910070e5c1c987cb881e17ba170c0d90482030c12c83970726103c40182e1106e22e411187ca85c3375c401865527ba023447e82231ee23e4c7ec8f0f1f763f142b980e300ee141417048fd9d4a37947f58e90816f02dc0e4475d89261d72475cfdb063e3ef246acb9524522b1a108c271281e0842449c54d091a1072248c409092210722ffc0370bfd1fbe0f5800e8d071414a1245c18c3245dc449450d8a1a049656e8a2f024a282228dc7ef047d13be187939509de022214ec6830d79062e8bd85c08113022414e851b0315233e188830f002e5082466c077067522c64998b60816f02dc0a748a789be51ca446cb2123822dca43acb7723822c92435c2251c09214e0758d1106421f3a3e3cab916022d8c3e38b668f1b242c3218e2d0f1a38dc8c98e288f1b38b43c68321232641e23c6d05b078a01d2144c08901ee0a243c641519cd205449f648338c8a494a2d7ca5f22be060a20ac9610829143641991c115a216bc58c8aab163a29ac15f850c90672c7c5ac8abb15022dac4198b768193170c06482150fc91a0e38182150ed1194e11f88b7272914ce26a8682811703f4045442d8c8e18f4299415b8b861f9410f86528117022c216815a90a31f3c075831f083120f615482a7155120ce05a80b89057204c7f084cf1fc5204e26684c9098e3f922efd2bb22a2083c2ef84308fd713e49c347e3844a3a523e7d1d9102620cc8ec454fa22e4f4c41541f5839203dc2a7410183ea04023b1c1f50ec607544dd4765842e3afa3b1c1f50202))) (q (q (ReplayFast.packedGroup 6 0x179c39080530e4501e616b807d24bd014e2ba81c7039a1bcc699813d151615cc07181ed07aa011416980af0502141c3c1805308721394073405380a601e433b40af8b5a0afc08e80e303da011416987090e1a1c1c37f87b9035e1e542e78d89015e13942ac85030466151a234c3e70815111e1908d2e88734c943df8d888867251c1e983c72199108e299813287430b541d041b3927606ca0d1c1a30442185a0d1cf7f04363e620b4c1a30eee1aec0b444219796149c32e87a0880337644358e10821b3c0473d8ec301c615cc086436385b20d8a0ddc1bd03750a963388400819316cc06441018ec61204080427f848e0a9213ec27d04fd10562a4889c87e319441f843478c0a0d1a077c30d01dd10062ec93a2838307048fe41d1839a073c0e88982851b0a3420083e9078e3bc2200c3c507a639da1ffd3e707fe3c5c1e38fd087ff0f141e98f0c80eb01d44e142a5a5be0a9401243f98a2a4b7c47342a584821e6426d82a484331f84424836504323282180c3010cca199c58f430196ea19b4591417583ba47d40ba427b80ae00ec26880c7064213a43908d2f1b0209ec18090fd0ab607549b98d1a87ef0c743fd426184c21dfa1fac31909450fa66ff8f5f1e2e0fa478b83571ec20d641118e7e87d34bf479e43e380b2337496d43a9a082428c6998f38873b340c7ed437b916e507c3294379a13a398c18e90b286c707b49864353a63a102a18bc67325690c366a192e30aae09a40488cdb04ca0c341ac8c2906ca318418b82131a110c5e4098c1909d21b443c884fd0642208a186cca71a6a085c67c41bb837606fc3a4430987ee11ba17cc0e519b90b7e16f822304423a7a16fcff5043e3aa2152c25d08290a562b8863a85272c9458e836314d509361ea8578847b345498f8d2125b60f8c982422b84561b5c394823d208641240638e2684573e5c1158ec70446412c1ab824c84573e5c06c835920861364115903f06be412c10b900d01061a443408f24849b3184821422b9f2e0884115423d9f2e0d64763822306ae412a115c35f209507e60c0837b01f507be72f90990642438a065c0cb090d05d606688350ec500a6014839b01d24ba4194867102ea11a415a911d0b42187c91781410d6500a6014840b25d100a6234867102ea0ad430f800900524ba424a8193032e027c1ec90a7245e06f441981411182100431085a108160c341cc4175856a11a4014835f032d00a6014834d02e906561c0933882eb00a415a92e9092a19c423483530c3e0d3c2eb819507024bea067c72505d9030627c891880530e5c1c0838f263211a4014818706be026c4198621245e45bc11e804901d20e34200847927120c341eb80c080530e541cb92d7072e03a41c792e90ce211a406781f902ea07bc2968531045600a211ec43925d108ae302819f081507be310934506cd033e98c92e9092a11a40f7864f072e03a41c792e908d206ec0ba80cf22d205048b784db04561004205422b8b3e50020fcc46925d212540f7c2b5032907660ee90f68227044c02741cb837a052c28d41c38e8e46d20e0c77b035246ca0cec57301c61c2a0adc1d500d6199ca1a92b882ab2dcc0908b2082a707648cd813482a349c44b2414f9ce239f410b8e6c8283190442e412b87861632030c3ef00c1014606d8050822313e453340db8ad24b5a068c3e7108101461af80d100a2023c207405182560344028826904ce15a408840d1871e014426d826904ba036c24980d10b3e181420580e90ad20d5c124804f073a11bc0cf83e90a2a17aa06dc05109b609a412e826701d215a4124835701a2167c33892e90c2218141ce849b036206d414982ff22a20be40f78155004e107c4308e450b5e18fa068c5691aa9032618583fe80a30d7c014c56900a2023c2078051091a023c014851f01d20924116835701a214d4288823b0aa608f42a880db053209640a78531056a0e2c2c488db08160f6c064814102a2254c16f851306120f4c10a8f2082a3248c5b193ff1635053e14c808f069a192429a804f091a125428f80e902a6102c0e181c90272053c219889308622404a3889390b92054408a8b1a82a31f149fb866117622e144ec8ae7148e02ac0734115967a2b5459d89b910e6287a06dc24d1bae065c067826d11f6056c35b842309d24fca068c051011e0d5c1268029009e0924249848d092a054412c83810816034428a8753231e04540c883f1040a1c7c15b40d188160f6c14c804f045a147c11f80bb0bd6028c0de83e907ce0edc0c8846f0e3e1714064884301a205040ce890d120a225406d40f7857e0aec56840d181a20356541899514f6109453540d18382034406a87fd0cc64eac07b92c7112e481a07bc0f7045626d20e0c0970d8a271405c89cc82a301440478357049a00a46eb8249045a124c24680e9032e11f4136838102a2187418b81c109c623ec0adc42308da015c0fc86df21fa1ca436782ed222e21120a8c249045a1254a07815102b60fe2047c32b011d056e24984950a2a463c144895d038207243ae85b482a30ea49c48289047d051e4d589c113da446c4c840518ad20144095c357011d0146014805102220a641ab835b01f239a4458876912b613e4969909482230d6c0cb835702b6108205bcb6316362d4c21289c280a300a41ab8051009e0e041a6835b01d2092405b81e30906) (ReplayFast.packedGroup 6 0x26020b5c9ef016227ea094c2ff2712214206ac3ff051a0854111835080eb0e8c26f82f105de0d6429884650c420e5c1ca8249045a0e04338861905322e740ff84a70052179412c8dd7025217ac18980d507f201d206ac40b07b60b2c89082d90d8a03549c789c5132a26140b589c285b30a347708e8b29023ba2165c7f701aa0a347558e8129023a8a06ac09701aa29f411183fe825314c423286710c32176c5ce917703fe12a426282cb04fa0f6c094802705b2083c3e780eb08324b6c89087350db2445c7b18e81043a3dda1fcc433128e0fa41e28f46874714c423284df04ca18821b2c30524e10d467919033078e40aa189c86d00420c361c0831282530e0409442b985960ae424a92ea800b00144554309800a0c220fcc00503f10c1600284ec82a300140a841b3800a06ca144c005051105de002817685b3001448e42cb800a23220bdc00502f50b1600288ae8587001421640fb800a03ea15cc00510d1067e002819e855700143014295800a1ed2069c00501a5015600280548523001420f407f800a01fa13ec0050a5d091600284ea8467001425d4199800a0662034c00500d108c6002846e839300140e4422f9386025c53e4219800a05cc42c817d00a9080e4688b0d05362cca100c0ab02e907de84e84a31fb901b61e8806c83a32e7c16541bf81660c420dbc0971505050e1cb80508277075490240e783ae48ea06fc1cd2551030e4038e5c815b4ee427c82aa80f74b949578426804b3c240568f27004a3cb41ac807a815b37bc78492fd1e5501ee1118e7280db0f3c1f440259bde3c241ab8f2b25fa3c9a008c0050049003e2b883cd01ca33ea002c00f04ba0044652800500da0d5c667406d8432305400281d1114e2f9c9128c55262a332c26f8c1903d619340df84c706aa0d241798cb1086e006c16b80770a0a475492f8577196d0046002800f09be074416182c505e60f8400c8305041200446268c1d04ce084c424401184ce108a007c1b7001e00441228dd30432088c6284011801e06dc00882451b920b0c1628223042e312496e8d088023003c0db821900222f7c0e8800509ba0c32008c219001e105c0db803906a2030c18f801100da306427491170d9e1b54368879d0f2213ec06f8245015a088c03d40df83a2001460c81eb05b215c42c3859b0f060f1429084dd06aa36ea056c1d1000a324c6b98d9928e612ac96a406d863e0d4420b81d1000a4bcc36a879d052a137403d82231ae601b46cc407b83a200146178c3700db0f9c2038381119d004600885b9018613e418f800f06a2306402b8417058a01ec0569409140a293c03682910e361c448f88381147d02b627c8a2480f707441ca840e802316e410c80c309f2003c01c8c19082e01ac88b86cf21fa346c08e8011257a01e403d8b47072e26f203dc247072a26ea03cd02517a9004660c8039222e1b3c87e8d291a361bcc36c85b900ae13a409780df0ae6038c69980ad05ae00441b282cf0e261c1403d822f046201e203dd1170d9e1bcc69980e30daa1e7436b869b1866039c03d92151295039e0848098815b30640f587830cee07dc2a082030ba2050c0568bcf01cd037e0978c190072445c36790fd1a36047469486d50f3a16dc2dc805709d207ac15c92e50e021bf437f86ef0e260b3c1b282010746163c13e86390466037c36186770276252a1d1cc1903d60ae43c18541046a06b4056878b0cee171c082859c840330640f5823104fa08043c1436591f2091c3fc427d857215bc2b8878b17b64bbc5e840c3801e00e460c8057082e445c88f86d101861e441b283a280f3001460c81eb040609f403c834917ad0a0662d87c084330d64002400f800a0d6460a8cd51996132460c84e9036e00140f58be7006a09146678219198a0d2465882d70a0a01dc0078cb725de32942b9925f08da4c54882424583a2137400241b7848a06dc14081b7048a0014026804b00660fe220bc4cd19390fe60028c1903d615a46268c091926374c02b842f0d9e0d246c282d700ee19dc07180e51a3e4bbc6cc41b7836e0912182c0050096006416182c50446085c1048c1c836f147c1238005009a012c3268645037e0e541c183550692186421b83f90c8a193428f8619036e06fc0c882231886314460783d306090fe6002804b036e01340df8191182a254420b8cc4848b09141cb92d6848b0d440e8840e84330d5400241d1800a0cac1a841c583a24eac41c40db8b5a0912002c00501b608645f381c5061b088c60441c5838a06dc16283f9042a2fb2002c0db000a0c345ef43658aae4b5a126c4cb24ad036e10c80db04ca001206dd3111832015c614803b0432036c1908365018601bc34a872b04ca099c88f8c55049a33521b2cc290432036c96b8c190076155c22342818ad2333a06dcccb0502030c06d42818502036e06d82231b910a0660c8645036e0b148de821506320c746848d6f070a0a1210cc4390a3e4b7c10c843908f2306402b8c2905020d94002830d1892314419085810ad24ca223cc43925be2fbc5f3821317d908660488423043110e621c809108da108c667446d844a088c653443986ca00141868c2504423132140c2811099108e10f88491a690b4e2be92d485030c3400241c787ce4c6a0d1c1a327b102be16c80e51abd01f61ea84d518c9014e2678573006e108c12685990bda)) (q (ReplayFast.packedGroup 6 0xc4e1118cae85fb002c69e808b06cd01760c6834900b909be1118c5680bb11dc23a82231966333469184e70e7a1cbc181805d193d0136039800b00da11dc239847504de356c6d6804d06aa36f41e283d31b363254a3983490956361c6e592d500ee0cdc17e8d74809b002c6d6826f1ab601cc1898d750692361c02683551b79013603b800b00da11dc23982d1066e32543a0804d0eae0bcc1d684ab28b90c4e0058dcb04de356c18983491b0d0c4e005847708e611d403b833705fb1cf439792db18150b4603b847708e6512c0b1426f801636b403684d500e6002c1688d7504de366c1f3808b1b0e0bbc1e78cdf1b79022e1f3837706221f4c045849500a909be005806d09aa0f2417783ad1b0e1d5c1a5872704de36f2168c00b1b96010403684d500e6002c239847106360b44a319147079e361c6cd8dbd091a10ac5b54073801601cc0d6832b05e306346ad41ad8016023c6d6418d844632aa047c223198101ce039808e82670b2c0c6407380e60c6403684d528c6010400581331b0e35d416883cf069636f2099c4d528c601040c687210e4e001c3b782fb1aca0d2ca2c8d6c811f01cc0208319001635c46e58c07031a445415c4073863201b426a9463065201cc036946d069635ea039c06d09aa518c020800b02661c9c6d68d7b0ede51541a58da2801701b4005835700e6135418c851f08ee11c41a6839106b60e4c1c7837f035a518c6bf83cf170501ce6a5800b0022023a005c35700160c4c036834d05e20d7c615807318e20d6c6a894510e821cf43ab872f05fa35141e283ac85fb0cd469e82fd05f6355a17ec3351a7a2fc418f8d5680170bc4036847708e61354005807705de0cdc1e787450db20d6c17e4335a5aa0f9c25984c1062a213c45642fd98c2331a005c31305e201cc1af806d1822002c1e782fc8017002c17ec35b1889002e23b847308ea11c418e87210e4e001c33c87510ede0cdc19a83ad08a2002c24f8c390bca0c0c17e8c30863b163460b431385e20d5c1af806d06b6352c26a946d05de30fa178c34d00da0d7c61a83571a7e01cc63d82f106b635fa178c26f0e42001c1788d6505722fda178c2f1079e09bc3908751075a35dc2f28d7b05fb4b541f384b3116a17ca039c357069a0d7c036847308e201cc17e8d3f07aa0c4a17ec06d06be0d341ab8351099201cc17e839b06a2132403982fd0639058e2398471289901ce23b847308e230ac61a83d506b6440462287210e4e1bcc33c876f28c20cdc19a8453183e01cc2808163041e309c13c82831a66308a1a8cc4b073a11cc23883511a7e0c4e1ad91011afe0c4c393439d87aa0e6e1e9835b1aa10d4618e84d505dd0c76239847106b65144a358d5086270584a3342fd87aa0bba178c47308e209bc1e7876c85df514439d8bb685cb51446bd42d9870a2cc2168c31b02660b2e88a82fa835b18e423b81a1035a18ac23889cf0fbe2e4a036c06d1baa30341ab8d61069a362c1af8c5328a219e439080c71ba101b60368cd6855701040c6c4d105d101b6155806d0d9e19e4a29818c857311dc23a8059063a0bf2036c0d909a601b4024868107d10aae1118c52831b0d3c6c5406d88ee11cc238821704420d3c6878d391b161b6c1ac8187031a14140ac8d611b8a0cd403694688503121c9bc8ba684fb076ca0a42778f0e0542113c055062107ce03581d50ef21dec35a86a5026e06a409d414f86b20cb2086c241021904fe15383a6821b053c09f8aed0219053e500810d1586091c56080c1157104fe1cd8abe8263149c8ca410d84822ab206ac2df1d0101d624a82aa807b00f42328671071e0d64908801904ce0d5c30f85d70bb6083c3f0403d88ca043401e8075071e51cc1ac83570c4219c430c82f3003249c406a410d86ae043208bc0591e35043603a839701d2119433881ff0c322e742eb85d50b0609f400d812705e6100c835403d80ea0e5c074802908ca19c42f28395071e0e041ac834906ae18840ff8619173a1464124826509c60a6412c82f30032006c938827d021a028ca3887cf01d604fc01e8217043a045a01ec14f007a04c475f85731d5900f611188c31f0600f42f4414f829e08741118f06827f071449c80b7124604fc08a82bb05a21c5c38d87b9035e07cc096814f1e46085478a41f3941629240588a46833b07cc2a7416b9eba3c4c1118e7a8263375c09884c90b3a1eb43d987510db207cc7368e8d1d261f04747413187d237ac7788eed1d323bf414092f2825304341244117822e3a347478e930fde3a6208bcf771d023dcc7bc8f6d1ede133c341410d8aa208fa03ac53108ca137c31086710c32176c01480750746171414c8b9d22ee07fc17784ab0952131425383970bca0e541c083590692092411682591bae071409481fd04720c4c3f982b9021a04541ff828d222e088c09886cf21fa089c41d410d9bae0b1c38b87130d6a1ee4382810d02d6045c098839d07fe3f8c7ca819d1e2504c688b82232401045e13b82cb07fe0fe40988495022e0722165cacd23b62b9213bc11d02620ffc09b813519d64d4c4754131a22e088c36790fd0ea2089c1728e631caa04c43e08e4c844f34a418f900082d71c5437287170dfe375c8f682d9044e4f4c367800721fa1bcc6e183e504ee376c96d8ea6821b05ac146810d148e13e4524416b93fa05ac04b898d2396) (ReplayFast.packedGroup 6 0x32520c6c01f05c60d9c036833f08e601b41c2847113be0dfc5b5808f032e0a640d58a4d168601ac16d4165811e007c171800b192a49741db8dad038e35d4099c31b1b9501b6238847708e62e3c047813306960d343e9801f00162e0c0b2818d19160f0c6408c85076e071c63a806d192106362388477170611cc5c787d3003e002c1e883cb1b26368c1db81c71ada01b46dc4165811e007c64a83d11b7904ce239847108ee2e3c047801f05c6002c2c5863303424c645cb846106ce065c28f829910e22cb2047c269001501b6001801f00820c6c099401f8006007c036834906ae05940058319114e098c1aa808f031a088c66382d1196506366de82d11b0d023e00584df06320bcc00d808f00160f1c0c6826f0afa456c17283e704d60c7c1118c0a85cb088c6d6426f8446366a135c2231ae906360058be9198232e418f857d22b60f9c65741659b96088c666406d80060bc40368d510006002c1a68d3f28a21d042b4876f1aaa002c23984710bca184c22a81651a4903261e383ae80db01b41ad8d5a80db0634001401f803e0dfc137800300da09ac00f80c90016162c31b847708e606842388b8f08c2065c14c8b2d0f622e52137c38f003d0326638838f08ee11c41bf8a8f0016057c0b0847708e235446928615172e0d6c1c883930191007e23b847508e2007c5b4838116a9053622e814d03c6064200fc06d04d631c4001801f04de35440b080ec84df09ac1a8801f08e2002c135806d18e2000c540815f1a4a18545bb847716b20d6c1c1838501930cd46ad401fa8b601b423b8473003e078c0c8814d05f5007e135806d18b2000c005847708e611c45b58b59122210d40a6801f09b60bc200fc01f081e0322135c06d001611dc239847508e2137c135826f08760d2418982e516d62d645b48911086a053400f83b103220c2c44742e5887631640cb800b064a0cac172837f0fa50b9626f82e4862709ac62c847708e611d40f18191029a0c4c192832b070e4ad49618b8a862711dc23982fb87022d5a172c3fb056a4bc2137c3550006331c1ab82231b7909ae001835706aa09ac0768161011f023c6de40ed88ee11c4076838f06fe2a3a135c35704c709bc64a41ad82c2368a076c47708e229ec1c08a8080db002c001806d01da0bc4005806d01da32ac005821f042a34949ad8cfc81db0c94453406d80da34f41ab83131ae901b603682f100da355c17d80ed069a34fa076c7310e7e5142036c00b268a0d2402687310e7e0b92026c2fb019e301a001c00b009a30440018c2b06ae229c627834906320c9461a8c31189606b4a29405d8aee03b41da4003987e000c627804d1822002c1358c170442309a001c04d1822002c02e806d0c2231141e18c390afa4b546188c4b1836132c18d807300060d3461a406d80ba002c26d835b188a0f0c9788c3880bb002c26d805d00da4bc4005406d80ba0134608800b24720f9c618847308e217943088c4508a22f841d1876a80bb002c0268c1108e630e418e87210ea231ac1318c22809b312c0368c4500ba30c41ce8c2b07a201321cec47717c20d5c1a48d21189e30d41cdc7310e7e514a02ecc3f00da3114005832900ba0f1c1e88c39185615f41f39123242101765f08c3f06520174615834906ae30d460b839d189d0176190805c80db01b41aa8c2a80db312c1ad834b189e30d4a2986790e42031c5f0404d86360b2c515400b809a0e6c60b8be1009a0e6c0368c4b0016313c1a48c35073b514c316874487370d6403640cf88ee11d48f2406d809a002c036839d019e30ac6ad8cab07361b3c245439b8cf20d3c176d4531a7d033e067839d0736002c03683cf079251b46de8d93198e122c36780070cf20ae4a298d6d075a35fa067c39d073601b41d384d50076033c176872b0db2122a067c00b00da331c0678cd0874f01b40058d5b07363544a248d3f009a0d3c615439d97e20e6c036839d079e300a1cec3a70736002c1fc8dbd198e011c1ce83e487f32fa4005806d008e033c60543a780da0e6c0268c45079e0e9c0238c1687cb0d3c6bf40cf89aa033a1d6c32901150e9e03684d5009a002c6278c45019f033ca2a43a3800e0ae21ced34d28a50e6e026800b06ba0d2c6278c3528a61d1436c804d182e0134036848b17c106b6a32873c80bb11dc2388b6107022d4a026c06d009a01740d68041099e0bb4393876f28aa0bbc111839b073a35fa1cdc06d009a01740d6839b08ee11cc1d1837728e90e8e238845908c251bc5498383070a0cd21cdc041099e0bb411187270ede51541cd839d8696331a1cdc041099e0bb4393876f28aa0bbc23984711afe35ec2468ba308be2eba0d6c04d035a0e6c1a4822319650e6e0d6806d009a34fc1cd8d4506961d546a8439b835a34fc02e804d001601b423b839b1aa217c410e8cfd073a0654152833f17110e76a3a833f28dd0e6e0d68d3f00ba11cc238842b17460d462468d4a835b0174036804d08ee348c3a0876f28aa06b46a8847708e60d4422c837787022e021a8c47708e611c45c18ba30706117c5d58527175d06b61aa84771a461d043b79455011d017602e81ac80e711dc23a924880bb01cc973805d011e013219ac527012e278a17ec5271545023e1118cc680bb01b402683cf078a0f4c047805d044632e202ec04d087601cc048805d05fa09bca3984ab25aa)))) (q (q (q (ReplayFast.packedGroup 6 0x15604d8218806301241a78083006208e428b805506fa053e0a7839e857701e458d40d386a601240c380d30012026c1c640d382e6034c0be81c9059a061c004840f07ae0aea166c09b0597061c004817302fa01241c688590392034c05e854a858b39749798fd68587364413642c1814606943ea823e842b17a410a821704463ae215dc39104910ae620888cc8513176c1ae886280fb01f49e1402783d60e8200cc019004d0636159818c82bf011c0af41bb83ae4e720d8c1b1037506f60de828885430b541f1428983620a2213dc27b1eae3ce41e18f4a84f746ec1e89496846f08dc93781a505821dda0b4c44b226205a4242426f854e47020c6d28104ba186a05dc18d0802088c10f8e34804f009c04180ba84d70b348e4889a842b3bec10a903284c701046448e07006a3a220f9c3210076134468b400387aa000a0c9c1f32465035e33087d111fd01a60f18467032500c60049171010605cc0be80d700620bdc11c8068842322440fcc07d11323f8203ec2210fc50116022807c803b0f4400e41f7808e24fa021c0450086441a0e3ca5316f201ac4f440fd81fa4d82099c13321b20f4c7a6413f827e0a820d7c2bf05760af456541ad86e20cf20d5c31b1a5d0106020803b008e37620d3c66d0cbe21da0d0cdf722ca393a0cac66704f906366f48dd90442377a0b2cabb11b2271a0b1c4d3085e17c4250415f80724f52099c3c5078e0fa203fc3d900fd04ae26a93f4821f0de40fb40ed903a206a067ce3d1ca238e2064c3ed0589014e2b382308007000c029408f800648da045c0030d9101ce00181ae80db000c3cd405d80061e2202dc2dd0da610a459289b524de08dc3bb81a5249501365bb89c715022c7c33084ad034a21ea025c04b16ee2a042278b608097222c4238b66803f38ec72c83d11bed003607d82b6801705e40fc4003801a000c005801f06b234f200fc00d001635c40398321094632ba005c0730016013400f804b1aae32ac03682691aa231c402d8d45019218b43ad405b80da0ca4005857d07ce071c04583b9004603f48d588290629012e001800b00960c9c908404d80e601346d38cc10016016c1348c8480b7000c02d857e809b002c194806d04d201346dc8c9100ba11a46cb405d999a05943ab872702550136005826900da01cc19080ed009a023c64583c300b901360398321000632e41af8d9b009a033a076c32908ee11d41f38b5507021012039c073001a002c5ff8bf517d201b46018c610dae1ca42c6812b07a22fec1698be280e70034001800b17ea01cc5f8408f8796513c3dd407389be0c941f0405d80161eec390875100ba0974633405b87a2016a00fc08f1a9500360068003003e0d7c047810e803f03b4047801f1a7e0e6c039401f801a03b418d8d8328a61d1439e86d90e5e007a087c1331ab5033e1a78d76809b514c39d8508801b023c0068bf1019e1cc439f800306be0d3c1768d5a801b013439880070e7e1c84284800d19a2514c2848cb301db0d3c001408f86b2000a039c07319c501b61ae800280b70d746d1401f857200346058be9008e4f4a006c35f0007016c1a5808f001a3214036800d02be023c00184770702007c0a681ad1511007e03680ed001a016c0018195035a057c00f800318d21c9c3b7847308e2114c10e8d0681db03b41a6805a81db36b4006c15f00b6000c00f804108e611c40b1800d01da0584229876b0ede1d4439380c918d20b9c18c834d00b635d40458d9a81db016c047801f0016162c1a68c5d192a2f8c13d8c90801b023c0768c910006007c020847708e611d4238816108a61dac3b8876f000e1ac43938bb7093a0c0c006810e82c7331c0478c8b003e1364340815f0006007c02092fe82bf007c0b183d11b460f2c6c9815f1ada03b46dc4163811e007c6458c85078632040af8c7501da32420afc3ad00b503b600f84cb0006010418d82cb05d1016e076808f0006007c239847102be35fc63d816107a2114c3b7872700b6360a0afc0ed000651443a0876f02be007c00182ef0996023c6dc81631921057e00194510cf21c84047801f02be32440638be282bf03b400f83d11b7203b400f80c7180503b60af80ec82cb0f2c1d7415f88b201b2076c0ed00da11dc239837681db03b4036847708e60e042338a8c81db01b4005858b0c6611dc23981a70c5603b414c861507022e442b28a3a81db01b4246808f190a0684001406d88e211cc076806d153a000c23b8b8f070a025c4ef40ed831a117c1ad806d08ee11d4238815f15362a3c0768a93154e05941c182fc82bf01b4001847102be51bc1c2828a82bf06341ad808f0006098c23b8471021228f4001815f031a117c21d86390c6611c41c28383012e279c21089e28343057c698418d831a091c036800308ee11c41c18a8f012e273a0c6c01f05c6002c0c6833f070a0d9c07484db0586084421881bd0afa0ec41be8d5509b6182c296829107150636036800308ee11c45478097139e0e4c51e946f011e04242078c8480db023c005806d070606341ad819703420d0434e41a180160634047835b032e184c14c851f00da0e0c2c586390c6611cc315847117762efc2fd87cd0f4a2f2a0c6c06d07060dfc00f82e308e611d4238818d08c211aca2d8bb517762efc5d181a10356149c6e5925d06360f9c6ba41ab8a4e36b20d0c08f0a4e) (ReplayFast.packedGroup 6 0xe54330856903663adc13e803501221f2c15785690152040c2f2804b072a198415482c90e2644cc38d855702160d0410587e10f9e099c40981ad11962bb4072410b8cc20aa416487130e0a2bb49d94103872a15a4081810b02fa0ad4235922e8207040c085c24301520c04123810b1502271c04b816482172bb40544103848602a42b4817d0332063415a820b15da02a41808569048e059404887e08097091c1ca804a81530e0c12380a9136a2c640558395163e03fc5918b251636196c67f859507be11243178867044a487a07fc1d5143502a61ca82431556091c4da80a9164615a458f81dd07062c643a587750ef644cc35293bf019a2bcc0c686c481cb1c440eb8569048e271c56f8abb16b214fc08e922919b248ac9df91f100ce07f41978b0305ea06ac1aa8215239a106c5b540d781ae0a644468b7901ae014401782671642039415a82a515062db49be8a3481cb035c133825916f200bc5bd8595045609941f480e305322c8442b87170f72245c48d80e5055e2c1451a85cb03ae4d9c43882cd0b52169c29285290df6093a072c0d704ce09945bc802f16f616541f48a83021228d206bcb21146a2de406b8b7b01ca00a4541805103ce2db49be802e81cb2dcc5768b2081af00bc06b8b730892055206bcb79146a2c840eb8661059e1c543d780e503c6119c0788b05053e172c01785950766035c221801928fe2db206bc02f18fa00a45b68b7b0886035a07ad2810566097431040e5805e2a0c15681cd072e0e044e48b5b015606dc8eb82188133040c0968072802b088410f8edc80273e8400983591d0d004e16e80911c0a00441ab834906560d547d38f9d1f46131c282801526864d142558fa90c4217c40098b6701320f147cf80f5077e31f443a4013863e3e6c96a8f9f26560f142b8874100261e7427a8596813317c45438097139900561ab8fa706923e74282807705ae0d547d1832b1c0a00d40488025032e23c407f82e11f3e1a5c35580e526560f1c04c810b0e8a01ac032885b002903fe7d38f9d1d0e07b407f82dc83db0aec7438f9d00ee00d439e873f0e5e07b40718f91077a0f6c1f38f9b25b60b7215dc0571ecd07b67ce82d70cfe07ac7b340ff8a0a01dc16b84c7006a348c19d836908220aec07f8f9b1f22016427381ed01c61a1415086cb07b615ea170c50500ee0b5c01a86792656348c19d8f9f06d2104415d80ff1f363e4402c81ed272d0b7616e809100a2224216ececf05c2004417282d3004a0d7416e42e580a20b9216ed07307a20b72172c82f20ed0b861ac905685bb4b4c7d241bd837a1fcc13642d99f2a3b0c1119046835715a43e785690aae344420c81ab03590b4e00c917084ff0064077419183e634a2039c091018a064409c8072848300444da41e187022d720e5c1db0a86470c3ec41c98d12020604083211a1506ce05480ab156d049626b81248237046408d868482870d748e640c18f4e38ea056c94910cd00461c981b3072e091c05680110d162232008c0ad002207f41c98397018209041c282d2818302b400881fd072606cc1cb90a9018209040a140c1a5661dd48998aed24520e1458c40ad802207f40d983972152072c12080c125662bb40568775156644cc91482d881830e5c06081e11692072418341e1872e091c20a87130fd609fa0e5c01103fa06cc1cb90a9048e07841208385039507861cb824715da2d345129399227a09043ba9133048e2bb400881fd156248a40f0427fa2660e1446a40c1958e2abc0608a028023014400841e1870a2cba06cd3bb0abd004606c801104ce1f820e5cac517262d1c9149135082907262c58010836709040e4805103c2004413480d9036609fa0e4c267002103f61f581c901fa12e40e542db85361f5a169c24714662c7c55d8b7316b21a6440542d1841619520d6c33d035a0d820c3c18701dd0b3642b87170f72109a165d1b524d2122203dc1d7023a4eb403d42bb864e039a146c53d06890a261ac85ee84ff03643f0425b903e4b742f741f19c0e0884720415b8a76056a021c0431e15056e3318562821b0ac4144402f948e00bc59d810d16c627640ad8bb0821b04341c78baa821b2bb459d402f96760434017825b03e200a48ab9203175615245888561170907c612d802f021a291c59d81d7176607c4389913304fe2c449df8385170909fe38d871108c204348e791cd24a22e1212dcb3b152a0a9c1cb8e5a805f2cec5d2802f152a0a9c1cb8bab088245ca017cba5167609fc12d802f1621096e086928f04b509fe59d843b08ce11ac5d58fc91765096e1cb8baa80a315a402840e787ce039a0a1caab15da2aea028c051002209fc6aa86130726050c1af82e0846f221447687ab07aa0f4c68588ed0fe21eaa078c2af01e1016e24b81c8809b0ffc111828c8097060c025804d00b604845354219889e025c9904189889a08da0becb7715da2c920b9c53b0cd249aa0a7c1fb04461d92092c4d327c1039e18783110966515a016c11d005a109c07392a70bfe2f52078d1530032419a069c0f114a501fe3ee8bca806303a403f401981b20d3c0698187001206240be81030062126c18b86590c7a190412491d300320d641c7826904320b2c97a8e4507ba049415d8a2c80630d7c069818702e600c4121881f04b60bda018c0d901a6061c004817302fa092401888b7029e)) (q (ReplayFast.packedGroup 6 0xe540c2816d02c61c6c38881710e2644cc092824305ee4efc1578302830b04941c181a682e305b40928383003a155c02a8171030a47c40d3c39505d906160928243072a0bda0b1c12502c6039c33082c882e31b843c9801282db049407382a902c70e540a7412581ce04943c0871d0a91049613a80e7848600741c883950096039c09282fb02ca05e40f6811d02c644fc0aa41638ef21dd435a874710ca4a92092c0e70722012c1ca82430ad20494557810103a643dc34f91330e8e48a48f881fd05ea238c1ac80ea824b039c05583910096090c00e8163024a1d2c91981a7015615a400d8a2700d604ec075885f0d3d058e4ff88df0cca2aca0a1c8e306b22142092c7750ef61d1c35291f1063e0762073c3830722012c1ca8b2d05ca0cd450e8b3100d60392046c54523e2501411a407d802a3a22020c34f028500fe6f58e6b0446384a013c04105a607da00ec01d06b2009a01ac0e302e1009e2b4803500fa02341c1839104460bc410882430ad6159c8038e67057e06c4118805704b20b64013850126920fc4870402780ee0b5c01f81e904ce04948768cf50ae61b3c36c86cd004e0d8c27190b721aa0fcc187408d806a01f42b482f10446234c861407d80fa0234775407d8ad208441328557006a15a477f850501ce084477c8e7b02c6099c78040359d2a383c01a80e7003a15a42ab8fe11fb60d247e382d700ee14140b6807d10563f8c2f8852b0f2e19e4466932b08223f342b585671eea09140f593cf0ced05b602b8f7480fb15a47f0826700f9039e1aa801d830a0d7400e856921ce155c1c880d7070615a400e8fe105061bac87080e725a500761418185050a383c0b68283030a0a14707803b0486155c16e882f05a6097c7898501060e17dc00e416d8076099c12c8fe31f2a15cc0b6830786ba3f6a142c18504420b74132828304ce4b4c1ae8884850706142b490a11f6a088410b82dd2046090c16992dd1c7e3ce413c82832082038c0b882672145061617881850aae15a41c880d70706090c2b58567057e08c4459823307da205a0c2c5570ad202341c880d707060d9c121856b04221af43f2818505090236121808d05e105c60b8848a85fb383c1118de681cf0f0c07390d485e315a43e742bf84220a1c3e7423d81de026c1af406f80de4d9a0fdc22100a902c615a80b0820f041c347418ba2124acc31a818a81c316ac07081a9028d011602681331eb243441e690ea8007011400141d38f9205920afc3cd02bd03fe0ed80fe81eb014407a418d8ad206320ddc31f047905d6240817482d3074c0b440c9819208c20afc4d7266101d6194807480a715ac02941499502025c14e4147a94220d2089c09f0225036e17b810d252e0c0a009c0131f3102c689f87790f721bfc332811d25ca036c1b592bc80df18bc44a406d85c207bc183830b03f6057c0938299028e06ec38b874f0f7e02c4016c6ff25ca1ad408e81d70cce1efc2d682bf026a04dc6c485bd005a038c02b803709d213242b9806f0d1a1bcc0a4878304a2174403640b183761c5c35a811d03ae199c0588d89035604dc18f91c1029e0e2412182f123e20bf20afc1ef05321c7409381bb05c1010e0fb815f008504a64fa89f128220702008c01102510b4e00882d28403004410041e580220792117c011045d071e00881c68517004414540e981d2170202fc01100bd071600881c486bf03a442c4175802205d205bc011016d0bfe00882fe822b004408a41478022051a1adc0e90a310406008810081430044050417781d205da1abc01111d10d4e00886c486a300448a640b3802202ca1a6c0111111067e074819e830b00440c24345802218921a0c0110d710cf607483d8867700449d5433580221612193c0e907310c76074838c84930044124431b80220e7a18bc01113110c56008898c86270044408431180222032185c01110490c1e0088820860700444d84301802226ba17ec01113410bee008899c85ef00444cf42f18022274a177c01113a10bb600889ce85cf00444c342e5802226da170c01113210aee00889e4856700444e142a58022273214fc01113890a7600889c6852f00444ee425b8022276a127c0111371092e00889e2848f00444de422b8022269a10cc0111395085600889d6841700444c541ff8022263a0fdc011135507be00889ec83db00444d141cd8022264a0e0c01112fd06fe0088998836f00444f441b3802226a20d5c01113d5065e008881882fb004440a41798022260a0b2c0111375055600889be829f00444f3412780222702086c01113bd03a600880e882170dcc9834103a3ee445a05cc11d017101560048051017500c629380d680133814004835d06b238c471480f3053a0094018805501dd035e02580d6806338ac1ac824a804707ec0a7829680370d741c8839500960e0c123840f00360d6408181bf1c89006e1238023081e0e0c121810d0036042a011c01907f9006e00d802311d2049c018410d8ad2091c0f28181031a096a085c5690486103c085810d25b9042e2b4881f009619bc2f28267223207fc1ac85d5077e1c0c3b480f903de4e8410b92d30ee5040e025856906b2040c40f82430ad60bac1198e44820706040bc82271c8903960e0913e815313342638fa680970e0c08180a9048e0e5402589c7024211244e1404b848602a408185e50096) (ReplayFast.packedGroup 6 0x31b40ec407d80fa3b22043c82303460c8441782dd206e084c8ee4075805e069c04380750b2a022415482cd02c5021e0178009032e021c21d844b028603d40db85cd0111021e004819702420222038c1d3010e0e04173853b00e2070400482e1055a0a0c0bc81c527ed021e18b820b00e207048c3817880e305e403882e10552028c04383168147074c1c082e70a7605e403882e105520a0c8ef407182f20024105831703fe01c40904087a332082a038c43d15da05e40448a210e964c649018775065e070c50e404f8b564d9a01ec291263100ce95392e5123213a44414029846e3912005cd2900ae01c2004c465009e014491686710c3e175c01e81d1070218842d08327001600a4059823d0ce2013c02881e700520d5c222922d0c42167c30f85d7071e095c048803d03a205040ed822d0bd600cc6d9808704f6457488b86cf0dae43f43948009019e34a47f880a314bd002625180c701460022043c381005204fc16e805503460c84142400b8c420d1c1b380870015028e08881f6809f01441c78029038a076c3388267173a18642eb825904ca0ac414c813b005e04f424a840b007a13841ad80e902fe03441f783650bd608d402780a301220a1408a82c7258e1fac12d413d8ce2126c0da823f007a074209dc13b007a03e209dc671081600f4270889307ce03a203fc13b16a2055403f8b49027a062453b413d82762d440aa817100fe2d2459e844909121dec3d2813d0a762f2a09ec07f169205540b8813b16a22cf422484890eee1ebc2308b31239e0a3c57e413b80fe2d240aa8171027629dc901931916620cbc0b9413b80fe2d240aa8171027a05c403f8b4902aa055c8b1813b236d04f61388c77065e2cc4165813b88962cf203fc17102aa0e0459880ab0a7604f45a88a27071e2c8c0aa817100fe04ea09ec29715fa00a453b813d02aa073c1c08b310156458c04b80cd0d421aec4378166852f05540b885e102ae0e0422c8b31086e02ac19791b50e9e1aa414b802914ee073c357429782e20e04598815502ae178422c8437065e46d43a3879f0a762f2c5a842959f823eac1558e8a85230d3c15a828d00a21f82146c46b01ea4542143d30527f6075467b8d2125b64c7c05585ab21fe1a8c066415f9eba3f84876815f21a90a1601782b316a6504458d425f805e149c12f428385c2149c0e940318062091a11bc48d046d09ae14b802f167e506c5c4425f852e00bc59f93331711091e51c8247054a035c592866b0489091e123824b845a076a123cb7d054a035c592866b123213cc12482a501ae2c9424387170dfe19ac0328067124e091c03c824b10fe4a9c570424b81c64b9457042498126029413e4247823a2b820c9c1ef00962f1c3348192848b075c16787170d6a115c95c40118a760a32005c00b002100be005802e81a7002c0694243801609aa0e3c00b038d02de00580b6846b002c17f411580160452118c00b12a9083600586748413002c20a41f78016181a0f4c00b2731076e005824883b3002c18d41d380160c520dbc00b142906ce0058b2e8363002c5cc41ab80162e4a0d3c00b14a506660058aa2832f002c527418d8016092a0c2c00b048d05f60058a7482e3002c5a6416d80162d1a0b1c00b1419050e00589fa824b002c0db410d801606ca073c00b0355036e0058bc28173002c57740b58016065a046c00b02f902260058a2480eb002c52a405f80162d3a029c00b15e1012e0058bc88043078c1a1401d824e025c53c401b860a054200bc8c70b85002e1ca8391001615a4025814303fa012c00580e7016a076c1c18243003a15a400d80530b4a2bb401088b306aa005c91791770532162c3d882b506a1005e121838301ce02d457690e5002e0dd475b8bc6802f0074121838301ce02d402581fd002d008687281db019a065434f913311a9006e0fe82eb050e02ec00bc06b063e2bb48728020801702d407383830486159c2b5856905ea002c194804b15da005c0fe805f003601d487287ed00a60bac14380bb00d6008651e808d1405006e27783ed0111005e00580e707062bb4194804b05ea02d40ed82430ad2005c3f080eb072a0a6403582c70e361c4451e91f11405005e1c182f501ce02d40ed82430036005c34f86a50e8e1c642a18aff173647c456440178122039c1c18aed016a076c12180cd072a4392005c0e7016a076c1c182430ad2002c40f8299058e1c6c3538aed0caa024465a80cd072a02ac55e400b87060e4402580b901ce090c2b584b100be005c17582d306b2014c1198295052217741f980b306ba11ec0f1800b054638bc12e8aed055215345d740178706090c1c8804b0ad615a42f7828700a608cc14a83f3002e008410684a904ca099c17986bd0ed2107411192d3212d02e600d8569017219541928383048615ac25885db052a005c0108827041902e600d8383048615ac2b480b90c8e0e4414a804b00421af442987690412087c1588e2e8173006c12185670ad2066423f82d0816b0e5406d812501ce0e0c12182ed05ee06fc05a8163245207f40b6814f191a1c6c38881710bc6082c11580b9021905b6092838305da090c17b80e701b6058c91481fd277e0c0c2b4801b05621f820b1c1bf054e42a48998713058d036e09280e70706090c0b1818d00520c0c17682f7053650649df832f0dda4c6438380da82c7))) (q (q (ReplayFast.packedGroup 6 0x1441ac87e0806308843b4401f88d603d2000c22d006a0004028900521c222ec72e4001806a035c018800903b222dc0fe800108d6480c07a801f053a090414f830103be010200fc03101ea002406b80ff003e2c7c5b58b0300830b6c503401f806203d400f822115da2c7458d843d1fa5007e07f80d715da2bcc58e91db0e1a1df49594001806200240008a6b15da2a02000c0310082002400f8001009e0a9c58d81691435013e06b91b7089622c2000d0a90036035c3318b1f1226243c0fa824316c2032c0ca82490e2e1c6c0d281a9014e000435a86bf2302041c0b3404180120a745768240803f00c400481d9006a089400f83532382052200fc223012222dc1b4822d00a20a347b880c31f8a007c7ea4035806a006c06b822d03b2002424684950062091c02782a910ae477c38b863528f20102027c009048e00c400d80d70cc6090446b8b1901fe02ac29d88a5255606e490387a30f520d4c04980950d6a1d843dc86a70fb2286c02c805b00c2047c958804f015e04d2030c0950126014489082a119e6046404c813480b701448038085224100d601a88b6808300240188381016d00d6207800504ca099c12c801b053208ec0fe80090062091c01a82b7008208a437486e30dce1a9c382871910ae090457980ff0b960b04066404183c603dc002829903fa02440a68041143609045688af3163a03fc08e91db0e121c3423386b500e604da020c14d000a0a6411d823903fa102c00d80d70cc60b24389870503c60024123803100a203f402085950266042a020cb5f23b62c0201ac009048e00c400d80d70cc60a6415781c5006a0b2438b87150f721b94114806f045d00d613c803100360d4c149804100a23a5c7818ec51bd200d473e4021863a102a002c051000a084405d840f045a006c0048017004213e403a806b091a12541a29153068100860048239097e060c4168205031e078c8a981770815005e00b8d2921fa1b3c97988bf0025005e02882df1ecd00162078239000a081c1ac808305a608ec004802110da09b40de825304aa01a4047801700c2016c064408f8062014405c402180120d64028808f0062008405cc183279900862468020811f0024414840b06b2005c1f7808f03c605ec078408f802e02cc186401780a2005a002c08304720b4c10784b9081e00241618257000a078c1ab408980a239d479d82231e1501f6028816a80ef01dc8e081850a4e049a03bc14f0a4e0632025c1cd238206fa00ac051002a01f41128fb680570d6402885ee803f34a403b872d0671006e044801f0056006c025806b02aa0aa40f7404b944e0aa452b401b80360b74028801b0112007c0e3802b02763fd40ed822d063e34a4407907101d2417c36f834906b20d541b4874320c63b4483a838100ee103419b83e7082641a2015c0890012006c015840f00a20a24717402b8112002400f801b00a2103c09e881f0bde0b4c1ac835d0ed23d4c110889e803f007c025800903b600ac45b801b00a202ec169835906ba010431080f504ba457c207859f248239640d08122803f012c00481db005622dc00d805500a2299c23580bb05a60d64207801e80c705c42938b50809700ac1c0801b00aa066c02880bb003202241ac835d03e2012c70887bd01e6398a025c22101a638342fb81928057006c02a81db00a204c40cd81d908ce208c05d823905a6024404f8069214e04e419e814b00c6080c50b8341035e0bd40ea80ab1146023c08e80b8803704fc098813f0056006c14c80890096014470a81db045a39246e190fd0d9e099c3758e1106b247dc0ce404b8282050c09281710396012a0a1c52716a2506c0f741418362149c5cd413f8036076c0448553017e19f41be838106920d2c19f82af056210fc0e440e981d2055403882ef03ae472429d871b27ee1df409d827500120aea074c06b144e506c520401b803600ae0e38299011200ac0358a2702ba29041c08aed14a100ae0aa807103ae0b1c38d877d04ea0aec004813b23be14ec1c082ee8037006c02880c306b200ac0b7826501d2006c1ae801f00120e043db8227093208ca00fc01f12b503a600d81db005608e411d805104ca04fc0a0835d01d2050c0a8820d0c1a03044ad415182de0c2494287b6828706040f240e985ea0e0413380c101d1050602880c2827f006c0288359018503a60178b3d04b60a045c3404580a20bf4733401b80560bd4044804505c6102c1f783ed0036040419187390e6e1c743bd820902e20554a178b48808b102c015808907ce0fbc1f6840f03b6099c02281510cb2123c47a8ae914922cf4a19825a808b002410280e90609006e0048231092a006a015c1db011201441bd804510a60244132813f00560f9c1339393005e2cf4065825a80571da4028802a827f022402881db06f622dc0ec804504ca00240e3813b0fce0f9c133889302790116028835906aa03ac32a83e704ce04f41328044827b2924035825a8277149c069806b03dd04c600481d8824301440098ec904464162088c4a31c8103a60f182b6811308640448009048e00c406b8b23055210940f040d189463fea067c4a3214102b645b81d88147076c11684e906d902265b280a301122dd40908b2281472dd410c81dd1242247c06b8031048e11242318131015a14e429b84c90b224962044cb75087a112c5b78a850bb2) (ReplayFast.packedGroup 6 0x1441128f770532024405d81db045a0cac7db88bf03f100be50f8005167100b601b800a803f00b4038401b807e0a4402885930012007c01f803302ca0a440ed801b165a02ac0b6853b1446075447988ef007a2d0c028809106b2033434f86a50d4e1d1c3d491d106620ccc235802f01ea36cc0218af916920af40a285d303d2056c045805d09e6046c22d403f8012103a019c291003e002402881db0036164c048800500e2287403a8669040100be1488051005d007e576801e805f09fc2c9401f83b6000414880510b26076c00080910522006c004801f00ea19ac03894171479007e1488051005a001400f80db035602ac0ca80910b25007e0eb82090e321e9438d86a70e2e1ee437f86b5000a00b4335802105320a6c00f92ab172a01ec571401f844a0334055801f16150086017801f03b600041bf8020805f076c017802d000a202c38c87a50e261c1438d87110cd6000411682450492019c0328021007a00cca089333255646d45d3821d09ce102401f8b1523b62ef201fc7130e0a1c5c37f831907b6448496c92a70e621cfc46691db159d00ce40587170dfe19ac0ed822d126a2e54571811d006601e2010c02d000a005ca088021151d00be00088b722a2006a010c02d000a19ac00b91e3035201e4084802a800b00b401785bb000a010401681db000200fc04b8020807f0014020802d005e076c000837f0cd205d40d48a6d0c4e2c9a002c041005a00bc334810103b600041168051008a0a4401e801b16562cc446e88e103160394279806700ca11ac194803f012205d40d480a5257a00141ed8b27020a10f4150887f1ffd0116020802d005e50bc3bd87a50ef21ee40ed800106fe2cc45998bcb0c6a0dfc593936716650106016802f285e1dd43a387050ef21bfc334810103b6000418c822d00a20804a598173174e0244112821d0a4e0cbc00b8041007e11ac20483db22424a9c56d404180fe018c5a2846b23b603d457e402f95da05c4332802d0202076c0008051005e0dfc0d982012466024404b87770ef605f43d786a50082017c148859280830f7c67f84490b2a52942fc402d805a06345768184805b01040b283110626076c00083190576202c38b871d0dfe08ac01692a680832bb402081cd02aa093c0f686dd0162049a020c66904de093c08491790ef21ad406f81ec805700bc00b801d005500d600b8041148a076c000802f06fe00d2020c041089601d48db80708083288c00b81db000201c403a941106fe28f201ac66900e247041008a1c8057085459c94111705005e00b802b012e01c2015c0170056003c4fc402b802e00aa010c37f14d9005e00780170516005c01a8097238229ba00bc00f006a025c04a8093067602440ed800100a2007400b8aed02fa29b4a1786690a76143c935877527960cbc3a38ba7004200fe19583668043215421d840907b60a8453b8119020a054a00bc035012e003c00e8017151d00760ed837f0001005e19d800f006a025c53982c70e261c1438d8711033219ac00e809103b6000411680512666109429f91b5043a0cbc195836708be2a748ed8a630562005a00ec00f006a025c19d81db000200741bf8aed03322a9c5478527096d007604b817d003a0084539403583b60004195809103b6000418c822d00a20ca401a803f001e012c022804102120584087894f06ce1ccc03b400f801e076a022c0511b66076c048822d008a0144026403f806a076c000832900a236cc048822d091a012c01f8045009b099400b8210808b076c0008319045a022432b81171b0100fe21d8109069900d60ed80010652024413180511b660c641168055008a0134174872121fa099c132803f006a192c700804f9b86382201acded044600d2026c0511c0e088c720404180a206b407586571a2100c64fc802ba38227c2011c051013900868e091a1194629ba00dc553017e1ab2007c38f00010016032812f006e2cc45968b2911ba062c0a3875f01c2348405282f88003003c0028001045a008400d8051102e014406184f509f213dc14c826700ea010403585b9011a04340c280b500460b246e390fd22061c5c0c686cf0dfe002416292e501ce15cc29287848043003c002800106b20d7413287690036099c07c92d3212a13e4017400f800a00040078e2f00a200c43f4400f80560016002800f0042099c059818705320d640008051038a013405f823911c61b1c00d840f0012224c017826b022a13e429380d8809b003c01080b306b20004028804d116e238c5fe823e809b003c010835900a2099c270816f1142103c2058009056e081c118819e8043003c04d809f009a008407d404d801e027c04d8259030e0d640008051047202f4471800f116e0dec37883e70141003e0028259000a003c000801b09f2099c14c8075008216e4207802f00121654029805f286601b2020c051007e01ac0c282cd021900d60288d951bf9008e27c806b1a52446c0c2400f80a20b64002826500fa375c1338035045a103c205800900460adc13c8d330df21bd437b875922061b5467a8f75001e370c7e683e71f7d008e2078009081600141328267004608ec11c805102b2078c07e815f0702119c026825e806b01443878fe280470014000801b00a21f3c07584f9015a0024133802f00ea008c035859501cd00160008005006a01440434035800a)) (q (ReplayFast.packedGroup 6 0x1b7c3948fd727ba3c3c18c83591b563ec2002c0070012076c6eb800f02023dc47eb8e0b1e1e3a440968001000e076c1168e0b1faa34a487e878f0dbe1d0c39484e927ba32f418c8d410c460aac27f80c50ab615647d883251f7644842d5800506923f4c7e283a51199002600381db045a000418c8f711faa382c0168f0e800f002463086d70e52001c284400980a2002c0048e41007236cc85080331ff50026008826503f60044134800900320124006803927a61b5c394800b25a64e6c063835d0ecd0026006803927a61b5c394801104d2099400580c725a6142416e8009044a1af2004c319018e00243b38469010204ac476400d801a0044132800b00a20b4c0d1400d8022099400640118026002c02193d30dae1ca4008801500164b4c28480c127260c64205840f07ce00a200ac26703f5004e00880150016010c9e986d70e52005c079801300160d74969850921b60c6400d8080802f002c02193d30dae1ca400a8011002e002c133835d018e221496940118016010c9e986cf21fa076c11680030021006e973840b07ce09ea006c00b0019005602880150006205a00ac0150027002c02193d30dae1ca436790fd0006031c009400b86b2006c005805100063bdc10f90708037002c001822304423b2a00bc2210049002e1ac80510016000c72e800b002b000c402400b80a2000c00590e10016000c133805104ca375c0ce86cf21fa0054802400b8006099c02882651bae067436790fd03b6088c116800b102d00561258d288027092c008cff707764252001c1db00060002006c0150241001e18c8006801734a4752400980064b9a003c00103b500161aa832c8007000c00d800b01de0d640488009003e0c64003800500ea00341538a230cd2080400e8a1c801b27e42dd89f0800b0c64001800b01220d6400d80ef000e0a64004801f0202076c1168005081200741ed800d0022082433582a70e2e2a941b78a5a80232d245968ad7114602ac8908272801b05b41538198800f002400d800d003a001a006c0350061001e004801f02020014006840907b6004406d816d03d2001a008c009000a006c0ed822d004229cc59681091146448478c84a31e09002e0018009006e0044002800b03d22d2401080da8023000c00d8037002e002403a803506fe04a2006c01b00120014015400b806e000c18c837f0036005c004800b00ea00d4094400b801210241ed801b002e007c08081db045a0014003816d14e600bc59681091146448474f82651cdd001e00480050036005c010827d015606aa001c1db045a014400180071fc23ddc70888bf06563eda003c32b0016000c02891f7000e076c1168319001a004c00880ce8027076c11680070006003402883191c82099c735864b04ca37f2008c01100a23fec1328f1d0c96099c804401180a236cc019400d85ba008c02a400b8006001c0ed822d00a20c641ac8db30016003416e805520b23fd40138d28801b0c6402881db045a000c1ac800b01a20d641328043063201440ed822d0006002c6d9800d21423d74325826721d9003602880330221002e6d98fe11eee3edc70882611a51000e00381db045a014418c80030026003401d801101220d641328e071f6a3da40218623001635042938329071e3eac0028b4b2822147201dc26710550046001800d002207ac0ed822d00a20c641958e0704c6221c74480571a52188c6a084e90dbe43f4881852301261a1c34987290e861e3c194829505aa44843c2867b07b615b406e83ab1f5e06ec15c83c080230cac7b4400d8006088c006801106563a82008c1db0006088c269800d045a01441958de104c60044443400d842e134c009800303b608b41ac8265008600ec006902300223862006c1db04b20d641328043045a445c13386cf21fa1bcc0068279075234a46f88e231a66390a006c08303b608e41ac82b7001a044c18e823104ed00ee132835909a63c6412c8fef222e038c13386cf0daa3ff4379879d0ae609443e1827919d23fe2009c003000e004c111803b1d3e0d647f8403b800e015400180130072014416e80a90067076c1168011a43634a2001c00703b608b400883f500060b740c88f6680070fd400881db045a0c64019819104ce099412c8fe31e26000c7ca403384ca3c1412c8f650006099c7bc40278076486a008c00706320154251805127b6380417181db045a0c64132804305d21c8419490fd009d001e1948051006e0d646d9829903b608b418c8007104607c401380111c22392490e8e14802308847048e011a2e370a003c03706b201446d9803303b608b418c80110442086c9f1803d007e3da47b580410e9a001c390877e8083014401b83591b6600cc273803b06320e3c6c08601049a07a410080ab0a4e06545a5403f80a236cc0ed822d0632028c69486230cc61b7c0f985270d0e3dfc7d58d2105a6010c6a080ab02ea06541c78b4a807b01446d98fbf1f6a0fdc7ba401180a236cc0ed822d002242847f09007216e011c90e401180a236cc14c80111ff603b47bb9001008e0b4c78e864b222e1b3c36b86d1000e1a4c3c88286802301443ed81db045a028c69486230cc61b7c349803d1f823edc28e80110076357491f8a5c807b34a487e86cf110100de019829903b608b402880bb0bfa03540fc8d2921fa1b3c195801503e6040c74b4033843e) (ReplayFast.packedGroup 0 0x144001800104ca09fc2f7400183b600140008007045a382c7ea8f711a52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27665 : (runProg 6 (evenMask 217) (s27665,get4 s27665 0) p27665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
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
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h90 h92 h102 h104 h106
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4018,(R Z7368 u83 83),(R u1 Z3 1)⟩,⟨(R u22 Z1027 22),(R (R Z4959 u76 76) u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2241,(R (R Z6012 u44 44) u68 68),Z2241,Z2241⟩,⟨Z3202,(R (R (R Z6748 u68 68) u82 82) u83 83),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z225 65),(R Z4328 u96 96),Z7740,(R u65 Z225 65)⟩,⟨Z1471,Z5153,Z1471,Z1471⟩,⟨Z2454,Z6147,Z2454,Z2454⟩,⟨Z3323,(R (R Z6901 u82 82) u83 83),Z3323,Z3323⟩⟩,⟨⟨Z455,(R Z4550 u96 96),Z455,Z455⟩,⟨Z1789,(R Z5665 u106 106),Z1789,Z1789⟩,⟨Z2700,Z6328,Z2700,Z2700⟩,⟨Z3577,(R Z7035 u116 116),Z3577,Z3577⟩⟩,⟨⟨Z711,(R Z4739 u76 76),Z711,Z711⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5818 u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2953 113),Z6616,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3764,(R Z7193 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4045,(R Z7448 u44 44),(R u65 Z24 65)⟩,⟨(R u22 Z1094 22),(R (R Z5007 u76 76) u96 96),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2314,Z6050,Z2314,Z2314⟩,⟨Z3228,(R Z6791 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R Z294 u86 86),(R Z4440 u91 91),(R Z7766 u116 116),(R Z294 u86 86)⟩,⟨(R u22 Z1508 22),Z5186,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2518 49),(R Z6174 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3393,(R Z6922 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z524 15),(R Z4583 u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1834,(R Z5714 u96 96),Z1834,Z1834⟩,⟨Z2755,Z6446,Z2755,Z2755⟩,⟨Z3632,Z7072,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z730 15),Z4812,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2084,(R Z5842 u106 106),Z2084,Z2084⟩,⟨(R u90 Z3009 90),(R Z6674 u44 44),(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3827,(R (R Z7243 u44 44) u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4108 u76 76),(R Z7594 u116 116),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5034 u76 76) u124 124),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2352,(R Z6084 u44 44),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R Z6846 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z349,(R Z4488 u106 106),Z7814,Z349⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5491 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R (R Z6215 u44 44) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,Z6960,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z631 15),Z4648,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u102 Z1905 102),(R Z5742 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2821 63),Z6540,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3666,Z7141,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z750 79),(R Z4858 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2135,(R Z5868 u124 124),Z2135,Z2135⟩,⟨(R (R Z3096 u28 28) u44 44),Z6697,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨Z3866,(R Z7263 u82 82),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R Z7707 u44 44),(R u65 Z129 65)⟩,⟨(R u90 Z1321 90),(R Z5131 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u102 Z2383 102),Z6110,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3268 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4523 u96 96),(R (R Z7846 u44 44) u116 116),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5616 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6254 u83 83),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3506,Z7003,Z3506,Z3506⟩⟩,⟨⟨Z689,Z4700,Z689,Z689⟩,⟨(R u102 Z1968 102),(R Z5770 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6567,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3719,Z7172,Z3719,Z3719⟩⟩,⟨⟨(R u79 Z786 79),Z4897,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2210 u44 44),(R Z5955 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6721 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z3903,(R (R Z7290 u82 82) u116 116),Z3903,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4030,(R Z7397 u83 83),(R u1 Z7 1)⟩,⟨(R Z1070 u86 86),(R (R Z4981 u76 76) u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6022 u68 68),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3212,(R (R Z6755 u68 68) u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z237 65),Z4348,(R Z7754 u44 44),(R u65 Z237 65)⟩,⟨Z1490,(R Z5165 u106 106),Z1490,Z1490⟩,⟨(R Z2478 u40 40),Z6154,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3327,(R Z6907 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z472,(R Z4562 u106 106),Z472,Z472⟩,⟨Z1800,Z5671,Z1800,Z1800⟩,⟨(R u49 Z2712 49),(R Z6338 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3593,(R Z7042 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z715,(R (R Z4744 u76 76) u106 106),Z715,Z715⟩,⟨(R u104 Z2064 104),(R Z5822 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2961,Z6624,Z2961,Z2961⟩,⟨Z3771,(R Z7198 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4052 u76 76),Z7459,(R u65 Z29 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5011 u76 76) u96 96),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2319,Z6062,Z2319,Z2319⟩,⟨(R u63 Z3234 63),(R Z6829 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4454 u91 91),(R Z7787 u44 44),(R u15 Z308 15)⟩,⟨(R u22 Z1515 22),(R Z5192 u124 124),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2526 113),(R Z6194 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z6930 u83 83),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z556 79),Z4588,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 Z1849 104),(R Z5726 u96 96),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u22 Z2771 22),Z6502,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3639,(R Z7123 u44 44),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z735 15),(R Z4835 u91 91),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2096,(R Z5846 u106 106),Z2096,Z2096⟩,⟨(R u63 Z3023 63),(R (R Z6680 u44 44) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3831,(R Z7247 u82 82),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4118 u76 76),(R Z7631 u116 116),(R u65 Z66 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R Z5040 u76 76) u106 106) u124 124),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2360,(R Z6090 u116 116),Z2360,Z2360⟩,⟨(R u127 Z3254 127),(R Z6854 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4500,(R Z7833 u44 44),(R Z375 u40 40)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5508 u124 124),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2543 49),(R Z6220 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,Z6982,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z646 79),(R Z4656 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5748 u96 96) u124 124),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2834 127),(R Z6549 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3683,Z7159,Z3683,Z3683⟩⟩,⟨⟨(R u79 Z757 79),Z4865,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2144,(R Z5872 u124 124),Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R Z6702 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z3875,(R (R Z7278 u44 44) u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z154,Z4170,Z7721,Z154⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5137,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2390,Z6120,Z2390,Z2390⟩,⟨(R u63 Z3272 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4532 u96 96),(R Z7850 u116 116),(R u1 Z423 1)⟩,⟨(R Z1735 u38 38),(R (R (R Z5636 u91 91) u106 106) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2598 49),(R Z6270 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3533,Z7008,Z3533,Z3533⟩⟩,⟨⟨Z693,Z4710,Z693,Z693⟩,⟨Z1977,Z5775,Z1977,Z1977⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6580,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3735,(R (R Z7178 u82 82) u83 83),Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4901 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2218,(R (R Z5963 u68 68) u82 82),Z2218,Z2218⟩,⟨Z3185,(R Z6729 u68 68),Z3185,Z3185⟩,⟨(R Z3976 u76 76),(R Z7297 u83 83),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4035,Z7435,(R u1 Z14 1)⟩,⟨Z1075,(R (R Z4995 u76 76) u106 106),Z1075,Z1075⟩,⟨Z2295,Z6031,Z2295,Z2295⟩,⟨Z3220,(R (R Z6762 u68 68) u82 82),Z3220,Z3220⟩⟩,⟨⟨Z247,(R Z4364 u124 124),Z7758,Z247⟩,⟨Z1495,(R Z5173 u106 106),Z1495,Z1495⟩,⟨Z2493,(R Z6159 u116 116),Z2493,Z2493⟩,⟨Z3353,(R (R Z6912 u44 44) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u90 Z491 90),Z4574,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1813,(R Z5690 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2727 113),Z6406,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,(R Z7049 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z719,(R Z4750 u76 76),Z719,Z719⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5831,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2971,Z6658,Z2971,Z2971⟩,⟨Z3794,(R Z7216 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4076 u76 76),(R Z7481 u44 44),(R u65 Z34 65)⟩,⟨Z1142,(R Z5016 u76 76),Z1142,Z1142⟩,⟨Z2342,Z6067,Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z6835 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4466 u91 91),(R Z7791 u116 116),(R u15 Z317 15)⟩,⟨(R u90 Z1533 90),(R Z5461 u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2530 113),(R Z6202 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,Z6936,Z3420,Z3420⟩⟩,⟨⟨(R Z586 u28 28),Z4632,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1885,(R (R Z5730 u96 96) u124 124),Z1885,Z1885⟩,⟨(R u102 Z2796 102),(R Z6515 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3645,Z7128,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z742 79),Z4845,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2107,(R (R Z5850 u106 106) u124 124),Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R Z6685 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3848,(R (R Z7252 u44 44) u82 82),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z88,Z4142,Z7691,Z88⟩,⟨(R Z1260 u26 26),(R (R Z5052 u76 76) u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2369 u38 38),Z6098,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3259 127),(R Z6870 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4508 u124 124),Z7838,(R (R Z379 u24 24) u40 40)⟩,⟨Z1659,(R (R Z5598 u91 91) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R Z6227 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,Z6990,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z657 79),(R Z4664 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1959 102),(R (R Z5752 u96 96) u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2850 127),Z6555,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3697,(R Z7163 u44 44),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z761 15),(R Z4881 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2154,Z5903,Z2154,Z2154⟩,⟨(R u63 Z3139 63),(R Z6707 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩,⟨Z3879,(R Z7282 u82 82),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4178,(R Z7725 u44 44),(R Z165 u20 20)⟩,⟨Z1356,(R Z5143 u96 96),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6131,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),Z6886,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4538 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u102 Z1757 102),(R Z5651 u91 91),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6280 u83 83),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3542,Z7026,Z3542,Z3542⟩⟩,⟨⟨Z697,Z4720,Z697,Z697⟩,⟨(R Z1999 u40 40),Z5782,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6591 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3749,(R (R (R Z7183 u44 44) u82 82) u83 83),Z3749,Z3749⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4910 u76 76) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2225,(R Z5991 u68 68),Z2225,Z2225⟩,⟨Z3194,(R Z6738 u68 68),Z3194,Z3194⟩,⟨(R Z4000 u91 91),(R Z7343 u83 83),(R Z4000 u91 91),(R Z4000 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4039,Z7440,(R u65 Z20 65)⟩,⟨(R u22 Z1084 22),(R Z5001 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2303,(R Z6038 u83 83),Z2303,Z2303⟩,⟨Z3224,(R Z6783 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R Z269 u38 38),(R Z4424 u91 91),(R Z7762 u44 44),(R Z269 u38 38)⟩,⟨Z1500,(R Z5177 u106 106),Z1500,Z1500⟩,⟨(R u104 Z2500 104),Z6166,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3375,(R Z6916 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z513 15),Z4578,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1818,(R Z5709 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R Z6432 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R Z7058 u83 83),Z3617,Z3617⟩⟩,⟨⟨Z723,Z4764,Z723,Z723⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5835 u124 124),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2987 u26 26),Z6666,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3813,(R Z7238 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4090 u76 76),Z7488,(R u1 Z38 1)⟩,⟨(R u88 Z1158 88),(R Z5020 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2347,Z6079,Z2347,Z2347⟩,⟨(R u63 Z3244 63),(R Z6842 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4476,(R Z7795 u116 116),(R u79 Z334 79)⟩,⟨Z1553,(R Z5466 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2534 113),(R Z6211 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3439,Z6942,Z3439,Z3439⟩⟩,⟨⟨Z618,Z4638,Z618,Z618⟩,⟨(R Z1894 u38 38),(R (R Z5734 u96 96) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2811 63),Z6531,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3660,(R Z7134 u116 116),Z3660,Z3660⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4852 u96 96) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2130 u106 106),Z5859,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3082,(R Z6691 u116 116),Z3082,Z3082⟩,⟨Z3860,(R Z7256 u82 82),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4148 u96 96),Z7695,(R u1 Z92 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5095 u106 106),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u102 Z2376 102),(R Z6104 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3264,(R (R Z6874 u44 44) u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4514 u96 96),Z7842,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5605 u91 91) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6232 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,Z6997,Z3496,Z3496⟩⟩,⟨⟨Z671,Z4692,Z671,Z671⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5764,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2860,Z6562,Z2860,Z2860⟩,⟨Z3704,Z7168,Z3704,Z3704⟩⟩,⟨⟨(R u15 Z765 15),(R Z4886 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2159 u44 44),Z5930,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z3883,(R (R Z7286 u44 44) u82 82),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4320 u91 91),(R Z7731 u116 116),(R u1 Z206 1)⟩,⟨Z1447,(R Z5147 u96 96),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6138,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,Z6897,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z447 65),(R Z4543 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1783,(R Z5659 u96 96),Z1783,Z1783⟩,⟨Z2664,Z6306,Z2664,Z2664⟩,⟨Z3560,(R Z7031 u116 116),Z3560,Z3560⟩⟩,⟨⟨Z705,Z4728,Z705,Z705⟩,⟨(R u104 Z2009 104),(R Z5786 u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2940 113),Z6608,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3760,(R (R Z7187 u82 82) u83 83),Z3760,Z3760⟩⟩,⟨⟨(R Z940 u20 20),(R Z4917 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2236,(R Z6000 u68 68),Z2236,Z2236⟩,⟨Z3198,(R Z6744 u68 68),Z3198,Z3198⟩,⟨(R Z4007 u96 96),(R Z7358 u83 83),(R Z4007 u96 96),(R Z4007 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4020,(R Z7387 u83 83),(R u1 Z4 1)⟩,⟨Z1038,(R Z4962 u76 76),Z1038,Z1038⟩,⟨Z2273,(R Z6015 u68 68),Z2273,Z2273⟩,⟨Z3203,(R (R Z6749 u68 68) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z226 65),Z4332,Z7744,(R u65 Z226 65)⟩,⟨Z1478,Z5154,Z1478,Z1478⟩,⟨(R (R Z2475 u40 40) u44 44),Z6148,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3324,(R Z6902 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z459,(R Z4552 u96 96),Z459,Z459⟩,⟨Z1791,Z5668,Z1791,Z1791⟩,⟨(R u49 Z2701 49),(R Z6330 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3578,Z7036,Z3578,Z3578⟩⟩,⟨⟨Z712,(R (R Z4740 u76 76) u96 96),Z712,Z712⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5819 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6619 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3765,(R Z7194 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4046,(R Z7450 u116 116),(R u65 Z25 65)⟩,⟨(R u22 Z1095 22),(R (R Z5008 u76 76) u96 96),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2315,Z6051,Z2315,Z2315⟩,⟨Z3229,(R Z6808 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z300,(R (R Z4444 u91 91) u106 106),(R Z7767 u116 116),Z300⟩,⟨(R u22 Z1509 22),Z5187,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2520 49),(R Z6176 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3394,(R Z6926 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z525 15),(R Z4584 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5715 u96 96) u124 124),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u22 Z2757 22),Z6494,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3633,Z7080,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4827 u91 91) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2087,(R Z5843 u106 106),Z2087,Z2087⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6675 u44 44),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z3828,(R Z7244 u82 82),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4110 u76 76),Z7596,(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5037 u76 76) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2354,Z6086,Z2354,Z2354⟩,⟨(R u127 Z3251 127),(R Z6847 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z353,Z4494,(R Z7815 u116 116),Z353⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5492 u106 106) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R Z6968 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z632 15),(R Z4652 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u102 Z1906 102),(R Z5743 u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2823 63),Z6546,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3668,(R Z7142 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z751 79),(R Z4861 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2141,(R Z5869 u124 124),Z2141,Z2141⟩,⟨(R (R Z3097 u28 28) u44 44),Z6698,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,⟨Z3868,(R Z7264 u82 82),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4160,Z7710,(R (R Z139 u68 68) u83 83)⟩,⟨(R u90 Z1324 90),Z5134,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2384,Z6112,Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R Z6879 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4524 u96 96),(R (R Z7847 u44 44) u116 116),(R u1 Z414 1)⟩,⟨Z1712,(R Z5628 u91 91),Z1712,Z1712⟩,⟨Z2594,(R Z6255 u83 83),Z2594,Z2594⟩,⟨Z3527,(R Z7004 u44 44),Z3527,Z3527⟩⟩,⟨⟨Z690,(R Z4704 u124 124),Z690,Z690⟩,⟨(R u102 Z1969 102),(R Z5771 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6568,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3721,(R (R Z7173 u82 82) u83 83),Z3721,Z3721⟩⟩,⟨⟨(R u79 Z788 79),Z4898,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2212 u44 44),(R Z5959 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R Z6722 u68 68),Z3175,Z3175⟩,⟨(R Z3946 u106 106),(R (R Z7291 u82 82) u116 116),(R Z3946 u106 106),(R Z3946 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4032,Z7412,(R u1 Z8 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z4984 u76 76) u91 91) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6023 u68 68),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3214,(R (R (R Z6759 u44 44) u68 68) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z238 65),Z4352,Z7755,(R u65 Z238 65)⟩,⟨Z1491,Z5166,Z1491,Z1491⟩,⟨(R (R Z2479 u40 40) u44 44),Z6155,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3328,(R Z6908 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z481,(R Z4564 u106 106),Z481,Z481⟩,⟨Z1808,Z5683,Z1808,Z1808⟩,⟨(R u49 Z2717 49),Z6344,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3594,(R Z7043 u82 82),Z3594,Z3594⟩⟩,⟨⟨Z716,(R Z4747 u76 76),Z716,Z716⟩,⟨(R u104 Z2065 104),Z5823,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2965,Z6627,Z2965,Z2965⟩,⟨Z3773,(R (R Z7199 u82 82) u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4062 u76 76),Z7477,(R u65 Z30 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5013 u76 76),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2326,Z6063,Z2326,Z2326⟩,⟨(R u63 Z3235 63),(R Z6830 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4456 u91 91),(R (R Z7788 u44 44) u116 116),(R u15 Z309 15)⟩,⟨Z1516,(R Z5454 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2527 113),(R Z6195 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R Z6931 u83 83),Z3412,Z3412⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4622 u106 106),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u104 Z1855 104),(R Z5727 u96 96),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2774 u38 38),Z6504,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3641,(R Z7125 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z737 15),(R Z4837 u91 91),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2099,(R Z5847 u106 106),Z2099,Z2099⟩,⟨(R u63 Z3024 63),(R Z6682 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3832,(R Z7248 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4120 u76 76),Z7632,(R u65 Z68 65)⟩,⟨Z1235,(R (R Z5041 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2361,(R Z6091 u116 116),Z2361,Z2361⟩,⟨(R u127 Z3255 127),(R Z6855 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4502,(R (R Z7834 u44 44) u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1629 u28 28),(R (R Z5587 u91 91) u96 96),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2544 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R Z6987 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z647 79),(R Z4657 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5749 u96 96),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2846 127),(R Z6551 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3684,(R Z7160 u116 116),Z3684,Z3684⟩⟩,⟨⟨Z758,(R Z4866 u124 124),Z758,Z758⟩,⟨Z2145,Z5882,Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R Z6703 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z3876,(R Z7279 u82 82),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z159,Z4172,Z7722,Z159⟩,⟨(R u90 Z1333 90),(R Z5138 u96 96),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u102 Z2394 102),Z6126,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3273 63),(R Z6883 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4534 u96 96),Z7851,(R u1 Z424 1)⟩,⟨Z1736,(R Z5639 u91 91),Z1736,Z1736⟩,⟨(R u49 Z2610 49),(R Z6272 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R Z7013 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z694,Z4712,Z694,Z694⟩,⟨Z1989,Z5779,Z1989,Z1989⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6584 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3742,(R (R Z7179 u82 82) u83 83),Z3742,Z3742⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4902,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2219,(R (R Z5964 u68 68) u82 82),Z2219,Z2219⟩,⟨Z3186,(R Z6730 u68 68),Z3186,Z3186⟩,⟨Z3978,(R (R Z7302 u44 44) u83 83),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4036,Z7436,(R u1 Z15 1)⟩,⟨(R u22 Z1081 22),(R Z4998 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2300,Z6032,Z2300,Z2300⟩,⟨Z3221,(R (R Z6763 u68 68) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u22 Z250 22),Z4366,(R Z7759 u44 44),(R u22 Z250 22)⟩,⟨Z1496,(R Z5174 u106 106),Z1496,Z1496⟩,⟨(R u104 Z2497 104),Z6162,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3357,(R Z6913 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z502 90),Z4575,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1814,(R Z5692 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2731 113),Z6408,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3614,(R (R Z7050 u82 82) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z720,(R Z4757 u96 96),Z720,Z720⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5832,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2976,Z6659,Z2976,Z2976⟩,⟨Z3799,(R (R Z7222 u44 44) u82 82),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4078 u76 76) u96 96),Z7484,Z35⟩,⟨Z1148,(R Z5017 u76 76),Z1148,Z1148⟩,⟨Z2343,Z6070,Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4468 u91 91),Z7792,(R u15 Z318 15)⟩,⟨Z1536,(R (R Z5462 u96 96) u124 124),Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R Z6203 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3432,Z6937,Z3432,Z3432⟩⟩,⟨⟨(R Z587 u44 44),Z4634,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1886,(R Z5731 u96 96),Z1886,Z1886⟩,⟨(R Z2801 u86 86),Z6520,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3649,Z7131,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z743 79),Z4848,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2108,(R Z5851 u106 106),Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z6686 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3849,(R Z7253 u82 82),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4144,(R Z7692 u44 44),(R u1 Z89 1)⟩,⟨(R u90 Z1267 90),(R (R Z5054 u76 76) u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2370 u38 38),Z6099,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3260 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4510,Z7839,(R u88 Z382 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5600 u91 91) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6228 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,Z6992,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4668 u106 106) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1960 102),(R Z5761 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2852 127),Z6556,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3699,(R (R Z7164 u44 44) u116 116),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z762 15),Z4882,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2155,Z5914,Z2155,Z2155⟩,⟨(R u63 Z3140 63),Z6710,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z3880,(R (R Z7283 u44 44) u82 82),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z194,(R Z4184 u124 124),(R Z7727 u116 116),Z194⟩,⟨Z1361,(R Z5144 u96 96),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6132,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),Z6890,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4539 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1762 u106 106),(R Z5653 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2652,(R Z6285 u83 83),Z2652,Z2652⟩,⟨Z3553,(R Z7027 u44 44),Z3553,Z3553⟩⟩,⟨⟨Z702,(R Z4722 u124 124),Z702,Z702⟩,⟨(R Z2001 u40 40),Z5783,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),Z6594,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3756,(R (R Z7184 u82 82) u83 83),Z3756,Z3756⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4911 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2229,(R Z5992 u68 68),Z2229,Z2229⟩,⟨Z3195,(R Z6739 u68 68),Z3195,Z3195⟩,⟨Z4002,(R Z7349 u83 83),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4040,(R Z7441 u116 116),(R u65 Z21 65)⟩,⟨(R u22 Z1085 22),(R (R Z5002 u76 76) u96 96),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2304,(R Z6039 u83 83),Z2304,Z2304⟩,⟨Z3225,(R Z6784 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4426 u91 91) u96 96),(R Z7763 u116 116),(R u102 Z282 102)⟩,⟨(R u22 Z1502 22),Z5179,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2503,Z6168,Z2503,Z2503⟩,⟨Z3378,(R Z6917 u83 83),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z517 15),Z4579,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1821,(R (R Z5710 u96 96) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6434,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R Z7059 u83 83),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z726 15),Z4767,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2074 104),(R Z5837 u124 124),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2989 u26 26),Z6667,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3820,(R Z7239 u82 82),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4092 u76 76),Z7578,(R u1 Z39 1)⟩,⟨(R u88 Z1159 88),(R Z5031 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2348,Z6080,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R (R Z6843 u44 44) u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4482,Z7796,(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5469,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6212 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R Z6943 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z620 15),Z4640,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1896 u38 38),(R (R Z5735 u96 96) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z6532,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,Z7135,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z747 79),(R Z4855 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2131 u106 106),Z5863,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3092 u44 44),Z6694,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3861,(R (R Z7260 u44 44) u82 82),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4149,Z7696,(R u1 Z103 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5123 u91 91),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2377,(R Z6106 u83 83),Z2377,Z2377⟩,⟨(R u63 Z3265 63),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4516 u96 96),(R (R Z7843 u44 44) u116 116),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5607 u91 91) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6234 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3498,(R Z6998 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z680,Z4694,Z680,Z680⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5765,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2870,Z6563,Z2870,Z2870⟩,⟨Z3706,Z7169,Z3706,Z3706⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4887 u106 106) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2189,Z5931,Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R (R Z6715 u68 68) u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z3884,(R (R Z7287 u82 82) u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4322,(R Z7736 u44 44),(R u1 Z211 1)⟩,⟨Z1452,Z5149,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6139,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z6898 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z449 65),(R Z4544 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1786,(R Z5660 u96 96),Z1786,Z1786⟩,⟨(R Z2669 u20 20),Z6310,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3561,Z7032,Z3561,Z3561⟩⟩,⟨⟨Z706,(R Z4730 u124 124),Z706,Z706⟩,⟨(R u104 Z2010 104),Z5787,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2943 113),(R Z6611 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3761,(R Z7189 u82 82),Z3761,Z3761⟩⟩,⟨⟨(R Z941 u20 20),(R Z4918 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2237,(R Z6007 u68 68),Z2237,Z2237⟩,⟨Z3199,(R (R Z6745 u68 68) u116 116),Z3199,Z3199⟩,⟨(R Z4008 u96 96),(R Z7360 u83 83),(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4022 u106 106),(R (R Z7390 u44 44) u83 83),(R u1 Z5 1)⟩,⟨Z1063,(R Z4963 u76 76),Z1063,Z1063⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6016 u68 68),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3208,(R (R Z6753 u68 68) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z232 65),Z4340,Z7746,(R u65 Z232 65)⟩,⟨Z1481,(R Z5155 u124 124),Z1481,Z1481⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6151 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3325,(R Z6904 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z463,Z4558,Z463,Z463⟩,⟨Z1796,Z5669,Z1796,Z1796⟩,⟨(R u49 Z2706 49),Z6334,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R (R Z7037 u82 82) u83 83),Z3589,Z3589⟩⟩,⟨⟨Z713,(R Z4741 u76 76),Z713,Z713⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5820 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2956 113),Z6622,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3767,(R Z7196 u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4047,Z7451,(R u65 Z26 65)⟩,⟨(R u22 Z1096 22),(R (R Z5009 u76 76) u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2316,Z6058,Z2316,Z2316⟩,⟨(R u63 Z3232 63),(R Z6812 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4448 u91 91),(R Z7782 u44 44),(R u15 Z302 15)⟩,⟨Z1510,(R Z5188 u124 124),Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R Z6182 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R (R Z6927 u44 44) u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z531 15),Z4586,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 Z1845 104),(R Z5716 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u22 Z2762 22),Z6495,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3635,Z7106,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z732 15),(R Z4828 u91 91),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2090,(R Z5844 u106 106),Z2090,Z2090⟩,⟨Z3018,(R Z6676 u44 44),Z3018,Z3018⟩,⟨Z3829,(R (R Z7245 u82 82) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4112 u76 76),Z7629,(R u1 Z44 1)⟩,⟨(R u88 Z1218 88),(R (R Z5038 u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2355,Z6087,Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R (R Z6851 u44 44) u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z354,Z4496,(R Z7816 u116 116),Z354⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5503,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,(R Z6218 u82 82),Z2541,Z2541⟩,⟨Z3462,Z6969,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z634 15),(R Z4653 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1911,(R (R Z5745 u96 96) u124 124),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6547,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3670,(R Z7147 u44 44),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z752 79),Z4863,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2142,Z5870,Z2142,Z2142⟩,⟨Z3124,Z6699,Z3124,Z3124⟩,⟨Z3873,(R (R Z7267 u44 44) u82 82),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z146,(R Z4162 u106 106),(R Z7718 u44 44),Z146⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5135,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u102 Z2388 102),Z6118,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3270 63),(R Z6880 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4526 u96 96) u106 106),(R Z7848 u44 44),(R u1 Z415 1)⟩,⟨(R Z1733 u38 38),(R (R Z5633 u91 91) u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2595 49),(R Z6256 u83 83),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3528,(R Z7006 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z691,Z4706,Z691,Z691⟩,⟨(R u102 Z1970 102),(R (R Z5772 u106 106) u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6571,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3722,(R (R Z7175 u82 82) u83 83),Z3722,Z3722⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4899 u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z2214 u44 44),(R Z5960 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,(R (R Z6726 u44 44) u68 68),Z3177,Z3177⟩,⟨Z3959,(R Z7292 u82 82),Z3959,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4033,Z7422,(R u1 Z9 1)⟩,⟨(R Z1072 u86 86),(R (R Z4988 u76 76) u91 91),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6027 u68 68),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3216,(R (R Z6760 u68 68) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z239 65),Z4354,(R Z7756 u116 116),(R u65 Z239 65)⟩,⟨Z1493,Z5167,Z1493,Z1493⟩,⟨(R u104 Z2491 104),Z6156,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3351,(R Z6909 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R Z483 u26 26),Z4572,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1811,Z5686,Z1811,Z1811⟩,⟨(R u49 Z2719 49),Z6346,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R Z7047 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z717,(R Z4748 u76 76),Z717,Z717⟩,⟨(R u104 Z2066 104),Z5824,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2966,Z6628,Z2966,Z2966⟩,⟨Z3774,(R Z7200 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4072 u76 76) u91 91),(R Z7479 u44 44),(R u65 Z31 65)⟩,⟨Z1129,(R (R Z5014 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2339,Z6064,Z2339,Z2339⟩,⟨(R u63 Z3236 63),(R Z6833 u68 68),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4460 u91 91),(R Z7789 u44 44),(R u15 Z314 15)⟩,⟨(R u22 Z1520 22),(R (R Z5457 u96 96) u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2528 113),(R Z6196 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3417,Z6933,Z3417,Z3417⟩⟩,⟨⟨Z567,(R Z4624 u106 106),Z567,Z567⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5728 u96 96),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u102 Z2787 102),Z6512,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3642,Z7126,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z739 15),(R Z4838 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2104,(R (R Z5848 u106 106) u124 124),Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R Z6683 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3842,(R Z7249 u82 82),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4132,Z7688,(R u65 Z70 65)⟩,⟨Z1247,(R Z5047 u76 76),Z1247,Z1247⟩,⟨Z2364,Z6094,Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z6861 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4504,(R Z7836 u44 44),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1630 u24 24),(R (R Z5591 u91 91) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2545 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,Z6988,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z648 79),(R Z4658 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5750 u96 96) u124 124),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6552 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3686,Z7161,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z759 15),Z4867,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2146,(R Z5886 u82 82),Z2146,Z2146⟩,⟨(R u63 Z3137 63),(R Z6705 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z3877,(R (R Z7280 u82 82) u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4174,(R Z7723 u44 44),(R Z162 u20 20)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5140 u96 96),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2397 u106 106),Z6128,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3274 63),(R Z6884 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4536 u96 96),(R Z7852 u116 116),(R u1 Z426 1)⟩,⟨(R Z1737 u38 38),(R Z5647 u91 91),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2632 113),(R (R Z6276 u44 44) u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3538,Z7015,Z3538,Z3538⟩⟩,⟨⟨Z695,(R Z4716 u124 124),Z695,Z695⟩,⟨Z1990,Z5780,Z1990,Z1990⟩,⟨Z2912,Z6587,Z2912,Z2912⟩,⟨Z3745,(R (R Z7180 u82 82) u83 83),Z3745,Z3745⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4903 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2223,(R Z5970 u68 68),Z2223,Z2223⟩,⟨Z3188,(R (R Z6731 u68 68) u82 82),Z3188,Z3188⟩,⟨Z3980,(R Z7305 u83 83),Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4037,Z7438,(R u1 Z18 1)⟩,⟨(R u22 Z1082 22),(R Z4999 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2301,(R Z6034 u82 82),Z2301,Z2301⟩,⟨Z3222,(R (R Z6777 u68 68) u83 83),Z3222,Z3222⟩⟩,⟨⟨(R u22 Z259 22),Z4368,(R (R Z7760 u44 44) u116 116),(R u22 Z259 22)⟩,⟨Z1497,(R Z5175 u106 106),Z1497,Z1497⟩,⟨(R u104 Z2498 104),Z6163,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3359,(R (R Z6914 u82 82) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4576,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1815,(R Z5703 u124 124),Z1815,Z1815⟩,⟨(R u113 Z2733 113),Z6410,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,(R Z7051 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z721,Z4758,Z721,Z721⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5833 u124 124),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2977,Z6660,Z2977,Z2977⟩,⟨Z3808,(R (R Z7224 u82 82) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4080 u76 76) u96 96),Z7485,(R u1 Z36 1)⟩,⟨(R Z1153 u24 24),(R Z5018 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2344,Z6071,Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R Z6837 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4470 u96 96),Z7793,(R u15 Z320 15)⟩,⟨(R u90 Z1545 90),(R Z5463 u96 96),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2532 113),(R Z6204 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,Z6940,Z3434,Z3434⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4635,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1892 u38 38),(R (R Z5732 u96 96) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6526,Z2806,Z2806⟩,⟨Z3651,(R Z7132 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z744 79),(R Z4849 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2109,Z5853,Z2109,Z2109⟩,⟨(R (R Z3068 u91 91) u124 124),(R Z6688 u44 44),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,⟨Z3854,(R (R Z7254 u82 82) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4145 u96 96),Z7693,(R u1 Z90 1)⟩,⟨(R u90 Z1268 90),(R Z5055 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2372 u38 38),(R Z6102 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3261 127),(R Z6872 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4512,(R Z7840 u116 116),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5601 u91 91) u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6230 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,Z6995,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z659 79),(R Z4672 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5762,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2855,(R Z6558 u116 116),Z2855,Z2855⟩,⟨Z3701,(R Z7166 u44 44),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z763 15),(R Z4884 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2156,Z5922,Z2156,Z2156⟩,⟨(R u127 Z3151 127),Z6711,(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z3881,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4186,Z7728,(R u1 Z200 1)⟩,⟨(R Z1364 u28 28),(R Z5145 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6135,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6891,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4540 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1765,(R Z5655 u96 96),Z1765,Z1765⟩,⟨Z2655,(R Z6286 u83 83),Z2655,Z2655⟩,⟨Z3555,(R (R Z7028 u44 44) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z703,(R Z4724 u124 124),Z703,Z703⟩,⟨(R Z2002 u40 40),(R Z5784 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2929 49),Z6595,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3758,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z934,(R Z4913 u76 76),Z934,Z934⟩,⟨Z2230,(R Z5995 u68 68),Z2230,Z2230⟩,⟨Z3196,(R Z6742 u68 68),Z3196,Z3196⟩,⟨Z4004,(R Z7351 u83 83),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u124 124),Z7442,(R u65 Z22 65)⟩,⟨(R u22 Z1086 22),(R (R Z5004 u76 76) u96 96),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2312,Z6042,Z2312,Z2312⟩,⟨Z3226,(R (R Z6788 u44 44) u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4428 u91 91) u96 96),Z7764,(R u102 Z288 102)⟩,⟨Z1503,Z5183,Z1503,Z1503⟩,⟨(R u49 Z2509 49),(R (R Z6170 u82 82) u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,(R Z6919 u83 83),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z518 15),Z4580,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1822,(R Z5712 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z6436,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7066 u83 83),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z727 15),(R Z4802 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2076 104),(R Z5838 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2990 u26 26),Z6668,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3823,(R Z7240 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4096 u76 76) u106 106),Z7586,(R u1 Z40 1)⟩,⟨(R u88 Z1165 88),(R Z5032 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2349,(R Z6082 u44 44),Z2349,Z2349⟩,⟨(R u127 Z3248 127),(R Z6844 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4484,Z7804,(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5484,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),(R (R Z6213 u44 44) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,Z6944,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z621 15),(R Z4642 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1897,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1897,Z1897⟩,⟨(R u63 Z2815 63),Z6535,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,Z7136,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z748 79),(R Z4856 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2133 u106 106),(R Z5864 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6695,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,⟨Z3863,(R Z7261 u82 82),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4150,(R Z7702 u116 116),(R u1 Z104 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5127 u96 96),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2378,(R Z6107 u83 83),Z2378,Z2378⟩,⟨(R u63 Z3266 63),(R (R Z6876 u44 44) u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z406,(R Z4521 u96 96),(R Z7844 u44 44),Z406⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5611 u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6242 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3500,Z6999,Z3500,Z3500⟩⟩,⟨⟨Z686,Z4696,Z686,Z686⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5766 u124 124),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2880 u40 40),Z6564,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3710,(R Z7170 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u15 Z767 15),(R Z4888 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2203,(R Z5934 u44 44),Z2203,Z2203⟩,⟨(R u127 Z3162 127),(R Z6716 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z3885,(R Z7288 u82 82),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4324,Z7737,(R u1 Z213 1)⟩,⟨Z1464,(R Z5150 u106 106),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6140,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4546 u96 96) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1787,(R (R Z5661 u96 96) u124 124),Z1787,Z1787⟩,⟨(R Z2670 u20 20),Z6311,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3572,Z7033,Z3572,Z3572⟩⟩,⟨⟨Z708,(R Z4732 u124 124),Z708,Z708⟩,⟨Z2029,(R Z5788 u124 124),Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z6612 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3762,(R Z7191 u82 82),Z3762,Z3762⟩⟩,⟨⟨Z1023,(R (R Z4919 u76 76) u124 124),Z1023,Z1023⟩,⟨Z2238,(R Z6008 u68 68),Z2238,Z2238⟩,⟨Z3200,(R Z6746 u68 68),Z3200,Z3200⟩,⟨Z4010,(R Z7361 u83 83),Z4010,Z4010⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4024 u106 106),(R (R Z7395 u83 83) u116 116),(R u1 Z6 1)⟩,⟨Z1064,(R (R (R Z4980 u76 76) u91 91) u96 96),Z1064,Z1064⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6019 u68 68) u116 116),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3209,(R (R Z6754 u68 68) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z233 65),(R Z4344 u106 106),Z7747,(R u65 Z233 65)⟩,⟨Z1482,Z5156,Z1482,Z1482⟩,⟨(R Z2477 u44 44),(R Z6152 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,(R Z6906 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z466,Z4560,Z466,Z466⟩,⟨Z1799,(R Z5670 u124 124),Z1799,Z1799⟩,⟨(R u49 Z2707 49),Z6335,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z7038 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z714,(R Z4743 u76 76),Z714,Z714⟩,⟨(R u104 Z2061 104),(R (R Z5821 u106 106) u124 124),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2958 113),Z6623,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3769,(R (R Z7197 u44 44) u82 82),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4048,(R Z7458 u116 116),(R u65 Z28 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R (R (R Z5010 u76 76) u96 96) u124 124),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2318,Z6059,Z2318,Z2318⟩,⟨(R u63 Z3233 63),(R Z6817 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4452 u91 91),Z7783,(R u15 Z305 15)⟩,⟨(R u22 Z1514 22),Z5189,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2525 113),(R Z6190 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R (R Z6929 u83 83) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z551 79),Z4587,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1846,(R (R Z5725 u96 96) u106 106),Z1846,Z1846⟩,⟨(R u22 Z2768 22),Z6496,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3637,Z7118,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z734 15),(R Z4834 u91 91),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2095,(R (R Z5845 u106 106) u124 124),Z2095,Z2095⟩,⟨(R u63 Z3019 63),(R (R Z6679 u44 44) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3830,(R Z7246 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4116 u76 76) u124 124),(R Z7630 u116 116),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5039 u76 76) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2358,Z6088,Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R Z6852 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z364,Z4498,Z7817,Z364⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5504 u124 124),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2542 49),(R Z6219 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,Z6970,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z645 79),(R Z4654 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1923,(R Z5747 u96 96),Z1923,Z1923⟩,⟨Z2829,Z6548,Z2829,Z2829⟩,⟨Z3680,(R Z7158 u44 44),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z755 79),Z4864,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2143,(R Z5871 u124 124),Z2143,Z2143⟩,⟨(R u63 Z3126 63),Z6700,(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z3874,(R (R Z7269 u82 82) u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z152,(R Z4164 u106 106),(R Z7720 u116 116),Z152⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5136 u124 124),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u102 Z2389 102),Z6119,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3271 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4528 u96 96) u106 106),(R Z7849 u116 116),(R u1 Z421 1)⟩,⟨(R Z1734 u38 38),(R (R Z5635 u91 91) u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2597 49),(R Z6264 u83 83),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3531,Z7007,Z3531,Z3531⟩⟩,⟨⟨Z692,Z4708,Z692,Z692⟩,⟨(R u102 Z1975 102),(R Z5773 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6572,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3733,(R (R Z7177 u82 82) u83 83),Z3733,Z3733⟩⟩,⟨⟨Z811,Z4900,Z811,Z811⟩,⟨Z2217,(R (R Z5962 u68 68) u82 82),Z2217,Z2217⟩,⟨Z3182,(R (R Z6728 u68 68) u116 116),Z3182,Z3182⟩,⟨(R Z3974 u76 76),(R Z7296 u83 83),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4034,Z7434,(R u1 Z12 1)⟩,⟨(R Z1074 u86 86),(R (R Z4991 u76 76) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6030,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3218,(R (R (R Z6761 u68 68) u82 82) u116 116),Z3218,Z3218⟩⟩,⟨⟨Z244,Z4356,Z7757,Z244⟩,⟨Z1494,Z5168,Z1494,Z1494⟩,⟨Z2492,(R Z6158 u116 116),Z2492,Z2492⟩,⟨Z3352,(R Z6911 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R Z484 u26 26),Z4573,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1812,(R Z5689 u106 106),Z1812,Z1812⟩,⟨Z2724,Z6347,Z2724,Z2724⟩,⟨Z3596,(R (R Z7048 u44 44) u82 82),Z3596,Z3596⟩⟩,⟨⟨Z718,(R (R Z4749 u76 76) u124 124),Z718,Z718⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5828,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2968,(R Z6656 u44 44),Z2968,Z2968⟩,⟨Z3793,(R Z7201 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4074 u76 76),(R (R Z7480 u44 44) u116 116),(R u65 Z32 65)⟩,⟨Z1141,(R Z5015 u76 76),Z1141,Z1141⟩,⟨Z2340,Z6066,Z2340,Z2340⟩,⟨(R u63 Z3237 63),(R (R Z6834 u44 44) u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4464 u91 91) u124 124),(R Z7790 u44 44),(R u15 Z315 15)⟩,⟨(R u90 Z1532 90),(R Z5460 u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2529 113),(R Z6199 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,Z6935,Z3418,Z3418⟩⟩,⟨⟨Z576,Z4628,Z576,Z576⟩,⟨Z1871,(R Z5729 u96 96),Z1871,Z1871⟩,⟨(R u102 Z2793 102),(R Z6514 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3644,Z7127,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z741 15),Z4839,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2105,(R Z5849 u106 106),Z2105,Z2105⟩,⟨(R u63 Z3037 63),(R Z6684 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3847,(R Z7251 u82 82),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4140 u91 91),Z7689,(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1259 u26 26),(R Z5051 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2367,Z6095,Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R (R Z6869 u44 44) u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4506 u124 124),(R Z7837 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5594 u91 91),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2546 49),(R Z6226 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,(R Z6989 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z656 79),(R Z4660 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5751 u96 96),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2849 127),Z6554,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3688,Z7162,Z3688,Z3688⟩⟩,⟨⟨(R u15 Z760 15),Z4879,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2153,Z5895,Z2153,Z2153⟩,⟨(R u63 Z3138 63),(R Z6706 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩,⟨Z3878,(R Z7281 u82 82),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4176,(R (R Z7724 u44 44) u116 116),(R Z164 u20 20)⟩,⟨Z1355,(R (R Z5141 u96 96) u106 106),Z1355,Z1355⟩,⟨Z2401,Z6130,Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R Z6885 u83 83),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4537 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u102 Z1750 102),(R (R Z5650 u91 91) u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2634 113),(R Z6278 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,Z7023,Z3540,Z3540⟩⟩,⟨⟨Z696,Z4718,Z696,Z696⟩,⟨Z1993,(R Z5781 u124 124),Z1993,Z1993⟩,⟨(R u49 Z2917 49),(R Z6590 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3746,(R (R Z7182 u82 82) u83 83),Z3746,Z3746⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4908 u76 76) u91 91),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2224,(R Z5986 u68 68),Z2224,Z2224⟩,⟨Z3191,(R Z6737 u68 68),Z3191,Z3191⟩,⟨Z3992,(R Z7322 u83 83),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R Z7439 u44 44),(R u65 Z19 65)⟩,⟨(R u22 Z1083 22),(R (R Z5000 u76 76) u124 124),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2302,(R Z6035 u82 82),Z2302,Z2302⟩,⟨Z3223,(R Z6782 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u22 Z261 22),(R Z4422 u91 91),(R Z7761 u44 44),(R u22 Z261 22)⟩,⟨Z1499,(R (R Z5176 u106 106) u124 124),Z1499,Z1499⟩,⟨Z2499,Z6164,Z2499,Z2499⟩,⟨Z3372,(R Z6915 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z512,Z4577,Z512,Z512⟩,⟨Z1817,Z5704,Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6420,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z7052 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z722,(R Z4761 u106 106),Z722,Z722⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5834,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2986,(R Z6663 u116 116),Z2986,Z2986⟩,⟨Z3810,(R Z7226 u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4084 u76 76),(R Z7486 u116 116),(R u1 Z37 1)⟩,⟨(R Z1154 u24 24),(R (R Z5019 u76 76) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2345,Z6078,Z2345,Z2345⟩,⟨(R u63 Z3242 63),(R Z6838 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4472 u96 96),(R Z7794 u116 116),(R u79 Z331 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5465,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2533 113),(R Z6210 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3437,(R Z6941 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4636,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1893 u38 38),(R (R Z5733 u96 96) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2808 63),Z6528,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3656,Z7133,Z3656,Z3656⟩⟩,⟨⟨(R u79 Z745 79),(R Z4851 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2122,Z5856,Z2122,Z2122⟩,⟨Z3073,(R Z6690 u116 116),Z3073,Z3073⟩,⟨Z3858,(R Z7255 u82 82),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4146 u96 96),(R Z7694 u116 116),(R u1 Z91 1)⟩,⟨(R Z1287 u91 91),(R (R Z5056 u76 76) u124 124),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R Z2373 u38 38),(R Z6103 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3263 127),(R Z6873 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4513 u96 96),(R Z7841 u116 116),(R u88 Z393 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5604 u91 91) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6231 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R Z6996 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z660 79),Z4680,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5763,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2859,(R Z6559 u116 116),Z2859,Z2859⟩,⟨Z3703,(R Z7167 u116 116),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z764 15),(R Z4885 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2157 u44 44),Z5923,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3152 127),(R Z6713 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z3882,(R (R Z7285 u44 44) u82 82),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4188,(R Z7730 u116 116),(R u1 Z201 1)⟩,⟨(R Z1366 u28 28),(R (R Z5146 u96 96) u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6136,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z6895,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z446 65),(R Z4542 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1770,(R (R Z5656 u96 96) u106 106),Z1770,Z1770⟩,⟨Z2661,(R Z6290 u83 83),Z2661,Z2661⟩,⟨Z3559,(R Z7029 u44 44),Z3559,Z3559⟩⟩,⟨⟨Z704,Z4726,Z704,Z704⟩,⟨(R u104 Z2004 104),Z5785,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2932 49),Z6607,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3759,(R (R Z7186 u82 82) u83 83),Z3759,Z3759⟩⟩,⟨⟨Z935,(R (R Z4914 u76 76) u106 106),Z935,Z935⟩,⟨Z2235,(R Z5999 u68 68),Z2235,Z2235⟩,⟨Z3197,(R (R Z6743 u44 44) u68 68),Z3197,Z3197⟩,⟨(R Z4006 u96 96),(R (R Z7357 u44 44) u83 83),(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u124 124),Z7444,(R u65 Z23 65)⟩,⟨(R u22 Z1093 22),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2313,Z6043,Z2313,Z2313⟩,⟨Z3227,(R (R Z6790 u68 68) u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u102 Z291 102),(R Z4432 u91 91),Z7765,(R u102 Z291 102)⟩,⟨Z1504,(R Z5185 u124 124),Z1504,Z1504⟩,⟨(R u49 Z2514 49),(R (R Z6171 u82 82) u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R Z6921 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z519 15),(R Z4581 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1828,(R Z5713 u96 96),Z1828,Z1828⟩,⟨Z2753,Z6442,Z2753,Z2753⟩,⟨Z3620,Z7071,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z728 15),Z4809,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2081 104),(R Z5839 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u90 Z2998 90),Z6672,(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3826,(R Z7242 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4104 u76 76),Z7587,(R u1 Z41 1)⟩,⟨(R Z1181 u83 83),(R Z5033 u76 76),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2351,(R Z6083 u44 44),Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4486 u106 106),(R Z7811 u44 44),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5490 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z6214 u44 44) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,Z6945,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z622 15),(R Z4644 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1899 102),(R (R Z5737 u96 96) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2820 63),Z6539,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3665,Z7139,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4857 u96 96) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2134 u106 106),Z5865,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3095 u28 28) u44 44),Z6696,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,⟨Z3864,(R (R Z7262 u82 82) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,Z7703,(R u65 Z127 65)⟩,⟨(R u90 Z1320 90),Z5128,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u102 Z2382 102),(R Z6108 u83 83),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3267 63),(R (R Z6877 u44 44) u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4522 u96 96),(R Z7845 u44 44),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5613 u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6250 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3505,Z7000,Z3505,Z3505⟩⟩,⟨⟨Z688,Z4698,Z688,Z688⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5769 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6566,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3716,(R Z7171 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z768 15),Z4894,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2204,(R Z5954 u68 68),Z2204,Z2204⟩,⟨(R u127 Z3164 127),(R Z6720 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z3886,(R Z7289 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4326 u96 96),Z7739,(R u65 Z221 65)⟩,⟨Z1465,Z5152,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6146,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,Z6900,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4548 u96 96) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1788,(R Z5662 u96 96),Z1788,Z1788⟩,⟨(R Z2671 u20 20),Z6312,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3575,(R Z7034 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z710,(R Z4733 u76 76),Z710,Z710⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5817 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2952 113),Z6615,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3763,(R Z7192 u82 82),Z3763,Z3763⟩⟩,⟨⟨(R u22 Z1025 22),(R (R Z4955 u76 76) u96 96),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2240,(R (R Z6011 u44 44) u68 68),Z2240,Z2240⟩,⟨Z3201,(R Z6747 u68 68),Z3201,Z3201⟩,⟨Z4012,(R Z7366 u83 83),Z4012,Z4012⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27665 ok27665)
