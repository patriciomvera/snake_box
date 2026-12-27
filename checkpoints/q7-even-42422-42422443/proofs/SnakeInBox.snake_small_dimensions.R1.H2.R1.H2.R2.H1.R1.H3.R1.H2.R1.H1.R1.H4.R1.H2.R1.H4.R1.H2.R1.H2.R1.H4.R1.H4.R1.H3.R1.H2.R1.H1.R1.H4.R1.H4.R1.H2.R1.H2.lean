import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s20056 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135014320695902262) (lf 90117) (lf 90117)) (node (lf 3825524745) (lf 105014769303560) (lf 3825524745) (lf 3825524745)) (node (lf 1117015867253227672) (lf 11006705700) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 14020102025498824900700)) (node (node (lf 86321394720907) (lf 7084324427007554584600) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416491669) (lf 860288694903832612) (lf 12416491669) (lf 12416491669)) (lf 942181) (lf 3293443)) (node (node (lf 14295408773) (lf 9150593952646429409308) (lf 14295408773) (lf 14295408773)) (node (lf 2072749) (lf 105015709040696) (lf 2072749) (lf 2072749)) (lf 13429788191944845590572) (lf 3260741)) (node (node (lf 221199) (lf 113262583201856) (lf 221199) (lf 221199)) (node (lf 1843345) (lf 765702099425329160) (lf 1843345) (lf 1843345)) (lf 13724936103172250566740) (lf 3391869))) (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 122609640030216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1810525) (lf 11409063978) (lf 1810525) (lf 1810525)) (lf 1007735)) (node (node (lf 5301723143) (lf 9150422813661565763608) (lf 5301723143) (lf 5301723143)) (node (lf 135801968320663) (lf 90166933577764) (lf 135801968320663) (lf 135801968320663)) (lf 1990851) (lf 3326229)) (node (node (lf 1253401) (lf 117659287601196) (lf 1253401) (lf 1253401)) (node (lf 1441222253865320480) (lf 120952655151172) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 7584210991) (lf 3359063)) (node (node (lf 1826967) (lf 8855446067257749012544) (lf 1826967) (lf 1826967)) (node (lf 133605361377491) (lf 990907372917112840) (lf 133605361377491) (lf 133605361377491)) (lf 16712130803) (lf 13087408144))) (node (node (node (lf 90169886736517) (lf 1135030264486920288) (lf 90169886736517) (lf 90169886736517)) (node (lf 130303739076749) (lf 945832893937762316) (lf 130303739076749) (lf 130303739076749)) (node (lf 139103053766869) (lf 120958627840056) (lf 139103053766869) (lf 139103053766869)) (lf 2023663)) (node (node (lf 10805715085) (lf 9150548914451132366872) (lf 10805715085) (lf 10805715085)) (node (lf 8120639513) (lf 1099000916034355242) (lf 8120639513) (lf 8120639513)) (lf 16443547813) (lf 3309861)) (node (node (lf 10537361555) (lf 131953073193006) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 134155384815686) (lf 47834057990151) (lf 47834057990151)) (lf 13577380161132323242088) (lf 3490145)) (node (node (lf 12953329821) (lf 138552827412566) (lf 12953329821) (lf 12953329821)) (node (lf 64327135043605) (lf 91269397528596) (lf 64327135043605) (lf 64327135043605)) (lf 13872528070710259515448) (lf 1135014318682636312))) (node (node (node (lf 5033517067) (lf 9150449830861283524624) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 1004413777510744084) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843423) (lf 15838576744) (lf 1843423) (lf 1843423)) (lf 17249050873)) (node (node (lf 46730922074131) (lf 105563585773596) (lf 46730922074131) (lf 46730922074131)) (node (lf 16845856939) (lf 15838576735) (lf 16845856939) (lf 16845856939)) (lf 8255266891) (lf 3359035)) (node (node (lf 10478164982626875768844) (lf 123157516910646) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1053962173196812426) (lf 120953259155548) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577880275) (lf 3482023)) (node (node (lf 11611185285) (lf 9150593983432754987092) (lf 11611185285) (lf 11611185285)) (node (lf 16577650899) (lf 990873288056537108) (lf 16577650899) (lf 16577650899)) (lf 16980599003) (lf 1116987273641295907)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320964337722) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 1826824) (lf 7046897701) (lf 7046897701)) (node (lf 104576584825608357357961242) (lf 90166933356580) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599005)) (node (node (lf 6346382602072256233604) (lf 7084333434206809341976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2007205) (lf 122606552907812) (lf 2007205) (lf 2007205)) (lf 1892581) (lf 3178765)) (node (node (lf 1677910023) (lf 6862972516317008347180) (lf 1677910023) (lf 1677910023)) (node (lf 532543) (lf 1004413779926663224) (lf 532543) (lf 532543)) (lf 132507057823917) (lf 3211591)) (node (node (lf 86441664369572614215221262) (lf 123158187999296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033618231379) (lf 990883183660941320) (lf 50033618231379) (lf 50033618231379)) (lf 139104933028069) (lf 3359103))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 129755190755336) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725718605909) (lf 134151828045866) (lf 68725718605909) (lf 68725718605909)) (lf 974943)) (node (node (lf 11745239183) (lf 8855301930079440338968) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 1099000915631702052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315726437) (lf 3473689)) (node (node (lf 10330428900450345598996) (lf 136350985551916) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1597507) (lf 129757338239044) (lf 1597507) (lf 1597507)) (lf 110620845065368920025317422) (lf 3539287)) (node (node (lf 2214830105) (lf 9298239982621621616704) (lf 2214830105) (lf 2214830105)) (node (lf 8929206032956583854226) (lf 90169349013516) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577880247) (lf 878297595049787416))) (node (node (node (lf 4764852231) (lf 9150269686876188377104) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 860277698713649172) (lf 61026049777679) (lf 61026049777679)) (node (lf 139103053717661) (lf 14093533252) (lf 139103053717661) (lf 139103053717661)) (lf 9445859000902036996286)) (node (node (lf 5570207763) (lf 9298239960631389061144) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719513) (lf 778308) (lf 106115288719513) (lf 106115288719513)) (lf 7047274567) (lf 3375405)) (node (node (lf 14698111123) (lf 9298086850338686091310) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 1004423676739420234) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1657395039200706664) (lf 3195235)) (node (node (lf 15101075617) (lf 138553095848026) (lf 15101075617) (lf 15101075617)) (node (lf 121510330785941) (lf 9932668948) (lf 121510330785941) (lf 121510330785941)) (lf 16712130805) (lf 878304192388087836))) (node (node (node (lf 13624254603) (lf 131951059927056) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 1004423673115541524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843297) (lf 1098979471933341752) (lf 1843297) (lf 1843297)) (lf 17249018097)) (node (node (lf 10182981046451145187346) (lf 9298023790048298139676) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12953542813) (lf 1004403883919212594) (lf 12953542813) (lf 12953542813)) (lf 15906726091) (lf 3522875)) (node (node (lf 121506840682637) (lf 8265105215404137693238) (lf 121506840682637) (lf 121506840682637)) (node (lf 43435743043599) (lf 129749620686943) (lf 43435743043599) (lf 43435743043599)) (lf 16309182643) (lf 3277173)) (node (node (lf 3691372583) (lf 9150666047623862812768) (lf 3691372583) (lf 3691372583)) (node (lf 1843415) (lf 9003001981259928535060) (lf 1843415) (lf 1843415)) (lf 16846119099) (lf 11677491246)))) (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 12818350088) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510733439131) (lf 97867675353126) (lf 121510733439131) (lf 121510733439131)) (lf 139104664527069)) (node (node (lf 774704907278172292) (lf 100065759117336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 1004413778584485924) (lf 1499191) (lf 1499191)) (lf 1876131) (lf 3375377)) (node (node (lf 5838921751) (lf 7084387488397454164012) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 1098983324787834936) (lf 1581247) (lf 1581247)) (lf 1080994218402152620) (lf 3342663)) (node (node (lf 1564833) (lf 7822347334334842257472) (lf 1564833) (lf 1564833)) (node (lf 102158438020456222141603906) (lf 557064) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980549861) (lf 3506559))) (node (node (node (lf 2483134469) (lf 981902379597906006) (lf 2483134469) (lf 2483134469)) (node (lf 1351139264859242508) (lf 666609717040283660) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 53332555767837) (lf 120958225186866) (lf 53332555767837) (lf 53332555767837)) (lf 2105591)) (node (node (lf 13892968591) (lf 116558433779736) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558553) (lf 860285396771553322) (lf 35737953558553) (lf 35737953558553)) (lf 7852630117) (lf 3490077)) (node (node (lf 10805780629) (lf 9298167914032467279916) (lf 10805780629) (lf 10805780629)) (node (lf 680003) (lf 122609103093830) (lf 680003) (lf 680003)) (lf 16175194287) (lf 3178845)) (node (node (lf 2214797329) (lf 123159127523406) (lf 2214797329) (lf 2214797329)) (node (lf 64327672045651) (lf 9395798028) (lf 64327672045651) (lf 64327672045651)) (lf 2039929) (lf 13087473688))) (node (node (node (lf 1677795335) (lf 7084324422609508073488) (lf 1677795335) (lf 1677795335)) (node (lf 855780147877691534) (lf 1004400583371014164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1135030266232520860) (lf 16375513156) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067553)) (node (node (lf 10403094675) (lf 9150359765465805717532) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 14966931530) (lf 16711622809) (lf 16711622809)) (lf 66528037642343) (lf 3506479)) (node (node (lf 1286173) (lf 9298276001523035996206) (lf 1286173) (lf 1286173)) (node (lf 58829979607051) (lf 1062972121162809418) (lf 58829979607051) (lf 58829979607051)) (lf 1990771) (lf 3244397)) (node (node (lf 352291) (lf 136355548954736) (lf 352291) (lf 352291)) (node (lf 134705007206549) (lf 120956211920916) (lf 134705007206549) (lf 134705007206549)) (lf 17249018041) (lf 963877533110681628))) (node (node (node (lf 13624500363) (lf 6346382606463792283672) (lf 13624500363) (lf 13624500363)) (node (lf 1466517) (lf 1099000914557960212) (lf 1466517) (lf 1466517)) (node (lf 12987084341976450695200) (lf 1098993765584617540) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17248821441)) (node (node (lf 86321931657363) (lf 119857237147676) (lf 86321931657363) (lf 86321931657363)) (node (lf 2072763) (lf 909832140035276850) (lf 2072763) (lf 2072763)) (lf 16846250155) (lf 3440961)) (node (node (lf 14832345237) (lf 8265006138411358617658) (lf 14832345237) (lf 14832345237)) (node (lf 16040714443) (lf 738667307118723080) (lf 16040714443) (lf 16040714443)) (lf 66528306159701) (lf 3408249)) (node (node (lf 819750800901554310) (lf 122605479125012) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16711868569) (lf 747687705076613156) (lf 16711868569) (lf 16711868569)) (lf 68727732019293) (lf 1080971124630487086)))) (node (node (node (node (lf 1597575) (lf 13826023502) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 6375915528) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191345281055680184474) (lf 134151559610406) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445872513900345131228)) (node (node (lf 1140973575) (lf 7084387477402337886232) (lf 1140973575) (lf 1140973575)) (node (lf 101717107859607) (lf 990896932388569124) (lf 101717107859607) (lf 101717107859607)) (lf 1892515) (lf 3522833)) (node (node (lf 14429659287) (lf 8265006130714777223212) (lf 14429659287) (lf 14429659287)) (node (lf 1581121) (lf 111055641018431) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 3490127)) (node (node (lf 1564827) (lf 8265096213702441074752) (lf 1564827) (lf 1564827)) (node (lf 102158438020456222074355730) (lf 851976) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8121147479) (lf 878285499884830736))) (node (node (node (lf 4630814725) (lf 1008926176385433690) (lf 4630814725) (lf 4630814725)) (node (lf 11611234445) (lf 14966423564) (lf 11611234445) (lf 11611234445)) (node (lf 12839366271999406669852) (lf 12348588088) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2056439)) (node (node (lf 1224996691971784716) (lf 131951596797976) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136281) (lf 105014769532970) (lf 66524279136281) (lf 66524279136281)) (lf 7852564517) (lf 3522847)) (node (node (lf 1269787) (lf 9150449847353957941294) (lf 1269787) (lf 1269787)) (node (lf 1459212463387459588) (lf 6980100166) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8855513644349823500462) (lf 3375457)) (node (node (lf 6509830161) (lf 136353669906516) (lf 6509830161) (lf 6509830161)) (node (lf 64327135158293) (lf 129751768203276) (lf 64327135158293) (lf 64327135158293)) (lf 70926621122617) (lf 981891931351760920))) (node (node (node (lf 1006739467) (lf 95667175669776) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 122605479165972) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 134154512400466) (lf 794719) (lf 794719)) (lf 8658034753)) (node (node (lf 14161436819) (lf 8264961085922410414108) (lf 14161436819) (lf 14161436819)) (node (lf 11584834533905444192282) (lf 14967079004) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 7449976939) (lf 3359031)) (node (node (lf 51129237020685) (lf 8855301946572114755638) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519691862294538) (lf 115455701016658) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7718199347) (lf 3285391)) (node (node (lf 1400995) (lf 8265105228598277226574) (lf 1400995) (lf 1400995)) (node (lf 12618104422856248672326) (lf 828743699860488212) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8389615675) (lf 1135014318951071772))) (node (node (node (lf 24740957921293) (lf 8855139800492854706200) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443138197) (lf 12819136548) (lf 16443138197) (lf 16443138197)) (node (lf 17248821469) (lf 990907372917112902) (lf 17248821469) (lf 17248821469)) (lf 3219847)) (node (node (lf 10268876933) (lf 138548935098396) (lf 10268876933) (lf 10268876933)) (node (lf 2072769) (lf 105015306682418) (lf 2072769) (lf 2072769)) (lf 68727060930661) (lf 3547567)) (node (node (lf 270359) (lf 138550948364346) (lf 270359) (lf 270359)) (node (lf 1974479) (lf 76970377445384) (lf 1974479) (lf 1974479)) (lf 112434676557187077582389332) (lf 3539321)) (node (node (lf 8486322024707295297670) (lf 81370235961352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16711852185) (lf 11006410788) (lf 16711852185) (lf 16711852185)) (lf 114852675792889672658419804) (lf 963877534855512118))))) (node (node (node (node (node (lf 155653) (lf 13087752250) (lf 155653) (lf 155653)) (node (lf 7046897703) (lf 516104) (lf 7046897703) (lf 7046897703)) (node (lf 1794139) (lf 129753378816036) (lf 1794139) (lf 1794139)) (lf 139105067245805)) (node (node (lf 95117487743115) (lf 94568200896536) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443187365) (lf 1004403882979688484) (lf 16443187365) (lf 16443187365)) (lf 942187) (lf 3326211)) (node (node (lf 7822122132367603810436) (lf 9150666010240467468316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2072733) (lf 101161445654584) (lf 2072733) (lf 2072733)) (lf 139104396091627) (lf 3293509)) (node (node (lf 516123) (lf 116561118134336) (lf 516123) (lf 516123)) (node (lf 1974417) (lf 11006148616) (lf 1974417) (lf 1974417)) (lf 139104933028083) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 15033983072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 120959097602056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332555817045) (lf 120957688315946) (lf 53332555817045) (lf 53332555817045)) (lf 1007727)) (node (node (lf 5301985295) (lf 105563317338136) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 1062954526426628132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990819) (lf 3375385)) (node (node (lf 31337759285257) (lf 119858310889516) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526433) (lf 122610311200836) (lf 12953526433) (lf 12953526433)) (lf 7449960527) (lf 3408215)) (node (node (lf 1564815) (lf 9150593972437638709312) (lf 1564815) (lf 1564815)) (node (lf 8929206034056162730178) (lf 120953259130888) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16712130791) (lf 963877532305375248))) (node (node (node (lf 1105927) (lf 5756068777307456864272) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 990868890211549196) (lf 15906218125) (lf 15906218125)) (node (lf 121510733455517) (lf 12348883000) (lf 121510733455517) (lf 121510733455517)) (lf 2023647)) (node (node (lf 87970662170764) (lf 9150593950447406153752) (lf 87970662170764) (lf 87970662170764)) (node (lf 12953526455) (lf 12348547128) (lf 12953526455) (lf 12953526455)) (lf 134156258156708) (lf 3326245)) (node (node (lf 10537361547) (lf 136351119769646) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854511682) (lf 945866978798223434) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1657386792662171752) (lf 3514795)) (node (node (lf 10805780625) (lf 123159932829786) (lf 10805780625) (lf 10805780625)) (node (lf 14832804051) (lf 93468420816916) (lf 14832804051) (lf 14832804051)) (lf 13872496543863466164280) (lf 878296495806578716))) (node (node (node (lf 9597722763) (lf 116557896908816) (lf 9597722763) (lf 9597722763)) (node (lf 12550856883) (lf 945837291984273428) (lf 12550856883) (lf 12550856883)) (node (lf 1827035) (lf 16375513192) (lf 1827035) (lf 1827035)) (lf 17249050865)) (node (node (lf 15944596496389) (lf 8265006121918684200988) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227823600260169882) (lf 15839518828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7181262891) (lf 3391803)) (node (node (lf 10537361549) (lf 136351656640566) (lf 10537361549) (lf 10537361549)) (node (lf 8634058124478159274122) (lf 1062970465587028060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577880243) (lf 3506545)) (node (node (lf 15369347237) (lf 9298167936022699835476) (lf 15369347237) (lf 15369347237)) (node (lf 14430134423) (lf 1098959680724041748) (lf 14430134423) (lf 14430134423)) (lf 16980598971) (lf 1116987273641484332)))) (node (node (node (node (lf 1106053) (lf 12885426211) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 105015306240008) (lf 7046733833) (lf 7046733833)) (node (lf 104576584825607806998102042) (lf 1098968476817063972) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141304224653533)) (node (node (lf 702640716170477700) (lf 95667712540696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2007189) (lf 105014366879780) (lf 2007189) (lf 2007189)) (lf 1925349) (lf 3244301)) (node (node (lf 3691192343) (lf 95669054717996) (lf 3691192343) (lf 3691192343)) (node (lf 516155) (lf 1004418177973239864) (lf 516155) (lf 516155)) (lf 139104396091565) (lf 3227975)) (node (node (lf 1319067) (lf 131954281152576) (lf 1319067) (lf 1319067)) (node (lf 63228026216531) (lf 11408850952) (lf 63228026216531) (lf 63228026216531)) (lf 16980582645) (lf 3383707))) (node (node (node (lf 2483101701) (lf 963883583041880142) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 129749620613128) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398294557) (lf 101167015591986) (lf 51133398294557) (lf 51133398294557)) (lf 909407)) (node (node (lf 13892722831) (lf 9150449835259330035736) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 12819152934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852597349) (lf 3490073)) (node (node (lf 10330428900450345598984) (lf 138550008840236) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 565315) (lf 134153237332036) (lf 565315) (lf 565315)) (lf 16175194347) (lf 3359067)) (node (node (lf 2214830097) (lf 9298276011418640646208) (lf 2214830097) (lf 2214830097)) (node (lf 8929206034056095482002) (lf 93467883945996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577781943) (lf 878301993096364056))) (node (node (node (lf 4764917767) (lf 7084252365015470014480) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 9932890132) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1135030266232520916) (lf 14764703812) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2105473)) (node (node (lf 3422773267) (lf 9298275989428408090648) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184567) (lf 1826884) (lf 136902151184567) (lf 136902151184567)) (lf 16040911015) (lf 3391789)) (node (node (lf 14698111115) (lf 9150539919346505515054) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 111057654505546) (lf 1663051) (lf 1663051)) (lf 16175194349) (lf 3228003)) (node (node (lf 8265006124671490523280) (lf 131956428636256) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16443482325) (lf 9932685332) (lf 16443482325) (lf 16443482325)) (lf 16712130745) (lf 13087506460))) (node (node (node (lf 11476787339) (lf 136349106503696) (lf 11476787339) (lf 11476787339)) (node (lf 1515699) (lf 81370840555540) (lf 1515699) (lf 1515699)) (node (lf 70925010313249) (lf 9002956965054864048184) (lf 70925010313249) (lf 70925010313249)) (lf 17249018049)) (node (node (lf 10182981044251920580612) (lf 113260167282716) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980123835) (lf 97862910771250) (lf 16980123835) (lf 16980123835)) (lf 15906726059) (lf 3350935)) (node (node (lf 14832378013) (lf 9150593966940080570422) (lf 14832378013) (lf 14832378013)) (node (lf 61028197556239) (lf 134153237332072) (lf 61028197556239) (lf 61028197556239)) (lf 9224480056519836713138) (lf 3309941)) (node (node (lf 56628540137479) (lf 9298240000213807661152) (lf 56628540137479) (lf 56628540137479)) (node (lf 15101255833) (lf 91270471270436) (lf 15101255833) (lf 15101255833)) (lf 9298289549712696230074) (lf 13087653934)))) (node (node (node (node (lf 1597573) (lf 1080969471201902627) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 6375899144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138003542139035) (lf 101166210285606) (lf 138003542139035) (lf 138003542139035)) (lf 16980549869)) (node (node (lf 774704907479523460) (lf 8264961083723387158552) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424633258007) (lf 945860936114782244) (lf 65424633258007) (lf 65424633258007)) (lf 1925351) (lf 3440913)) (node (node (lf 10268893331) (lf 8264979109117012951084) (lf 10268893331) (lf 10268893331)) (node (lf 1564859) (lf 1099000916973879352) (lf 1564859) (lf 1564859)) (lf 1135039063399415980) (lf 3162443)) (node (node (lf 1826977) (lf 8265069192104676802624) (lf 1826977) (lf 1826977)) (node (lf 102157552558725185994768402) (lf 13556596744) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980549845) (lf 107212047671312))) (node (node (node (lf 4630618117) (lf 1008923977362178134) (lf 4630618117) (lf 4630618117)) (node (lf 11611234469) (lf 738667311078342668) (lf 11611234469) (lf 11611234469)) (node (lf 68725987057693) (lf 11946229810) (lf 68725987057693) (lf 68725987057693)) (lf 2105583)) (node (node (lf 7600842263877932630150) (lf 117657945423896) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524816023607) (lf 860288695306485802) (lf 66524816023607) (lf 66524816023607)) (lf 7315693637) (lf 3522845)) (node (node (lf 12416393365) (lf 9298276000423524368428) (lf 12416393365) (lf 12416393365)) (node (lf 1663171) (lf 115455096930374) (lf 1663171) (lf 1663171)) (lf 16040943791) (lf 3244381)) (node (node (lf 4362346521) (lf 119860995244116) (lf 4362346521) (lf 4362346521)) (node (lf 51132995624981) (lf 111060070252556) (lf 51132995624981) (lf 51132995624981)) (lf 66528440393833) (lf 927848735823216664))) (node (node (node (lf 1677795333) (lf 94567664025616) (lf 1677795333) (lf 1677795333)) (node (lf 1071961176664260774) (lf 860288693830090772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1135028616763703452) (lf 13556842570) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067521)) (node (node (lf 14161191059) (lf 95667980976156) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184537) (lf 14093639762) (lf 136902151184537) (lf 136902151184537)) (lf 8121032805) (lf 3162419)) (node (node (lf 15944730714125) (lf 102266795671606) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328519692063694914) (lf 1099000918181838922) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7852679251) (lf 3309933)) (node (node (lf 417827) (lf 138554572243056) (lf 417827) (lf 417827)) (node (lf 1098999269653364884) (lf 9932963860) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153058410315284664) (lf 981891931620196380))) (node (node (node (lf 7453250302387237781643) (lf 7084252369413516525592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2007219) (lf 860280998322323492) (lf 2007219) (lf 2007219)) (node (lf 12987084341976450695200) (lf 1098999263142838340) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9482761497348356702400)) (node (node (lf 10268876947) (lf 123155772080156) (lf 10268876947) (lf 10268876947)) (node (lf 16980074653) (lf 1004413779524010034) (lf 16980074653) (lf 16980074653)) (lf 15772246187) (lf 3473729)) (node (node (lf 14832345229) (lf 8855301948771138011194) (lf 14832345229) (lf 14832345229)) (node (lf 13893197967) (lf 765688905285599240) (lf 13893197967) (lf 13893197967)) (lf 68727597867109) (lf 3424633)) (node (node (lf 1035927981531652258) (lf 105012755791880) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1843413) (lf 93469494558756) (lf 1843413) (lf 1843413)) (lf 70926889558125) (lf 878307492667850806)))) (node (node (node (node (lf 1204363) (lf 14228676692) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 111063492804616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9224371956933029675162) (lf 828753597881057318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056887)) (node (node (lf 3154255887) (lf 102264782405656) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 990882084351082532) (lf 135802102669479) (lf 135802102669479)) (lf 1990891) (lf 3178773)) (node (node (lf 12282159251) (lf 9150449846254446313516) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047669792) (lf 111057050353732) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 7584211051) (lf 3162451)) (node (node (lf 1826971) (lf 8855392024062220468288) (lf 1826971) (lf 1826971)) (node (lf 120410953392339) (lf 15838576648) (lf 120410953392339) (lf 120410953392339)) (lf 8121147447) (lf 878287698908119056))) (node (node (node (lf 10000375941) (lf 1117012567442522202) (lf 10000375941) (lf 10000375941)) (node (lf 15906218155) (lf 828739303625916428) (lf 15906218155) (lf 15906218155)) (node (lf 105181121531399715726983196) (lf 12348604472) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 2056431)) (node (node (lf 1224996691971784712) (lf 136349643374616) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4362543129) (lf 1004418177033715754) (lf 4362543129) (lf 4362543129)) (lf 6778560549) (lf 3178789)) (node (node (lf 3959660571) (lf 116559910174766) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 129755190755398) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1974385) (lf 3408225)) (node (node (lf 6510092321) (lf 138552693194836) (lf 6510092321) (lf 6510092321)) (node (lf 64327672045637) (lf 134149814779916) (lf 64327672045637) (lf 64327672045637)) (lf 66528306077753) (lf 1008913529116033048))) (node (node (node (lf 2885787659) (lf 102264245534736) (lf 2885787659) (lf 2885787659)) (node (lf 63225610002451) (lf 81370236370964) (lf 63225610002451) (lf 63225610002451)) (node (lf 778331) (lf 14764802140) (lf 778331) (lf 778331)) (lf 8657969249)) (node (node (lf 7748434236364146507923) (lf 8855256896282189807644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 1564776) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7315742795) (lf 3424567)) (node (node (lf 10477894764999764770828) (lf 9150449851752004452406) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053962173398212802) (lf 1062964968028889170) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16577896691) (lf 3375473)) (node (node (lf 1466531) (lf 8265123242996786741326) (lf 1466531) (lf 1466531)) (node (lf 12617996332616565440534) (lf 7748461254658811691028) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 8255135803) (lf 878301994438541356))) (node (node (node (lf 80999653353768227677749252) (lf 9150287705672744402968) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515685) (lf 14966620196) (lf 1515685) (lf 1515685)) (node (lf 2105569) (lf 1098999263142838342) (lf 2105569) (lf 2105569)) (lf 3227907)) (node (node (lf 14295441557) (lf 7896134290838605381660) (lf 14295441557) (lf 14295441557)) (node (lf 12953428125) (lf 1062972119552196658) (lf 12953428125) (lf 12953428125)) (lf 68727060930605) (lf 3178821)) (node (node (lf 270351) (lf 9150539925943575281722) (lf 270351) (lf 270351)) (node (lf 1695889) (lf 1098955282677071880) (lf 1695889) (lf 1695889)) (lf 13724936103172250681428) (lf 3187075)) (node (node (lf 3825524773) (lf 122605478772744) (lf 3825524773) (lf 3825524773)) (node (lf 2040033) (lf 11006427172) (lf 2040033) (lf 2040033)) (lf 14020102025499227619436) (lf 1008913531129298998))))) (node (node (node (node (node (lf 90119) (lf 981891933633462330) (lf 90119) (lf 90119)) (node (lf 7046750217) (lf 1564680) (lf 7046750217) (lf 7046750217)) (node (lf 51133398278219) (lf 134151425392676) (lf 51133398278219) (lf 51133398278219)) (lf 139105067180253)) (node (node (lf 86321394720901) (lf 8264916047727113371672) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443187349) (lf 105014366863396) (lf 16443187349) (lf 16443187349)) (lf 876579) (lf 3211529)) (node (node (lf 1237015) (lf 9298239962830412316700) (lf 1237015) (lf 1237015)) (node (lf 16979959965) (lf 122607895085112) (lf 16979959965) (lf 16979959965)) (lf 132507057873069) (lf 3342661)) (node (node (lf 188431) (lf 117660629778496) (lf 188431) (lf 188431)) (node (lf 131956429406352) (lf 990882084149297160) (lf 131956429406352) (lf 131956429406352)) (lf 16712114419) (lf 3441021))) (node (node (node (lf 1089541) (lf 16107724912) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 120952655151112) (lf 1417261) (lf 1417261)) (node (lf 68725987057755) (lf 11409358890) (lf 68725987057755) (lf 68725987057755)) (lf 1007711)) (node (node (lf 9731956875) (lf 7600923333064909127704) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 1062939679261450276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8929278100447367282850) (lf 3408153)) (node (node (lf 84626873552489231146975240) (lf 123156845821996) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 17248559289) (lf 12818645060) (lf 17248559289) (lf 17248559289)) (lf 7449927727) (lf 3424599)) (node (node (lf 8191210140627507527822) (lf 9298167925027583557696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8043744303020015894674) (lf 6051198665889813790732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130775) (lf 1008913528579162128))) (node (node (node (lf 1006706695) (lf 7084234350616960499728) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 76972794044428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 139103053766813) (lf 129754720993336) (lf 139103053766813) (lf 139103053766813)) (lf 1958111)) (node (node (lf 1204243) (lf 9298167903037351002136) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 12819300408) (lf 12416639129) (lf 12416639129)) (lf 1892455) (lf 3162411)) (node (node (lf 12550643867) (lf 138550143057966) (lf 12550643867) (lf 12550643867)) (node (lf 12027664488512300269574) (lf 1004418179181199434) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1657395039200723052) (lf 3539297)) (node (node (lf 12953329817) (lf 131956025983066) (lf 12953329817) (lf 12953329817)) (node (lf 16443416787) (lf 97866467393556) (lf 16443416787) (lf 16443416787)) (lf 13872528070710259417144) (lf 878297595318222876))) (node (node (node (lf 10403029131) (lf 117657408552976) (lf 10403029131) (lf 10403029131)) (node (lf 16308953267) (lf 1004418175557320724) (lf 16308953267) (lf 16308953267)) (node (lf 1827031) (lf 134156257230956) (lf 1827031) (lf 1827031)) (lf 17249050849)) (node (node (lf 46731190542357) (lf 8855301932278463594524) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581243) (lf 16375513183) (lf 1581243) (lf 1581243)) (lf 16040960235) (lf 3440955)) (node (node (lf 14832345243) (lf 8265096208204882935862) (lf 14832345243) (lf 14832345243)) (node (lf 1695823) (lf 1098999263142838335) (lf 1695823) (lf 1695823)) (lf 16846315731) (lf 3539313)) (node (node (lf 1026915284114751620) (lf 9150666041026793046100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1108007568553951382) (lf 8117513229723985657876) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846315739) (lf 878304193596047406)))) (node (node (node (node (lf 1138821) (lf 12886237248) (lf 1138821) (lf 1138821)) (node (lf 7046897673) (lf 105015708942344) (lf 7046897673) (lf 7046897673)) (node (lf 121510733439179) (lf 990882084955062308) (lf 121510733439179) (lf 121510733439179)) (lf 17249050861)) (node (node (lf 774698310208405636) (lf 9297942723055982067736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443023509) (lf 90166329393188) (lf 16443023509) (lf 16443023509)) (lf 1990885) (lf 3293453)) (node (node (lf 5838675991) (lf 9150404810258172526636) (lf 5838675991) (lf 5838675991)) (node (lf 516151) (lf 990893079467360312) (lf 516151) (lf 516151)) (lf 1135039063399416036) (lf 3260743)) (node (node (lf 1319063) (lf 136352327729216) (lf 1319063) (lf 1319063)) (node (lf 50033618214931) (lf 11945787400) (lf 50033618214931) (lf 50033618214931)) (lf 16712114405) (lf 3408255))) (node (node (node (lf 4630585349) (lf 1008919579315667022) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 134153237331976) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718605853) (lf 11945934898) (lf 68725718605853) (lf 68725718605853)) (lf 115457138689183988937637950)) (node (node (lf 11745222795) (lf 9298023787849274884120) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 12819185706) (lf 1515577) (lf 1515577)) (lf 7047258181) (lf 3391773)) (node (node (lf 10268893333) (lf 9150548925446248644652) (lf 10268893333) (lf 10268893333)) (node (lf 581699) (lf 134155384815684) (lf 581699) (lf 581699)) (lf 16175194343) (lf 3391835)) (node (node (lf 4362346525) (lf 116562057658446) (lf 4362346525) (lf 4362346525)) (node (lf 1744981) (lf 97865930522636) (lf 1744981) (lf 1744981)) (lf 16577650871) (lf 878307490654584856))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 14966489108) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1008927827197329564) (lf 852036) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658067577)) (node (node (lf 5570453523) (lf 6715389547731715719196) (lf 5570453523) (lf 5570453523)) (node (lf 12953526425) (lf 1826886) (lf 12953526425) (lf 12953526425)) (lf 16577781927) (lf 3359023)) (node (node (lf 14698373275) (lf 9150593962542034059310) (lf 14698373275) (lf 14698373275)) (node (lf 58829979639883) (lf 1062960575552520266) (lf 58829979639883) (lf 58829979639883)) (lf 17248952557) (lf 3309923)) (node (node (lf 303139) (lf 136354475212896) (lf 303139) (lf 303139)) (node (lf 14832803989) (lf 111060607123476) (lf 14832803989) (lf 14832803989)) (lf 17249018101) (lf 927848736091652124))) (node (node (node (lf 13624270987) (lf 138548129792016) (lf 13624270987) (lf 13624270987)) (node (lf 12416606357) (lf 1062930883168428052) (lf 12416606357) (lf 12416606357)) (node (lf 1585337444088922204) (lf 1062950674377801784) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 17248952545)) (node (node (lf 10182981046450943836164) (lf 116558702215196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1532077) (lf 122607492431922) (lf 1532077) (lf 1532077)) (lf 16040943819) (lf 3375425)) (node (node (lf 10537312397) (lf 9298167919530025418806) (lf 10537312397) (lf 10537312397)) (node (lf 12322920488879339945998) (lf 1099008066416705644) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2007157) (lf 3252619)) (node (node (lf 100617059360903) (lf 9298276029010826690656) (lf 100617059360903) (lf 100617059360903)) (node (lf 2040023) (lf 6789149506826970382372) (lf 2040023) (lf 2040023)) (lf 2072701) (lf 927848737299611694)))) (node (node (node (node (lf 1138823) (lf 1080969471201927232) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 14965833736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003407855819) (lf 11140628518) (lf 138003407855819) (lf 138003407855819)) (lf 16980549853)) (node (node (lf 1171471) (lf 8855256894083166552088) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 945846088077295652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990887) (lf 3457297)) (node (node (lf 10268893319) (lf 9150422824656682041388) (lf 10268893319) (lf 10268893319)) (node (lf 1564855) (lf 6375915588) (lf 1564855) (lf 1564855)) (lf 1135037413930598572) (lf 3244363)) (node (node (lf 1269911) (lf 9150512907644345892928) (lf 1269911) (lf 1269911)) (node (lf 102158438002440724053245970) (lf 14093533192) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9298276040563618513108) (lf 107212852977692))) (node (node (node (lf 2483200005) (lf 1080981571400237142) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 12818939916) (lf 95119232770189) (lf 95119232770189)) (node (lf 68725718556701) (lf 129754318340146) (lf 68725718556701) (lf 68725718556701)) (lf 2105567)) (node (node (lf 1187857) (lf 119856968712216) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 1004403883382341674) (lf 3825655833) (lf 3825655833)) (lf 7315693605) (lf 3359007)) (node (node (lf 12416458905) (lf 105564793733166) (lf 12416458905) (lf 12416458905)) (node (lf 1728707) (lf 120952655151174) (lf 1728707) (lf 1728707)) (lf 16040911023) (lf 3277149)) (node (node (lf 6509830169) (lf 123159530176596) (lf 6509830169) (lf 6509830169)) (node (lf 64327135158341) (lf 120955675049996) (lf 64327135158341) (lf 64327135158341)) (lf 66528440393785) (lf 963859940656201752))) (node (node (node (lf 1677860873) (lf 8264916043329066860560) (lf 1677860873) (lf 1677860873)) (node (lf 1071961176664260750) (lf 1004403881905946644) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1135030266232471708) (lf 120960372670546) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658034801)) (node (node (lf 14161207443) (lf 9297942725255005323292) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780440) (lf 14966997074) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 8121098345) (lf 3277107)) (node (node (lf 51129505521685) (lf 105565330604086) (lf 51129505521685) (lf 51129505521685)) (node (lf 12175256455500754599946) (lf 990907373118521426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7852679219) (lf 3342701)) (node (node (lf 1351843) (lf 138555109113976) (lf 1351843) (lf 1351843)) (node (lf 1761367) (lf 129752305074196) (lf 1761367) (lf 1761367)) (lf 2056315) (lf 1008913529384468508))) (node (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (node (lf 12013838485) (lf 1004396186398179364) (lf 12013838485) (lf 12013838485)) (node (lf 1585337444088922144) (lf 129749620686916) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3162371)) (node (node (lf 86321931657349) (lf 131951865233436) (lf 86321931657349) (lf 86321931657349)) (node (lf 1581229) (lf 945860937054306354) (lf 1581229) (lf 1581229)) (lf 9224444023324234301610) (lf 3506497)) (node (node (lf 8117288054694580748428) (lf 9150449853951027707962) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1071978770998050958) (lf 9395339272) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 68727597867093) (lf 3449251)) (node (node (lf 1035923583015338118) (lf 76972189384712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 2040021) (lf 97867541135396) (lf 2040021) (lf 2040021)) (lf 70926889492573) (lf 13087719478)))) (node (node (node (node (lf 1335435) (lf 14362894422) (lf 1335435) (lf 1335435)) (node (lf 8633913991695816810658) (lf 122609103093768) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9224371956933029609626) (lf 990883184466690086) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056879)) (node (node (lf 5301739535) (lf 8264979098121896673304) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 1004423674189283364) (lf 100617327796375) (lf 100617327796375)) (lf 1925315) (lf 3277077)) (node (node (lf 12282159239) (lf 113261241024556) (lf 12282159239) (lf 12282159239)) (node (lf 1441222253865320504) (lf 122609103093828) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 7584211047) (lf 3195219)) (node (node (lf 1237135) (lf 9150539929242110165056) (lf 1237135) (lf 1237135)) (node (lf 133605361361107) (lf 16375513096) (lf 133605361361107) (lf 133605361361107)) (lf 7986798647) (lf 878297594512916496))) (node (node (node (lf 11074117765) (lf 1135026965952036954) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 76972189843468) (lf 11611185293) (lf 11611185293)) (node (lf 139103322218715) (lf 111063023042616) (lf 139103322218715) (lf 139103322218715)) (lf 2056415)) (node (node (lf 1224996691971768328) (lf 138548666662936) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8120705081) (lf 1004423674591936554) (lf 8120705081) (lf 8120705081)) (lf 16443613413) (lf 3195173)) (node (node (lf 6107144219) (lf 117659421818926) (lf 6107144219) (lf 6107144219)) (node (lf 11953940565910645915652) (lf 129749620613190) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129856946281) (lf 3440993)) (node (node (lf 10805813401) (lf 119861129461846) (lf 10805813401) (lf 10805813401)) (node (lf 51132995510293) (lf 8117513225325939146764) (lf 51132995510293) (lf 51132995510293)) (lf 13872528070710259515496) (lf 1080971123154092056))) (node (node (node (lf 5033271307) (lf 105562780467216) (lf 5033271307) (lf 5033271307)) (node (lf 63225878437907) (lf 122605479182356) (lf 63225878437907) (lf 63225878437907)) (node (lf 778327) (lf 129757136912476) (lf 778327) (lf 778327)) (lf 8657969217)) (node (node (lf 1220629) (lf 9297978754052024352796) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 1826920) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7315742763) (lf 3506487)) (node (node (lf 10478164982626875818004) (lf 116560447045686) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 981897982089117834) (lf 1062972121699680338) (lf 981897982089117834) (lf 981897982089117834)) (lf 16846332147) (lf 3408241)) (node (node (lf 1351717) (lf 8265123246295321624660) (lf 1351717) (lf 1351717)) (node (lf 12618104422856248672278) (lf 9002839851673342902292) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980599027) (lf 878304193461829676))) (node (node (node (lf 9887652990688889487364) (lf 9297861658262689251352) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1515669) (lf 860285396368900132) (lf 1515669) (lf 1515669)) (node (lf 1843361) (lf 9003002010946742485066) (lf 1843361) (lf 1843361)) (lf 3260675)) (node (node (lf 10537312389) (lf 8043735265026314502172) (lf 10537312389) (lf 10537312389)) (node (lf 16980123821) (lf 1098983324385181746) (lf 16980123821) (lf 16980123821)) (lf 110016824881924623630630956) (lf 3195205)) (node (node (lf 778273) (lf 9298122885732774887482) (lf 778273) (lf 778273)) (node (lf 16174932113) (lf 738671705165299720) (lf 16174932113) (lf 16174932113)) (lf 13724918087124272316500) (lf 3219847)) (node (node (lf 2617548809) (lf 105014366601224) (lf 2617548809) (lf 2617548809)) (node (lf 1843353) (lf 111061680865316) (lf 1843353) (lf 1843353)) (lf 14020102025499227619420) (lf 1080971125167358006))))) (node (node (node (node (node (lf 155655) (lf 1008913531397734458) (lf 155655) (lf 155655)) (node (lf 3825508361) (lf 778248) (lf 3825508361) (lf 3825508361)) (node (lf 67626206978123) (lf 828752498369429540) (lf 67626206978123) (lf 67626206978123)) (lf 16980599021)) (node (node (lf 95117487743109) (lf 9297933715856727310360) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351829) (lf 90166329376804) (lf 1351829) (lf 1351829)) (lf 106994141370981130044981282) (lf 3326217)) (node (node (lf 1677910035) (lf 9298275991627431346204) (lf 1677910035) (lf 1677910035)) (node (lf 1135012671697289372) (lf 105015709057080) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 139104396091621) (lf 3162439)) (node (node (lf 516119) (lf 119859653066816) (lf 516119) (lf 516119)) (node (lf 1728595) (lf 11140382728) (lf 1728595) (lf 1728595)) (lf 16980549875) (lf 3539325))) (node (node (node (lf 872488965) (lf 16644595832) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 6980100104) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332555816989) (lf 129753781469226) (lf 53332555816989) (lf 53332555816989)) (lf 974959)) (node (node (lf 9731956871) (lf 8265006119719660945432) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 1098983323445657636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876069) (lf 3424537)) (node (node (lf 10330320810210796666888) (lf 131952938975276) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1153027620231119008) (lf 129749620613188) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7449731119) (lf 3490135)) (node (node (lf 1318945) (lf 9150666030031676768320) (lf 1318945) (lf 1318945)) (node (lf 8929188018558074372242) (lf 81373255860236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16712130743) (lf 878287699444989976))) (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 1062926485121916940) (lf 1433647) (lf 1433647)) (node (lf 139103322218709) (lf 134152767569976) (lf 139103322218709) (lf 139103322218709)) (lf 1958079)) (node (node (lf 3422724115) (lf 9150666008041444212760) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 14966784056) (lf 16711622839) (lf 16711622839)) (lf 7449944167) (lf 3309867)) (node (node (lf 14698127515) (lf 8265069182209072152622) (lf 14698127515) (lf 14698127515)) (node (lf 12027736546106338197510) (lf 990902975072010314) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1657395039200723048) (lf 3162467)) (node (node (lf 12953329809) (lf 136354072559706) (lf 12953329809) (lf 12953329809)) (node (lf 14295916693) (lf 101165002326036) (lf 14295916693) (lf 14295916693)) (lf 13872528070710125199416) (lf 878301993364799516))) (node (node (node (lf 11476770955) (lf 123154966773776) (lf 11476770955) (lf 11476770955)) (node (lf 133602945163411) (lf 990873288258060308) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827023) (lf 945857082321043512) (lf 1827023) (lf 1827023)) (lf 17249050817)) (node (node (lf 10182728842672787832836) (lf 9150449837458353291292) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953542829) (lf 860288695843356722) (lf 12953542829) (lf 12953542829)) (lf 16846266603) (lf 3506491)) (node (node (lf 10805813389) (lf 9150539923744552026166) (lf 10805813389) (lf 10805813389)) (node (lf 61028197556295) (lf 1099000919389798492) (lf 61028197556295) (lf 61028197556295)) (lf 16846315699) (lf 3178869)) (node (node (lf 1368103) (lf 9298276022413756923988) (lf 1368103) (lf 1368103)) (node (lf 1761493) (lf 9002956945263654748180) (lf 1761493) (lf 1761493)) (lf 16846250203) (lf 11677319203)))) (node (node (node (node (lf 1204357) (lf 12885450816) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 122607894986760) (lf 1400875) (lf 1400875)) (node (lf 138003542139091) (lf 1098968476817358884) (lf 138003542139091) (lf 138003542139091)) (lf 17249050845)) (node (node (lf 774704907479523466) (lf 7084369463003828371480) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1098979476094877844) (lf 909832139095752740) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 1876163) (lf 3326221)) (node (node (lf 5838659603) (lf 9297978762848117375020) (lf 5838659603) (lf 5838659603)) (node (lf 516143) (lf 1062950674377728056) (lf 516143) (lf 516143)) (lf 9298240007368016167084) (lf 3293511)) (node (node (lf 1319055) (lf 138551351017536) (lf 1319055) (lf 1319055)) (node (lf 63227757748243) (lf 12348489736) (lf 63227757748243) (lf 63227757748243)) (lf 16712114389) (lf 3441023))) (node (node (node (lf 1409392645) (lf 1008922877850550356) (lf 1409392645) (lf 1409392645)) (node (lf 1351139264859291660) (lf 134155384815624) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 68725987057749) (lf 115460666966066) (lf 68725987057749) (lf 68725987057749)) (lf 2105595)) (node (node (lf 11745222791) (lf 113259898847256) (lf 11745222791) (lf 11745222791)) (node (lf 4362543159) (lf 14966669354) (lf 4362543159) (lf 4362543159)) (lf 7047258149) (lf 3440925)) (node (node (lf 12416393367) (lf 9150593961442522431532) (lf 12416393367) (lf 12416393367)) (node (lf 614467) (lf 111057050353734) (lf 614467) (lf 614467)) (lf 16175194319) (lf 3490139)) (node (node (lf 6509830173) (lf 119860592590926) (lf 6509830173) (lf 6509830173)) (node (lf 51132995625029) (lf 101164465455116) (lf 51132995625029) (lf 51132995625029)) (lf 9150697582724241866934) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 8264843985735028801552) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 860285395295158292) (lf 131403384971431) (lf 131403384971431)) (node (lf 9298167940976811344028) (lf 15838576708) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658067569)) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 13556768842) (lf 16711688377) (lf 16711688377)) (lf 135255904018598) (lf 3440943)) (node (node (lf 8043618171440365453450) (lf 9298167915131978907694) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033081278475) (lf 1062960569982378058) (lf 50033081278475) (lf 50033081278475)) (lf 140753663541484) (lf 3178861)) (node (node (lf 319523) (lf 138553498501216) (lf 319523) (lf 319523)) (node (lf 16443416725) (lf 115458653700116) (lf 16443416725) (lf 16443416725)) (lf 16712114361) (lf 954870333855924252))) (node (node (node (lf 11476885643) (lf 9150593946049359642640) (lf 11476885643) (lf 11476885643)) (node (lf 1466533) (lf 1062972117538930708) (lf 1466533) (lf 1466533)) (node (lf 1585320401457348640) (lf 990907372917112900) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 17248952513)) (node (node (lf 10182981046451145187332) (lf 117658213859356) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1532061) (lf 105015306403890) (lf 1532061) (lf 1532061)) (lf 16040943787) (lf 3408193)) (node (node (lf 121506572181645) (lf 105565599039546) (lf 121506572181645) (lf 121506572181645)) (node (lf 100949364644899552838074382) (lf 666609712007053320) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68727597867123) (lf 3375481)) (node (node (lf 127005875364007) (lf 9298276037806919712880) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761433) (lf 8117315080136474017828) (lf 1761433) (lf 1761433)) (lf 68727732084845) (lf 1008913530592428078)))) (node (node (node (node (lf 1204359) (lf 1116999922857476160) (lf 1204359) (lf 1204359)) (node (lf 96218878664843) (lf 12818366472) (lf 96218878664843) (lf 96218878664843)) (node (lf 9224371956933029675210) (lf 11140923430) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16980484317)) (node (node (lf 1140973579) (lf 9150404799263056248856) (lf 1140973579) (lf 1140973579)) (node (lf 101717107957927) (lf 1004418176631062564) (lf 101717107957927) (lf 101717107957927)) (lf 1892547) (lf 3490065)) (node (node (lf 12282175639) (lf 105564659515436) (lf 12282175639) (lf 12282175639)) (node (lf 1564847) (lf 14965850180) (lf 1564847) (lf 1564847)) (lf 1135039063399366828) (lf 3359055)) (node (node (lf 1269903) (lf 9298086860234290741312) (lf 1269903) (lf 1269903)) (node (lf 102158438020455122562727954) (lf 14764703752) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8121147507) (lf 1597475))) (node (node (node (lf 4630683653) (lf 1135024766928781398) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 9396019212) (lf 130303739125925) (lf 130303739125925)) (node (lf 12839492374438441861204) (lf 134152364916786) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2105535)) (node (node (lf 1224988445433233416) (lf 123155503644696) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120639543) (lf 122606955561002) (lf 8120639543) (lf 8120639543)) (lf 7852564549) (lf 3490079)) (node (node (lf 828750302635278484) (lf 8265006131814288850990) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1459221260487139394) (lf 122610311200838) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16040714415) (lf 3318163)) (node (node (lf 4362346513) (lf 131955623329876) (lf 4362346513) (lf 4362346513)) (node (lf 46734814781461) (lf 9396092940) (lf 46734814781461) (lf 46734814781461)) (lf 70926621122665) (lf 963877532842246168))) (node (node (node (lf 9739988966106397196292) (lf 9297933711458680799248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 81370236354580) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826911) (lf 14093713490) (lf 1826911) (lf 1826911)) (lf 8658034785)) (node (node (lf 14161240211) (lf 100066027552796) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 14764728412) (lf 1531963) (lf 1531963)) (lf 1925227) (lf 3309875)) (node (node (lf 51129505521677) (lf 7822284278442500816950) (lf 51129505521677) (lf 51129505521677)) (node (lf 12175328513094792527882) (lf 1004423677276291154) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986896979) (lf 3211631)) (node (node (lf 1368227) (lf 8265096221399022469198) (lf 1368227) (lf 1368227)) (node (lf 65426780905495) (lf 134150351650836) (lf 65426780905495) (lf 65426780905495)) (lf 8389615707) (lf 1116999920441557020))) (node (node (node (lf 15944059559947) (lf 8264843990133075312664) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443138213) (lf 11006369828) (lf 16443138213) (lf 16443138213)) (node (lf 1843421) (lf 134148204068932) (lf 1843421) (lf 1843421)) (lf 3187075)) (node (node (lf 10537345173) (lf 136349911810076) (lf 10537345173) (lf 10537345173)) (node (lf 1581213) (lf 990889780932476978) (lf 1581213) (lf 1581213)) (lf 1941613) (lf 3522881)) (node (node (lf 270363) (lf 123157785346106) (lf 270363) (lf 270363)) (node (lf 1843407) (lf 801717702841434120) (lf 1843407) (lf 1843407)) (lf 66528306045013) (lf 3506553)) (node (node (lf 1035927981061849222) (lf 105013292728328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1745049) (lf 101166076067876) (lf 1745049) (lf 1745049)) (lf 68727329366109) (lf 927848737836482614)))) (node (node (node (node (lf 1597579) (lf 14631329882) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 115455096930312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9224371956382669815962) (lf 101166478721066) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056863)) (node (node (lf 5301723147) (lf 8855274908481676066840) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 105014367158308) (lf 135801968418983) (lf 135801968418983)) (lf 1925283) (lf 3293461)) (node (node (lf 14429905047) (lf 116559775957036) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 122609640030276) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7584211023) (lf 3277139)) (node (node (lf 1564823) (lf 8265105220901695832128) (lf 1564823) (lf 1564823)) (node (lf 133604958691475) (lf 101159633616904) (lf 133604958691475) (lf 133604958691475)) (lf 7986667575) (lf 878301992559493136))) (node (node (node (lf 11074183301) (lf 1080987068958376032) (lf 11074183301) (lf 11074183301)) (node (lf 15906218149) (lf 76972189859852) (lf 15906218149) (lf 15906218149)) (node (lf 123709890977949) (lf 115461069619256) (lf 123709890977949) (lf 123709890977949)) (lf 2056383)) (node (node (lf 9731956877) (lf 9150512885654113337368) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023577) (lf 1062972119015325738) (lf 66524816023577) (lf 66524816023577)) (lf 15906676901) (lf 3227941)) (node (node (lf 6107389979) (lf 123156980039726) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 129757338239046) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13577380161132323242088) (lf 3473761)) (node (node (lf 10805813393) (lf 123159664394326) (lf 10805813393) (lf 10805813393)) (node (lf 64327672045589) (lf 90169885884436) (lf 64327672045589) (lf 64327672045589)) (lf 113643749955258445950943288) (lf 1116999920173121560))) (node (node (node (lf 2885804043) (lf 8265006115321614434320) (lf 2885804043) (lf 2885804043)) (node (lf 11289920813158002606098) (lf 909808494965243924) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778319) (lf 134155183489116) (lf 778319) (lf 778319)) (lf 8657838145)) (node (node (lf 15944596496403) (lf 102265050841116) (lf 15944596496403) (lf 15944596496403)) (node (lf 12550758555) (lf 15839256684) (lf 12550758555) (lf 12550758555)) (lf 7449960523) (lf 3522871)) (node (node (lf 10478164982626875817996) (lf 117659958689846) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1053955576127045770) (lf 1099000918718709842) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16443662547) (lf 3457393)) (node (node (lf 10773348923200854310916) (lf 8855446078252865290324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12618104422856248573974) (lf 945837291111743508) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980599019) (lf 13087637548))) (node (node (node (lf 9887652997285959254020) (lf 6862963498122637312024) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2007225) (lf 1004400584444756004) (lf 2007225) (lf 2007225)) (node (lf 876645) (lf 9003002015344788996178) (lf 876645) (lf 876645)) (lf 3285391)) (node (node (lf 14295474325) (lf 9298122869240100470812) (lf 14295474325) (lf 14295474325)) (node (lf 1417373) (lf 1099000916571226162) (lf 1417373) (lf 1417373)) (lf 13429734148749317144620) (lf 3227973)) (node (node (lf 221207) (lf 9150593969139103825978) (lf 221207) (lf 221207)) (node (lf 1974497) (lf 9932275720) (lf 1974497) (lf 1974497)) (lf 13724936101522781798484) (lf 3375485)) (node (node (lf 7046750245) (lf 90166329114632) (lf 7046750245) (lf 7046750245)) (node (lf 2039961) (lf 120957285662756) (lf 2039961) (lf 2039961)) (lf 14020102025499227553884) (lf 1116999922186387510))))))
set_option maxRecDepth 524288 in
private def p20056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac63a186b08e331d0c38c46eb8e861cba34bc7430d2d1aae3a186aa80131bac00446c38dd61b0a347c6eb0d1d1a1e37586868d031cdc340468d8e6e1a323afc7610ebd1c963ba87248eb31e0c3c0472d8f061cb2371c7830dc51b2e3c186ca8e931e2c3a446838f161a0a395c78b0e551c863c587208e2f1e2c38b46e18f161b8236cc78b0db11d5e3ac87688e6b1d6439a47338eda1cca38ac76d0e291a2e3b6868a8a531df429446b98ef61ae233ac77b0ce91c6e3bd871a8c5b1e34316474d8f2218b23a5c78f0c591d263c4862c8a531d5c29444878e96121a3a3c749090d1ae63a384868d6f1d3424341898d6e062235ac6b903111a0e35a818880131a0c00446818d02002233ec67d001119ee33d80088ceb19d400442d986160b6216dc30b05b50b7618582dc8817116c205440988b610221ecc45d07b10f7622e83dc87b711741ed43df88ba0f7a1b7c45f06dd0d56197835486b30cbc1ac4353865e0d4a1cbc331072d34f622c847088db1164236446f88b211ba652c46319490c9e0dd8d3c839307241934d1b866a346a239c1b908e533ae32f8c8099c30ccc67045698ad233aa669c33319a532ce1958cb2997b12d465e4cdb8666336a653c317194d322e2228c8a84a70c5c129437588ce0dd210dc1d90435087e0ec821e843b076410e441788c6105a1b1c33306c50d76199835c86b70ccc1ad42a5862a0a92154c31505510aae18a82aa87470cd41d142e386260b8a0fbc1d703ed07ce0eb81f283f3075c0fc422183b208821d5c33507550e9619a83a483e3075c0f843e588ca0f92151c31505450a9e18a82a684d3076c134422383b2088a1afc33306bd0d86199836087530cd41d4441f88c6107a20dc463083510662318418883b118c20e4241897e090268bc3351a2d342e0ec8d0a996b0c5465a46ad88b211c439d87830d5a0c2c09d8cad02be025403a80c29abb04a46adc73d0d4f1dd4353425583e207dc26582549ab310440d24d57885e34b26aac0370679354e0768cfb06791c9e3a187268db71dd436d4d51809a06926a7c5310a9d353602a8b8e9a9715f419e8d498e061daa6a3c0c712b5351634f876a994b052c6524d43815e02b4011433d86560cf26a0c013091e024a69fc497003207d269ec4590cbe11c206cc33501b134ee2188d2c9a730c5c0548ca69a6f04ec0ae4d35877231ba699c65708ba34ac1c4872b0e5a1e2c3c187390e4611c40bc83dc9a63195c2188d231a5f06bc3a2815d0d671be43594d2d8376347a695c13f0bb60e242044d29838604da23ac45908e9349e296852b0949349639e87738eea1dca691c459035e10c4238488f85820adc15e888e98e72fa463983b718fd256e195803701d633ec19e40d98ad2036244bc95b112d0e9e6288bd7076e316206cc0d9074d348647b84311399347e22c865f08e233441904241807a09040494d1d8316065409b495b85760ad44ad4897912e0abc4554d1b81a60ea268cc46508c2100268bc46308ca0e8a68ac4cd0996192212fc1d304bd344e0de81369a230cd41d34d0f85762042686c09b0499342e27980710441095e18b82569a13094c29ac5350a66129219cc32b067108560e8805b04290c9e33883269a0f12b419e4d05938a274c21289ca9a07193c2fe4d0180660cfe259833e8e071cdc381469f8e6e1a7a67fc2c10af933f619581591966332c67dc7050d431bac3504cf9891612342f54cf78a420c3c04d824a8ebb1e043c1875c99eb148427d854499e7194c18f447388b2196c2394cf1865612cc19d4cef896a13740e8805b197a084c36286ba83cb079433086488da71dec3694ced924a13ec4e74ceb81b20eaa674c02d0676015c342c6850df932061848c8099cf00b419d4ce58046323c13382a6846b08d4671c03d01253386034835c99bf1bb4366c78b0d99337639d85df8f061ab20f2c5df0bba1292049c1d503c9023e047800d012507d60eb81f499b701a41af4cd9862219ac165832699af0c441934cd58a42151a669c06906c1334637a87418e861d02667c30d055e320264fc03b193e008a666c0a9038e030a65fc487197e1402665c3c1018e03b2664c2bb056a255235ec6bd0d0b1df43424cc78cc61862662c5f70a01330e33b86fa9983185c2894cbf8e9e1dec3a34cbd839a00c411681de9977137411584fe99730cec2808cb78dfe1d463b687508cff19fc3b4857e996b16b408f82a68e271c4c3bd86fa996712dc01b83c1067d32c61dc80c901d932be25c81de995b06bc0c484710d6a1e2c39c469d8eb21a72655c10d0b3204ac2e28ca98d561d0c3bb4ca78a62095a652c5e1083532861998ca09947136c2804ca189e601c41af4c9f81a2033c0d24c9d862e095264dc4670a6e0dd264cc117058a04da387c7370e1d325e31685470f121e2c3ad47078ef61c4a33bc6770e0d1b163bd86c4992b04640d2471f8cfe1c7a384c4c9068d1b5633f86d48cf319e43844251862e0942649c2871791324605e86958e7e145e3b086948a27145c2458512991f047408d8022991b04540898022991717840a3841a99131b843c5877e86430c241904bab975608b46134c879752300c1158bf2990b08b45dd4c83903e0e2440e46378c6e18d45d2c04d009e06925becc8316fa009c0158ba496fb320c5be803116dd320e014802f006a2dc2640c1bb063d) (ReplayFast.packedGroup 6 0x13ec64f88789b87232c46484d5173234161038c00993f06bc66784fb0e7236fc44f49c7999a019c17a88ff85ca0884245823509d623fc356497f8622327c0fb81171b8525f6167866b19ad0a766668239199a019c14e82e50442122c275823512f3300c630820b173514fe21289c6853b0e0c29f829d12fe274247fcc030412318229fcccd00ce14fc17282f50dbf0884245823505821ab65c78c4304162fda29fc2f7053a19440da80a9199a019c6cf81e7041e0b0c35682e50a7d1ab60da86ac85b31cf439f87730ebe0b642e2453f91ae19442198d3d0e721b846d5895285b3189c29f429d85b20bdc14e46ad88ea375436f874485b30be40e3864b0cb6195c66b82cf070627ba14ec1b508d2071c0548ccd00ce367c127820f05f20c446ed8cd9058602bc66b86310c5e18d433782e505ea342c110848b093a08d464f829d054e32d41478105032a15b423a873d0ee627544bc82d90d5a108420e8d0485b30b6447f497992fa0b6616080d6853b06d412c829d034a04e423a87390dc20b644bc4d9f85ca0bd46cf4ddb999a019c05482e505ea367c6ecc2211baf124c0fb800b0121327e03381d9193d21fe6468dc290e321fc43888870dd304ec0d78ccf0bb21ba26eac2b90216166c14a4dd3976e08b46004dd1975e08b45fb4ced99da272a6dfc13b0bb236fa6b8c4d51ae1180627d86009b9f047c1f24dcd836a04aa06bc5990b81035606b80d50349341668282c11b9713546214dc5917a10cc43a495f821604344af4da18cae27b60da8da092ff13ec494490185ea371417c89ed05ca25fc2ec82f7120204ec17a892f041e0b741c186e113d21dfc27d864f1b7a17fa6e2c3111b8a21bc0e380a9193a09443198cd705ee372616182551b8f002c00a80909b8b0bdc05a808e9b870b3409b4dc1844e29e26bfc2111afd36060dd8d809b7f1b8416e469580f22ea205cc09d0356333c34a80b8815f02bc0f682569b3306e46cc80ba89e313c411046dd870a1abe36380b10a6e342c1ba46ab8d561b720b0c6af02c136f64e6843311ed32be2178cae9b7734f46afcd5f0bf9358e3288d629b730cd419984189b37061405d46a58d4a056a674c64f035613ec03c8ce89ac304442cf8cee995f13ec32884731ac21cfc3118cae8d671acc2fe4d6b842e3272390c19708391b1e0588d6a8d031a0436346d59b0a33aa33ec09d0171050e6cd833c82131c8439c8474820f0424083825f0daa19f20a0c1410286008a6dbc10b025536ce0958d9d9b3a02ea67bc52101361ce439f86cd0a2e1d7c67b8db301711d56280868f0ea936d6293836c8ac7158c3244db3845615126d8c653064114960d58525199d36be04d80b89b5b1cfc3af85170e721b3404d852119aa1dd410280ba9b5704ec2ec82dc9b5313ac10e4c9588ca32526d3c5ff1b4b1d643774da38e321d326d0c4751ab604aa6b0c65b1ac211ca6cfc25104ae14cc1104d9d8d4e1a4a6cdc6c30e09366634a84749b2f067409b4897863e35d40954783991e0aa20c0c433030116762f4841e830306bc03c84730f061cfc0c085170171021e28484a48107021c04180228a4b176409d830b086619440d784590e721cec37085df0eb20b7416d815d02be17fc2fe889700b613742aa80c709fe1d3c36286d30d72084c12f859d0a4a1d226cac1c30185364e08b82a69b2300ec0454d8f8642361405c47878eca1512357c6af0d4e04a2359c6b30f0d35fe09f85db05b935de086812a9ae7051c20e4783835e35fa3adcd770a89092e2ec87830a4208443ad86cd0dc235cc125461d829a17a420e454981ca05722a1c5490c3a150a6c6c1ad1b0d362e6c08d898dea1d0423a4d878cba0c826c2c6970de9360e0548c9c9b03197c1904d7f88e633740af4d7d815235b26bdc75f0a8d35e609d815e9903197c64047658dee1d92352c5df0d4935de6b784749aeb1aac37a4d7383020b72640c2bb1901102609e85d7071210226b8c51f0a8d35be3a087629adb14c464e4d6b8a6e32726b4c5270499359e5c88b9d07822dfa34cc0bb0d32151a38fc71f0e0135962eb84089ac734f46b0c5ff1abf1d6439d4d3388e61a5405d4d2b840a3002686c3110391342637a8741064d341e38186b699fb1d2439c4cf58d021ada679c1c519ad3246648847299df06243a64ce98172151434cc6990ec9339e25b8d4a99cb027405d4ccf8ca210cc69e4ccb876a2f22662cb75173608ac5c54cb98dce194421987411a7932be3af85448dd30b743748744995b2e6c2598b90912f17f425885fe8d5b06bc356488f862a33923c8c45919591e3e1958cb884ab075c12a478d8b3234ca3c5c3171a111e261958ce888e3195c23847838c9e33d23c0c4b119891df622d8d2a8ef700b46834775861e34323b6c88f112d1da61848cf2867f0cac19f4761845a33ba3a1c32b19cd1cde01b8cfc8e130cb43844035806a32ba397c65f199d1be601b8cca84970c3c125421383a2084a1a1c32d06850d261968348852b0c3414a424d861e09321abc32f06ad077e0e681de84c3074c130431f86120c7a18ec30906390c6e184831a86770cac19d433786560cda1cac33107290d161968344868f0cb41a3439186620e421ccc33107310e4e198839286db117c1b646b58df21ad237bc6f90ded1ba637c86e88dbf1be436f46998df21a620c4c7430311)) (q (ReplayFast.packedGroup 6 0x96a12ec3c51a21088e51189f315b6097418a831703e207cc6f18043002a124c1898a11141a282c140828313ee28b401b82228627288c189827b16010c4e18b831503e6124c0f880150086288c4f98adb04ba00b41b2822304f60a245884223850e074c2aa827b06260c5c1118b071566294c1e0823f067a2d3437d438f8cfe1c321b2c02d06560c4c18b831503e6124c0f880150446131424a80170086378c511825d0c7e06645778ae715620a0414181d1149e2bf41e0833d0df619dc1a3834906ca0f541af8af109c6018435c8675071e2bd468883ab07861072511cadb041a281250bc13b1a6127ce18a83171bb227ca500c4930a2927ce18a831703e21d1e0058092850b1c1419d425d84ba2c9425b828916d5097625684ab05122caa12dc25b04ba12bc2568a8484bb2c9425d8a9e84b72b6c555874704b60a1412e82090416283212ecaab04ba082c2e78a2c84bb27cc12e428595561d1c142825d04b61d1c4f9c039065607341898315062e082c0f881f31bc6377c00580150912124c50582230aaa28044f986bb0cee1ae42718a1693e70c4c18b82231402077c11282270a2a27cc1818090850b2aac3a3825b062a0c5c14283ad04ba00e419e87050d86077c105822503e612242498a2d0b261452142caab0e8e096c18a83170622082410581f31bc628345168489092a2844505828505aa16544fb81210c22031c51183bd12b5286e28683010a2127f665481288e8f2a143a386770df61d0c4fe4747950a1d1c5408a4914522a641de8a1a9453096c542874714520c5418b8a73154e12f45474a739502292454287470782286e18a831703e6286c24a812114e52a065428747153e28a45518a9915162a0410689fc95172a2c54f84c913fa011c1a483d5026611dc2004aa394520a2c55383bb154609f45404aa3862a0c442dd899d12cf0abc4b34a9389d2336a547c6111bd2165253ec4bd0c221652539c313062a256c06280c704d229f2514c3ad1bc6286c53e812101f6351c5244a1b862a0c443b682d515011d1e5458a9f062a0c5c2d889fd03e207cc6f1802d002a005c249849514fa1d1c1d6858f067a2a9c38085550eae15f23a3c313062e088c53981d3008e132419587430df619dc1a3834906ca0f541af8d11151e2a4c2718dc28e1f0f046a3425b84b62c94542825d8416284212dc25d15f2155456d825b1516082c59d8dbb0e8e286c26e8ddb1571096e56d825b1546082c514425b95b613242aa81d306560c4c18a83171bca27f4023802d03e207cc00a8493044629cc26e825b0d6e2a3c3878de106bd37962aa8313062a0c5c10581f103e61d1c00a849309ba088c5004af99bca378c57c4de59bca378e1898315062e37ac0f8425d86260c5418b825d1bc637946f38deb802e09a46f4c49503e5379e18a831703e1379653e820b1415378e5b5827315f1097612e8ada9bc30d941a3495380b601f212ec25d12a628445148dbb0072285c33b8ddd8df60cea3a3cdbb0656377c0e987470cf2285e18a831703e207cc02180150926285c50d835f06ca1c226ddc34b1bba36ea6efc4c9142d377631f83130c8e0c5418b82251bba124c27a81f9002a086a6eec313062e0894114821d1559254e4fe825d86260c5418b820b03e207cc5428a8b1546010c00a8493098a00b41118a7304b62a3c1af83650e1219dc37d874284b7137419581d306260c54030833b0df61ae433a825d04b6254a6edc313062e13cc03882229bb312240f94b4d89920cb45a64dd78d7e1d4427f4b4d8cee1ae438484e309ba0d941af8b4c9b93117c05181889b87156435c4dbf897636ea0a1c14303bd0d0e26483429b7700e40ef86c10e060cea669c40d19a536a6274850c9b3f12dc67f4d8f86260c5c6d446d78aaa031c6c7825f0dae1b4c34f876701d60afc2be4d8f85660ac46c74cff8aaa031c6cf825f0dae1b4c34f876719fe03aa6cfc2b5056e363e0758d450af9361602d807e9ad712cc3c74c9f88ee11524e3c067043525fe26480470691240e2aa857c92030c2c2ec874891ff197446ec1b71b1d159e0ec81d704a5158e2b385628bff17642ff48db8046350c6b548d1814636d2466c6310c82153a1efc599021a0f7a462c68506712276086865710ff06d409486a70e7a11d2438c14d0bd2106a36fc6511b751b2605280a7004519f66c2831e85b704ec2ec82da8c6f06e433e429d8b3e044414a4235842236aa0e4c1c7062202a466681c9193a09443198cd705ee0bd46e4415f8866057a117c10d0b320f720e4cccd0472072411a838305f233b40548ccd00ce367c18886368393333411c8ccd00ce072416688fe839302a466680671b3e08bc14e8235038e25f466680670622072417286df120108be11a80a9199a019c6cf82f9062208bc462863783920a7617b82e505863762117c235041e333403a8311053a0b0c0e4888505ee0b941178877113a36fc364429d815233340338d9f05ca088417b80671bad08d614e8151046a0b0c6ed429d846a0b340e3897d053a0bdc43a4235938e33340ec8067038e02a46cf8cd705ea0b941108493093a25f41c1848b046a0bdc31a864b053a093c107807505f21ab4438897f001602bc31b887f0272037446681af02b6337423a48cd91b6233427d8907056e2372466c8d1056e233246dc903056e236a438c8711b86) (ReplayFast.packedGroup 6 0x32fc34586fb1b0a10d4680428189ba0744254828106560d041e78b57076a154c6838d008503137411581d109522c7c55382811645085656e84a906c636941468215156e2c7c5538b23165a074411584dd05030cc42fb8553197d08561b1834b042a2b042dd8281156908561a3834d09ba08ac02d80330952118422b846308ce1e3c197833b0bea17c42cb86fb0e0a1bfc362868f0ea208541098d8512a613fc185842d0866026c29e89db1b4636d21a6c28d16cd0d1e11580331b4a0d045ab8553065d0d0619583bb0d0a32dc680432f89ba0744254832b06761bec37f86b90ea2134427f430595ba0c142568b28860b2b740258a6f1a622d741b18abf068e118c233835b09ae2ca40198ddd03a20d02018c04b15ba0c140188a6f068e0cbc6988b5c868f132459f432f865e12bc0e6846308ce0d0426b835a865f0d8c19786bb1bc50d0619886b90ab2154c57d827916d900c61a384dd00b6012c1b18305065e00c456e84af03ba073403a82451a622b5456684c906621194231846712462474490838d06820e2c67a434989ba1ae42ac855315da09e4596434780960d8c557432f845a089c55f430595de012a136c46108c61c1437f868f04d9012e1828a4d164a012a182c04b079a2932136c75100fe14040a885ed089d02860b8846108c60f44050415789d60882087c3c90749032e0dd865f1a120c7a025cadd060a09b45308a5d14e229a452c83bb095600cc19e86fb0e0e017403a8193033605d4025835909c2137c242848306aa18fc33b832f06d2043c0658349008e27ea065c3bb095600cc19e86fb0682032c33a410f94e229a452c83bb08c60e1c1e989b28197043c1dd84ab00660cf438087350eae27c4232845708c6299419a856914a2032c0ab85990af9055e1ee87290e4a1ad43a5815708d610e2025c63f077612ac019833d0e021d5c37d8677065e27c4232845708c610142038a65066a15a452881d30aaa240c2d985b70d72137c1a6874d0e4e23ec1ec83dd00960d1a47dc46108ca119c4ec842711f518fe2648a5c84db2b641828add1b4a2b2c19584ad006609b431f8b4516a60ebc2a9833d0df6287435c81cd03a62a4413a8af2943b1324598463f95ba12b46d28ad500660ebc31f8713067909b656e8da504da28846d2820b041a2a5c1408b0a84db2b741368a1d0416083454882811611283e1fb88b6913b0e341a0867484db2b641828acb00662b7425683af067a1bec38d8de104da2bfc13a8aa9041628ba136c48315b22b2c1d7803315ba12b419e86fb0e3610141c887010eae09b42be85bb113a04cc1058a0e913b16ec23084631386227445a4a83813a3662136cad915960ebc241803315ba12b419e86fb0e36352c56e85bb1bc22ba453f826d15052ba613a828115d12a9e2648b1691fb02d429d8384879f132459b430595ba0f3c47e830515b113163838ddc860b2c7402e8af90c7a0c142568033154e2d4419d87050dfe1a3c2628b5d097a376c03f828d152e089c6ec8aba9bb71184231842b1bc92d4657c8ddf1bce2d72553c3af154d0c1657c863d08c2118c58f8405154e270c2178431139223c430983051652248c146822d15110a16019807f0d1e0a125a4cd6f0a892c7657c8b4516922c741d78ddb16a2379e2308463136626d421286131375376e57c8b4516922c741d7846108c6376c4d989b5123e109421389bb060a23b2262c7150d16131247ecaf900ea064c0cd846314d229840ba8a65080a379c47e83af14b1379e5308a6915f22994202863d154e11842318de58862270a6f1c4af0062077a1e7c3cf149937862028a289bbf00cc19e86fb0e0a1bfc383868f098b1d442624ddb845a0a3454844c580ba136c31f8359098a08b41468a96898b01742624dd98c262a8a5b5c55316d632c26e7c1b50cae34f46e4cd250b89370e2aa857e9abb04340da86511aba34f2655c2c1195536ee389833e9b4b0f1c1d24d7b8916088233fc67f0e0128062448a009a8f12dc4ad4d45880a0ebc4d94af18bda2bc2342c22b0d0934c6232846308ce0d741ad801b09360eaa540ca810e090d8e231846700e213cc1b140a18c2a113a04fc09f014219d268bc7730b892bd6232846315e9328e0758b6b9a8a15fa5a6c27f0c312cee45a842710e92cae21288bc9383119423189bd084a2702592c46308c205c42264b11960e34f2580cb01063d2c1e6b785468cf71a2c33d4b019af61bca57ecda50bf90e96232846307492be62af8d16874b034c1d24af5866a15a2578c171089d2bbe231846715cf13a41ad4ab98486023a346c4b30d192ace0e282d319ad2ac622c842f0aea11c469285c084bb035412e463f80ba18fa553c38708422a9a555c5e1082d2a9e20b840513652a8e275823b0a292a7e274835e86c313cc1b04a998896051c22a4a8f80ba136c1ab4a8b8992011c1a3421589ba08ac10a4a85852e07da540c6a101d529ce2d68dce94a700c40158b78949f006c0484a49949229e2506c6591419292611181ff15b528b600d808c945303345144143897600e40a14a298ab20e5a508cdc90e9928362e0831f14171bdc3bc49f78cb20c7a4f9c48b0f03126c2ca4753802a0232386c00f0036022a346c33d196e13fa342c4dd0f0118fe2028358898b01fc2168ca286cb1d4c34689528627157c688425b8d0a0cf2111caab0446))) (q (q (ReplayFast.packedGroup 6 0x1efe67e8cf4803b004400e80908f5b1eb43df4d8b97ca0ed45f04349827a109c1a44d558cba0c7a4b4c59912d1342628c8d550de61d7c2a289d099972edc2dd8bba8f5b342415f87ac95e32bc420045458cba15125e7cccb179d362655b8d6f9ade150a578caf108991d6e32d875a9b0b2d242374d818376197c6c54d5b8c6619046acc58b0ba5324632e85410eca361a5a9c13719222d4a6aac8771b02361c4f44d5192ee084449f48fd883a0eaa43bccfd036606b443b47ff9b7a34844f347bf8ffe1efa1cec39d08a91fce2cc87f289db195c47e834686e313b41b8835a9a9715d421786de9a630fa44c24549886a152240bc659102d34be50580d6909706cc0d4884a95d306e45744b5d8cae2d7268fc0f71a25345e176897287c70f8c6ac4af18c7619045784d098f5a0acc3d548178c9a26923ffc81705621ffa682c427130d34066de89d481a7034c08149a18cae19644d04a518cb2294267ec1bb035e06d443949f1831a27c266ec48919b933d645381a911c507660ec81d504893376245853892d3166c4b44ccf89da0d7a654c45107a5324632386451917019403181a496db13bc10f4b6b80de06925a2cc8d168a008a592c59916492d9e178821c96bf00ec0488abf8036040a27ec3cb078613f23f9ccfd08e91e46213813d0f21057e2198abf02bd058603c81608f5b1eb415c87f296bb2ba42cc8dc88d571aac14e4b5783d20a72355c6ab1b992d4e07c809096a3184428a4b4581e604da2e3c2c50b8d2d060dc8474967f06b43b48a0b16392cde24a849b0a71057607281b3086a1da437886f50d4e1ac40ae4b318216166c4fe411d854e0a9408e81f4965b0b3c4a94b2989ca143a0edc1d703b60a922e1cd250b8505760ae8128964b24042ec8b238efe17f258fc4e50a212c7632685750b812c5e21880e508de356c0934b098026007c048461b8076040a2e3c2651b250e861d0844c8b87171c30d85c295ff051c0ba4afb8bb215d42fe40b38166069257cc1af10952bce217892a95e3107c0ca83e4912f043444b4aef857e1da2576c2cf125119ee2228d7280ff19ec03f49fd93fa1702574c65708e92b361668cf2959704441ee4ac79a5e34f2560c2cb0ba52afe66e8d3c957b107420b81491a212aee32d8474956f196c23646a583521a940944a1781ca285a0bcc1790b812ad62cd82b90b892ace0958ca90b8105fe2c884c282bb05fc0ae4ab18782050a557c03b0edd2aa60fb88fa954f0b044544a9d809e07da44bc1b3112d2a5e034808c952326dc27d89ba951313ec4c74a858866032a53fc14d05c529760278a5c945302b45144a75933628744ef4a718b36042c6774a6f8cae06d423a4a6982da023a532c10b13d929862eb874894bb0a640fb476f80ca058c0484767813e1d9a0bcc76f0ef21b6437b829502f20c7a529c2df0441294618f8d170de128a60338250943b06ec4de4485890a27c60ce80c2937b197c6c48cea92a7071c66b4161835205824a6c173011d121624584890c8e062c0618485015214e247ecd2508e923ee054825091b7093c29c418b8316065c061488f806e0f042aa8ce684c3155406382608f6f122c24487b690df06fc0614843818e097a3dbc24f03ea005410f47b5891a122414b8a85002e09a23c7c3b916d50976025825c8acf159c46d477b8942223a26fc1b709bd1d3e3268ab08e97374c63046018c9e18020afc1af02bd11ae0d7846a8e5312b46aa468f80660cf2345c1b71b5d1a160dc8d1e881310ac204447188b211c2087c4bb021d084e11582128c7f19bc66b45f58072294a2f8c1ad1b6116de0d78cce8b670cac68041cd86561dea01ac1cd0069165e2318c8a8af312b43a1421380b6137410941698036003c0608169011515a60a3841a89fb190431d856b1a4d13861068d0489bf0c6c66f877489a306fc05381a4890f34540fb81151aa1121623380ab0349120e0d9812888d7109c69e43d98f6a1edc25243d1835a06dc0d98842879f253404d886e874b019c11043638c6618ec30c434d8cd62aca1a4c1af02b90d1e32b80d6868312ac67f425f8aaa097a084c657036a0424117433188ca118c21389bc865f11944774305851229ec104827f158d0a06181808e84db00dc19e86fb0da6031c12f8dd512b5085624d848d0a29043e01c833a814306e4648407b880a2c22025c3c515f100c60258aef149a0c14018804b00f62b741b18a7501422a7454484dd0456016c254832b00660d045548da5152e0ebc68086fb0e0a1bfc38d868f0ea209e403f850114fe10b451440a186c629d41368a8880f72b74182804b042a043c1b1807b050202841368aba81430d8c2a980a104da2b02140c10f163e154c0508b2c80f7043c254836308c2118c2338281156e2a9c58f81d100b608ac26e83cd06620d24344874f0896113450a85ed02a2009c27e88fd00f50a061b1826d05020f342d88d1902662ad42dd834684db00cc25483cd06761374115805b006609b2140c4a9079a0a040508ac08503043c55d832b08c2118c1da8d010e021d5c5788578842b2b742548363042a0a0455e8ab70656369455d83af1a021c043ab834d0aa60cba1a6c363068f0a34560432f8bee15e2140cacb15ba3694140834709520d34197828d16be156413a8afe868f2b74264828d16810cbe019832b09ba08ac0e884870d72) (ReplayFast.packedGroup 6 0x196418f86f10d4e1c943b98483045e0ee42e049a18cd6254a4bcc65b168125be330861892c719545a0873d0e7e1dcc3af85bd12b3189c2a34955857e33aa46dc1e9052923466208c450bee311a44ec1b706411c6629388d10e320932449c429071231fa425c117026d1e0625e87810a1d205e3228c4b18be0f045e847b78912124c28747b5885215d4639478d89ce143a3c3c63b0c5e153a3b2c42108e11c6638c86d0860b0c1456e40ef8cba1e1c18e40e981de000c07447618cb606bc58847558cb619444d444ef88461e32030c4ef00c11d4632b88168e9706c442547338caa26822e3c5a90b8d19ee2f0867a865b0cb444e41078216041a37fc7330dfe2632399c2af057a258a37fc2b712a91b5e67a8aba8d831b5c360898c8daf0af416088a28d830aec45d44e3990e138c5d5822717711af621b86878e661bfa1d3cdb5179e0e9a323c4bf012519163228bd707762f22322c3bf077a3142004c3830011164615e88c28b0f06b40d345458cb62d2455b441b8152030a132c2650836082c0fe8c1c8a73132c0f9450192b20ad445444858cb63612004c3010011069e2428d5480c3132c46d401d85760abc6968892801300741378287034e018417c80090bda02d432089f11ab634a4153876d178e310c5d78b8f005e12a41028c130a021b020d3c061034e1514143826f05f2002432089f11ab634a4153876d18891406127875080c309ec00ec37b034e00242f680b50a8a161c3a8801d16ea2e446568645171500762718061099614e426b801d175216445fc401d8bea007428081de8b0f161c12783e28b0f091c0d380090bda161a322c0330ea9161e271858717e62ea45c18bf909ba16460138d6a8b0f161c5ba87611715161e1058bb70ec23092271c74b190e082c2714545834e25e2271caf1045608b45c044d19b0e12163b28544834f0dec1c08b1f097e069c6ad83ff07da0fd4163848507c5129e6528a9e890b12fc2c8848d09120024323863b0c8a29740fb818b0016005400b84d105e22a7c68881030f6a107c22686871729069e1bd8381034d09965c48b8503fe2e8a0d3cb1f19ba072425f8009090a069c0df81c3074a09f416a8b1f097e16442538b7d09c60eb435e8b7517062e445cc833d0e0a1b0c6f182270b0e099235ec687052e0182343c6170d0e082c5db8c63189a2f4c619873718b51a1e5d48bf917ea2efc602873717fd161e3db8b8a89c70ab427b82f10a3225bc4de8d0916ce272a20dcc0d040a2fba1eacc8d1a510f2625b8c0e87432f645ee83b517b50dc61038b8680130e0c1808008868303241db895a854b050c5c8402b8056015c35e81de84cb01846d28b9884bb32440bfc17f041a08041038bf082ff05fc5f68205180d05fe10581fd1835002613286150011007625784b5097631d2004c00904ca162c2c9858702fe338c323863b0c822d3418182f904e60a2c584801d1b8e14d405f80c106820a946d1876d07de347412e841b06e22dca1a0c4cb03e909960048ce302fe0c0c319863b0c322c2400e8dc707c618ec32084cb03ea07dc29985370a6a336c13285c70ad60f0c1e4828f058e0e041d0417f80122c7a069c3c701a500261808008823f047c1e083b718d5047e63483b918cd002632086330b2205fc004827b0ba609bc143803d06060be424584a7091217b405a837b01820e046e380910a722aa45148a9d023e0f541d6834109c62e645ce8b7f171a2e3c2dd80370dae2632271c02d067a1c043ab8b5309c62f4c5eb85bb0b01138e016833d0e0a1a1c09184e296a7311c6e18c2a868331345c88c51192630e41a08c2c91f7304c3b7cb8f040a310a0bfc00902fd1c461148bc289c7015c003895a879300ec1e480d280130c0c00443e380c22e646d28b8280c301846958bea80c3082c0fe8c16801309046d883810182293c00483e300c2138613e83a58d5a08262708b9904122e0a030c48b0a6e336c1208617075a1644246848b094e18ec1e982f107560e94201841d0ede0094271871104162e445c9806117151c465f98bf900c22ff2271cc4d184a314c030c33d09c6018437d870706b10f8e6e3848b09120f540fb88fb05e20e921eacb5318ae1002004cdc70b2209046d883810182122c29b8cdb01520be42538489016a191c32283d507de0fb41f38b5f07c60bc41d288fb03ee047c0d2876f004a00245cb8b9917062e745bf8209077e3512004cdc917fe2fcc6008bfb177e2fe45fe81d1065a011c4bf83bd00c21e2438888ed01be00226e4c20b040e31345e98c5b077a35164b78a1d13692e565cb8b91172635145ca4db5874e0ee41e08c489b630dec66e4a4f801e293a5b9cb731b4a2e0c1028bea9b4b082c0ff8b869b47304c5c781fd17ed32465c38b8303f62e3a554c6410912122c66e817f05e209ec13783a5054e2aa262bc2c71ab52d4e5a982c5022e34a25b9cc53189a316c6a28c5696e3196c5884b6789aa32425a9c133025a03dc5a94af196e608a45b8475189de2d9a1a0c02906811b0660f8755175d1afe01b83c119cd140636086bf0e061d440878501045230823aac4dd0456016c3aa807c87c7113420086470c8a030466d83e315e10e8620083a115e121de610822917f11efe43b87be969b18ec3198b4c99eb196c5834b31884e26ca50bc2b9166125be4c4898d1146260c4708a1712dd)) (q (ReplayFast.packedGroup 6 0x1dcc2e285c10e721cac392874108b2060c1b681cd0256061c086834e86db06d43288d3d0e7211640948d5d030e0d3e5308830830708bc41885d71aca060c3a641cd805215bc39e87250e820ca419980c919621a6c34e86770e361c041cb8395039a175c1ef874d008e2a2c58c834f0ce90d460da8651075a0ca419a879515de1f440868dcd0252037401483d3084234f439e87390e4a1dcc38b83df045e155c2e085c50992011c064857319621a6c33b871b0d7219d4384839706a2027c291836c8efb1df415c8cdd0f591df60da8651066a1ee41e984211a7a1cf43b9877d18361fd23dcc0dd01fe04a408587c68efb194436d87f50efa2ad22abc5570ade17023bec2051ba904e609c88288dbf195c19a85c1068e0c9e2cd87d8827315b43be83cb027202e419387cb06660cd454284330dbe0afc2ea85d7082e1ee2193c333066a1f5c21986df0baa175c20b883a82731df41e5856d08d20ccc19a8139082e1f4c40287b119fa0c9c39d87450eb21bdc6b4876919ee0afc3dc48058ada201209cc56d08d2175409c8db90fa61b7a577c3350b32166c64941398c76175431c865108b20ccc19a8139032a065c1f2837515de10cc3d387d70f8a1f443e681b5061e04342cc8a1095df17542b686de9423149c508480586660cd436f85d50bb2175c20b82e510091df62b683cb190e1df4577832710212bbe64386510e761d143ac86f71ab606d44088aef1ad333dc41d4d5b990e1ee46a2c5d70bf91df6212881e8dbf1df436f81b50f4d02ae05583749a5f0c2418780b90fdd34ae41c814d100d347641680b10fdd210604e809b108134260108019003e004c3d74cf78bae194c2fe4a8f83361922389c713151d33d605c87f08733117422d839882bf19440af497f92fe1bea65bc5210a3e21063f580b1103113fe259822b09fe32dc3a147d9900229cc41b459d86660cd42ce47d38fa621043ec443d887a2aaa05cc0b903921ec60108019003e004c3d846998caa1a62674c4fb0eb51a6604e851f09aa1a6266ec2f70f8d1f0e17a87c290230bdc4084cd9853607da656c64104a532ae0a88450994f0be44084ca58ff629cc4194c9b94e61fd2648c27b09c511b632b846c81731e8440882f701722042420cc911081324e3e38a730fa13246213883c9913195426a8b4895570ccc19a8aaa8a4b176461242e78a3e1d6a05cc0b110321f2c05c88250a3e027417a87df19d2322205cc79701622064194853b06fe208c05c822505ce200c17e8525105102e63ef80790172322617c88288fa71f4c216843310711f4e3ea84250fa520be6448435086620ba644c7cf085e1f5229bc0ff07a510fe21f8c86817706e405d85170e7e25e2058c537066602c41ba4c87828e36e263ac0b1193531ae1318bec98d30b2c2d382a7031a3362591c489092a2faa204c5d7081219342ba872b16452bfe0de8afe98cf10d44794c5785820af445644158c921054629460b8c1618143244c538ac20ea2614c427158d309621981af1ac5103e20785ea983b139427386489837042c15c8dcc8167322c0594c0f8a6a12942758c9c981b1034227455f8abe0ea23aec5830b12129210ec4eb04390cde01b833a84af12cc19b421d82ae087403582568bf3198c6a745418bf21d742a04c0798ca2eec1158c2890970714425437380da0dcc1ae41eb856236da0e7c3bb0d1d05ee36981cf0aaa031c35c867503d6097a05ec4bd0a2102de05b817b0179256632a86f10de61dcc3af89590b892fee186810b0d6923fe04e88fe97e7080410285c497e3071c4be4b6b9ade11ca583c21b00d62daa0fec2bd19d507ee0fd81fd171d0dc61b88c12901b196c58389788743196c67b8978823f047c1d047b19022203401147af8f621ebc0114aa7871208ba1dcc1b30771143624f84910a29076628681d8879312b41e449a7857a2a9a463c8c70576269a286c49f092214325f7c91712520afc4414bed8b4e0a9a5f5cd270a9d2f7647689bb086626d21cbc553072d2f6e337854e8efb10cc0d786de8e5b25e46688d548e4710a43be414b8e5a1c8a0a4c14b02912f6622f84591361282e5ad83b7164d16fe50585be8d6710d43598548829305240114bcf9b4e0c7a2cec5e1083d05360a6859c8bcb17942f384a48e3f12dc38f4bb988b226d255fc00d157d2e2622d845913852bae1388aea8003117c22d8000898b00cc2628b889757124c2884b7397162dcc21b4ba588be117422c83f313b10d56380833680031c2c33b87150df60d54000833a9713117c22d8b8897470eec21bc45b08b210da38fc3b5067a1c7c22d845d0aa60e4221bc5f7086d2e5633b83449717117c22d84db06a50d0e22f845d06852e2602e8354970b00dc1db83390e3e2e0622d845d01920e4a5b9c7070e6125fe33b897e96cf011c1a24b5389b60d6238cc4330d09028e0518718969b0c542d38648810f14140434b4983620154655436180e20d825a0c5a50ba528b60078a2c83f32e940fc44f185c213c2056c015015a07dc65345618aca15843244b1184862532584ca9f194202b464e4af199120b722aec64d0bb236ac64485fc8ab715742ad8648956f06dc554c6591a5e0c7a54ec0a31ad11dd629381e90ee9168e2d185a1094926f615d89bc8cfb06dc33e4a29836e015433ec67d017526f602a8dcd1aea33aa1dcc10d0b32) (q (ReplayFast.packedGroup 6 0x53440d844d01ca10c45f28be108020ed45398a170fe904e60c38822808f061c0a580ab0092008400c801f00260ccc19a880310460ae43d7814d071a0fbc0bb80470f4202c43e5844d01162ef403c8138808f011c058c0ab10060bcc0a540478032004c010801f0f5e02d441383ef103a16640bb8049030e208c15c838d0cae0cd419980ab100605343e5844d016231e46378ba10e7a011c3c48773096e12b42de418787d2061c0bbc04902ee206a0c3c14b0156200c0c382f30f95061e23b804910360ae421581510042006400f8013066a0ff43d7810301ca2f920a5c82902960f7c21482b882970ca4250848f009216541ef88270aea061c1a4814b04220c9c1b3864d08be0cd42fe877f071e1d221a4c47716c90c9e23b8c7a830f0f7c41385750c9a061c108845f01560ccc19a88071a5e0d240a688390bae17f43c2877f0ee60db458e85270fde0af405c4187864e061c194c5d70571061e413832707be10bc2368657030e357a193c187104e0f7c19a8333015620240a6883d084611b439e87730dbe0ab4392832708d2128424780490b2a0ca44008a73106e0e2463f83dd089e10040828d1e86530acc17287b0830f209c0c383de84230f7c41381870892208c4148211057302ac19983351006053440f4211904e0f7c217846d0e761d6432b8d4482ef05dc64141878aea20a20bbc0ab06660cd40a6880282970ccc23b8c7c827302ac17883010fb902ae41381870942123c024838b0b2a0cd40a580ab087e206c40f8575027229cc40e8477112504e6024881b030e052c0558827087e207c3fa859b027220741f584290c9a342415c8b1d0ee21d6457d40ab81561f2a0a5c3290156209c0c387d500921f3c2ba882f0c9a17640a58d4b0bfa05dc578414b8156209c0c387d500921f3c0a580b90f8a1ec410887c28653012441381871036208c408814b8bb206ec6a541398652052c39140ab82a21284247804907161654413802100260cd409c80ab08a6061c2ec881f10360e5c3da840902060fac40e4187871620a2055c38b015617644144139905210d440d40ab82720ccc19a8187015618e423b8416830f0ccc19a862f08f2105a055c13907160c2c413804906660cd42358db9083e108431d8471015620a440d88190c9a15d422f855d0bfa083c3ac8d830fd6149c21e862d14e6061a238c13b00920e2c41380210032007c009882910361e84326857503561acc1fe87ae88d71284247804907161654413846b1052206c21a857518bd11ae19a819507ca066423184210826192428c843d8716209c024882910362074326857508ba2c9209cc38b009204e42ea843c872f209c0248396887b01241c58827072f208c40d81af1a9620a21c5c38b066a165c00f8013072e0c040484397872e0e2c0c5859c872f11ac19a838b0b2e1e6c21e87d50372209c32b8aab084234f43a286f70cae0e5a235c38b087a209c1ef88230f42195c69187450dee0e5e17c889d0f610e2e40f85db07160c2c413804910360dfc22d80210032007c0098825072e0ff41f487270f5e2a9c40e444986ee20621efc04910350e5e32a8335196e1d341c7c5990b36326c40e438b903e208c6538049071a209c19a881b09de2074539838b0fe90e36211881a87170acc065432987122b2a0c3c59b0fe904e61998335083e2a6420b40498092209a094c2ad19ad01261f3881d07ee0122055c333015501260248d088163195c23540498272012429b881e809304e402486a70de20ca4058865903660c7a024c0490272164c0868335065202c424180dd07a6111c41140b1994e04e2024c1390b2604342cc85ed075a0cd432b81b50092061c194812b025203741e9842108e21cf439c87450e4a1dcc36686f7045e0f7c2e085c50716011c1c7838309aa2fcc6758a9d19e901262248139036a195c086845d0092037453780b1027a30a2024c1b50b26043422e833507a61084238804901631ce43cd838d072e1a0c04e809b0f9a02c43e24397827e0bc43e4438d86120c3c05c87c4809306d42c9833507a61084238873d0e4a08bc1c6838b0cae0434024879106120c2c18780b90f620b943f24049836a164c19a83d3084211c439e872507be17b4420879300920ca615f8ca6809301240da810d0b320eb4194839709da2d7407184ab071e1d9c2bf438f89560e3c384453788822aaa291c66712a5112609c8449066a164c29b43a18a42147c3d480b10f650e5e19a8657036a27f4094856d0d4e0f4c39e8764864f0cd42cc8326872b06e41d0436d86660cd43a489010bae34aa1a8c10d0905089e60f8bf7044e2eba09cc3f702710d2619a85990b36329211ac7b3021a20aa09cc13907e6208a0e6c09d013634720c1c27b048904e66848829030610cc32881af1a7a1ce4370813906660cd40e6834901721ec43f5881f029a200c11a834f85ea1f7a1a4ca85057e209a0e6c15108d20cd420181cd01ba32a20e6c4330ca206bc69e873b0bbe0d220c1c0210032007c00987af104e060c0c3c6a70e7a29ba0c1c82902720eb419a877d14e60b041a880ff07a6108422181830b3220720c1c33514e61e5c32881b51a7a1cf43b985c10ae615bc2e287250652060c0c38dcd02520734117881c839b00a426380c919621a6c33b871b0d720e542918a8b07bd061e086881c830719440da8d3d0e7a) (ReplayFast.packedGroup 6 0x4a40a8848307ee04a402580dd08c2118c19789c3139622dc09e81a9066226246c686f50d6200c40ad43318252054417c842c865f04a40a8804b01ba18d40c984630662109c0d789c5116a196c1978abb055a1d1437b8d8d19ae261a094c04b0252129407f842988c2118c24b89c3139e10a44da44a5860604a224bc497085e108c4e44497937610944d9432f821a21fa175cb2b116904a602580dd090623d409483f710e904a623088f30cb60cbc086887f025205566c088e08097108431e86350326066c0258175092e10b4252815511ea147c25d861909ee0bac43a81b50eb50bae31e842d0c6a108424b851f0cb612ec30c84f708c623c4198848308ae137c26888e105d6237c18585db07f21fcc47b44df885a06ec17c88e0897710b42c98482825318d40c9812882ab10840cd8193009605d421684830b2610840cd8193009605d424b8463094a109c4e2851f149a0554216863d0c6a186427b84d105f2261a252ca4d0842066c0c9804b02ea11844798159147110b62308463080b10144e789c3085a23ca202c4bb11f21094478404b949a12942108461080a012c26f8ced15c5137e21084a5080a012c23184bb09be109447882f71b02261a26fc8f905ee36044c744bb884e10cc4e4404b8c7a18d40258618880b137c25284bb15aa118c20289c5124613bc4e484fb15c513be210863d0c6a164c30c44ed9246109449544bb89be118c25d8ad489bf118c2338ce115a112962898303094912ee20283b313651296250849d084211942318a4f07560f4c241c4630906128e25184311661128e478842311d9128624d848d0a2112763098512892f11842318467135e26c421388ea891f002c3a9448388c223cc2308ddb13690cc6198832e88f316342c2838c867f12dc1dd85f70cfe0cfa238c65b1b5a16da236c07911b9087e03884f3043d11ae0dc8d4a88a7371c061438f810202141c7444f837234ca224c6410c66174a009c013181d10fe009875c887b004c591441f80261792204c01317d5052600981488283004c0a043f18026168a1f5c0130f05021e009808687ab004c1ea43e580262d121efc01309f90f76009856687b3004c36443d7802614d2041c01301050f260098d268743004c3c541e5802607921cbc013191d0e3e0098c8c8047004c011438d802612920ffc1d503ae09741c6827d03fd0e360ea81d704ba09f45e041ff977e07fc5e9438b8a4e137a1c4c4d512b10df60cc8a8e82bf06bc0af437183761cb2193c4a3064d0dbe1638c6a839f12dc0e7436d89760f22164c2c910950d9e32f8754869f004c0e68d4286930c345384335835e2b1a199c1a9162d041e0e98106865306a42a443278b521dea18eccdf04990ae622f871712021a0c1eb836e8553194423a429d89aa151a11bc653113908d604e867c803306cc15d801884230af426a801883f7147c2c341e9857628a20e6c1d503ae0f8a092c1b100aa04920bfc653063905de0d48cb905b5052e01b8d9e825717242e68648822301a46c840b98a9615342ad40ab8ca62bf418e408989ba00b46b54047835e06b40d5885e8043107c20c85e108a9007e1e8831a80331974580401383f6004c00f87b080270d3c04480b91a7e006400982251a8205fa00cc04703f6007c0104013811202e469f87b1002607ec0a580188113007c0fd4013808e004c0bb83fb0f75004e02383ff00260e8400f87b105ee0be43d387c1035e33a2024c4b7067900660098089008e196c53289ed020a04343fc82cb0091004e0e680130422022411a814b003202e43d880ab02561e7c0bb87a30f3a1e6408881e90d5502ae05587a50257011c3348b2c8033052c00c849703ee011c11b837d1a7205dc1fd829d0ff61fbc0f4812a853b02240dd8ceb0de21a9c36d829d0ff235dc3d5429d81121284247849d092e0a741ec8b570f510a760448db6846f011c1fd801f0f4904ae0448047066a20b454e86cf0d4e1b6c14e883307e216941f287bb020a06cc095423584221ff40098089008e052c0bb83fb106a1ef441f859f0222373435186a70db21bc414a81e90fe21cbc05c41cd802608dc0e68237008e0ffc1fd814b0026022441a883f0f7a167c08889bd1b9a02e435187f10db2236a0e6c04707fe0fec0a5808906f208d40e688330f7604440d88db2846b02240dc801f01720aa43f682350f66026c6ce8dcc8553007c05c81b919ca1a4436687750fd508de02383ff07f6052c009821101121ff43fc87fb0f5604340dc8dcd0d520de428b8ce50fed008616787b08027011c1ff8012803f022450e401380260e0c41240138042006400f80130f5e01543d04211808e0b1c41280470b4e0224334821117da174c13b86ac842306740d080470cd2169c18a8089091e127424b82110c92174c2a786030a2a1ab413b82371ada0472108c0890a6234fc60980890edd07ee02383fb1045061e2d381388113022402380210032007c00983ff0f5d05de1ff80468113022415680471342343a0a5c3ed008d04e63308d588113022417a8d0e820709dc13a83a6816309bc6344089855a011c00f801305760ad46a080b90f6234fc3358cd7031a070402480890f3e1f1c3ed869503f60dc2055c3fb008d01262d382a8808f011c05887ca808f02ac40180210092011c090801302a2040c09c81b5104e195c0c38333066a))))) (q (q (q (ReplayFast.packedGroup 6 0x76c1f5413d827a22da32fc8a3055e2242324c6690ba5190e4e68a1d131905764e788f302ba26d22b5c653179d05162ec8144883f107c2b544138826114231ec635019510be217898e89bf31cc26f8d35061118d623486348c770bd416a463597ba10bc21888f88c1f358c61281b510e910f6334843c8baf07cc2eb81f08acf14c429c437d809e07d20cac195124903e60a380f886cb287449741458276284207cc19906fa05142b340f386ca32ea011c0f901e6008a305c9251b02245a295c5ad08011126295852d08f21122304c1e703e604a61118128832b2bcc48f4073832a01cc1cb44a380362a7a215c9831b0226d21f2c4a3138626d421588f287730afc1dc42e383aa0f92131c30704c60b8a2cac489092a16522f5c2c10576239a2f4c30704d615ca2c8c591114d17964f885c08bbb19a421e88cd0a9e174c29584788bb728d456f822d14f1175e24487468ba309bc2b945cd86b60d74245800d01251706137827b054d16ae43b8c4e87cb070c1f28d288b53316c62085bb18bd168e1128d8f0b45169630384e70a29168e5568dc11469167e6108bb10456313a2cecc1f188a08ac5d7406f80de294a2cbc07902bd134e1e08d46834b0694269458f838218fa1fcc3f91b290e761ce84508b1b029c05283e507f1161e32a85c48b0b195c32689ea87cb03e41f240db84d609f406d44f58c7213d420e45738bd229fa2b3c2f30bd5158e331854e8ac307e404841e5940207922aec2f7157107960f983e28347079468841918322068c06143058cd60c122adc04f03e1155e0f883e2894b18242524549818202fc0764547957a0e8a1b4c18f06d2326229fc41d01ed013618b8253193a01342794537809a07da29ac30708aa11441e1814c8a4f169c163813889fb0b146c944f3825207da277c0f7025210740fb44ed877a0c2226fc309078231ca269c1e507a510fe21f84488977035468844a58c1e03da20ec5ab0b520e320a4c1490839087610e825285bf0b7c0378156892f0c0c28944878c0e183407b42818502144a241c5cb0ba203da236c18f033a0da409b44678a2a17741c642b185e60ac428a415f8276057a232c4cd19b1118e31c862f0ba51186363838488af12f45a84031897a00c428a442d837a3252018c5070cc600c4301842c81f70fc407d442d82520e32214c14101d9109e6028c8518c908a65ff8c2304523172212cdd1188910563378acc829f17840a7440b8236036a1fcc18f1b2d0f6e18a811701d90dae5378cd112a90da607980f9069d0d460e180a901d90d1e1628d1e809f013c02680ec86630f1c68d432f87821be467d804886130c241978be707762f7a197c3af07622f8a184cd8b17d10c162d38ac081733014631820b173900c601880b8825700c409540b3806202ca179c03118390bae0188414856700c462942b18062182a118c031160d07e60188c8a83cb00c42b041a58062156a0d0c03103f1066e0188b4c832700c4243415b8062158a06ac03101a904a60188d1481f700c40f240f780621922076c0310349032615e80ca806300c453d8a0904162b72018c0c901ee00c41e18ad8819309ec0648b0b00622b642318461060a09ec0648b1301ee0eb42a98b05096e0f3407d80490e021d5c2bf85ed01da2952064c0c9041a2b72064c305145e03dc1d6803115b20f0c1e680fb142a28844fd84b70192154c4ad82c1025103de13d81a108c211940c9815b01ee04dc20040f782b600c456c846108c603dc68c415b84f60c1432186350ba503de07b844c81db032438286a1195603b209fc4b70e1d04a650a8ce7145d03fe06380ea81f703ec01b802d13f503ee52c8029142901ee2aa833e80a70fd41fb82d480970af44b3403180620c0417f842c80630684230864308c6012c0298925138600c41c38af500f604fc178830305f2164c094897711e6262407d82ad01fe0a9c4e6896107f20ac445b40fb835a118423189c30bb60c2c31a864302b627342e9846108c6270c23389b108ca26fc22b82d1116e043407d831a82b706b423084631386176c1858467136211944df84570b3219644fb86f50dda1bac3708749081635fc16e836b127e083c2368d7d10cd04fe029846100f600c457a838708c6270c21689cf05ee0bbc4c48977027e056c50740ff8342118432182ad056603fa0adc30908c2118c4e185d708ce26c423289bf0342115c321810d036603ec3b482ad056203fe153896081f71bc437a87250dd606241ed8369081501ee2418303085100c603d805308c2118c4e18465137e0684321812906060be424188f3131203fc06e80fb04fa09c401888b7054e0434352813d8562258207fc07b08420c0c241859307a501ee029846108c6270c21081a10326066c3218467085a10a407f82f702ea262467083d304e6163c13f89cd054e2584159807b161504a609e813f11e60bcc4bb405380a6118c0948b3b085a0be40ad822f857628720adcd0511c1014e094846300a60c0c17582f70576056a029c0530606118c19783f50851014e17b85b1025234642108129066206ec32b81510326066c23180ff060605d44e084ed05d601d444b8c810b32014c37886ef14a21a9c39287730d96134c1058351045e0d1c11885f70f1d0cc6231830302b504a61fb84630252120a197c53f13a9056e4c38425131d04a618184968097) (ReplayFast.packedGroup 6 0x21c11f83a4810f02bc17f8086815f142c0ae408784fe021c13e83fd047e0fdc22a87b2810f021c13f827d05fe0574057850b047e0dfc3d940af8a160dfc22a4087848608fc13e804102ba142411d81cd07ea18ec0a2819d1ada02bc0f78299032e021c1cf80da828b051431d815d039a0de413f827d07e60c5417f82f50a160ab411f815b03ce0f6420f838a828b07340ae85090a0a18ec20e827f04d60bfc2858145092a0fcc1ce4145884205741bc83e702ba14241bf863b05fe0bb417a85050a160ab427b854d174a07341e4853f0baa1e843df8d630ad60512267c5a700e5107e50e869c880b11440d2c40507b1056e2848505083a0fcc2a6854b02b6133c364839d0349056e18a854d0a96056a1cec451073a107a2d1cc55076a317a207c4e7081d159623485648933168c2ed443d893210f215cc30b057100c60eb80308dbf0c3436f44238846260a31ec99113360b9c4cc460f8a3e251a153c94b12f6279c12589e480e701cc1534605910228744424585809e07da2a9c1b915f112be5bf8bd304162efa255c5530aaa30ba23dc47b0ce50db6257836d181612ac6044545902e1e3a253cc4d17a6318c09f8c32864b0c94339415d85ea05741fe827f02ba0e040ae82ad04fa0fcc1bb8477102e0d7a1d8cc4918a20ec462544618d8e0d8463a415d847605721a8cbf9189a082c5c841a7980a36fc628415d848608fc1a8830105fe069c64f815d131218d41ec415d855a18f40ae41a786020bb417f835108c213dc15683f506f60f9c5d2872b034e051434e84a70c46183c2a289a8834f1efc1568a1d09ee18140d386230b0a15aa395c4f7055a360c28c84a78f7e1eac0d3898906ce1d6c39584a686a3118411f83508a8b15146c4852109aa24e21a8c191026a062c4f88351058a1ed62ad83e288c309fc18082ff08c2327c11f827d0f67205c5ee83d88f530f8c524837c894f287423a88e50f52239a230c2ff07ee072c180846107ee13dc15684a68f632dfc5c88b8d065e2e720ceccad03391ebe1a78c9c87b32ffc62d820b172d0e861ec8d9484cf01b454f419d874209440ce8267069d118620d84608edf232c219887a8e9b14843a644b98972069e50e81a71395129e3df84b90e4e129c50e8521127d129e3df84b9094e1c9a302c7ab129e14844f545858f421c9c25c8dbd071235522b2c5850ca2196c4f744b9931624d43b78988894f0f440d344a3894e2b9a1d1c3a31a22128c55e440f8c0a159420744239312108c4c344af86da12e42578c768f571eac4d2875b13511eae50e87aa86bf0d7c43180551161150e26a85428f5b135466a4419828e10623d5c1a713d51e3e3c789b48f53135416c426597ba09923c7c9b713060dc4431476793022174451898f00aa1d9a33ec2bd10f50e2e4c4893f10ce0e2c4d845e38cfa2654160878e829f07cc09485e303ce088c0f981f10ab604a400a8017029d1e9e6bd80928f4b00540ab414d88aa11441e1814c8f47219c03c88f28ae718d463389ce829b15cc10f814c85d70f84175438d839a177212ec25d11f60e94137828707190976144825c827b04f44c447a1931e28744e7479f973a2e340a58b7e8f3b0bd4360479b84de0e923cccbd5178608ac5d347979722048c5e4479590a2287442a468d89ba1a32039c19d00e51e4e120825c8f230f3422a44b58cae2a0a0fcc1f90115077e25a8dd703bd1ac63c882bb0d611e4642282bd10911e3e33e88a4815f14c4057478b807e191a3c4c9270b0224723c2c12906f91a162188684854b0a945c1478392520b04441477f9a5a245a351cbff040e2e5a003c0070d451df65cd8b83045a2dd202bc02d00ad13062608ce28ef712b42598c6c8d332a244c5458180aa06c434c457b8b0212042bd477589f6150a3b7c5210eb51da61e584548e67355418f873313d11cbe24d872e8ecf1944541415d82ba22da3b2c16702c603b227ac64109e913b601b8d5289bf0e0c289430989be0c241df84ec8a1f12f417986030a1d0d7e43189b7130626b432e82348557122c1af426784ce0aaa396c72d006e00cc5d3419b833613ca3aac3150b4e0bca29fc3150a7d0e363aa8c4d18c62f4c0a58c32843308641c643dd80720f723aec9a7118d1d561018c11182a2f040a58c188ea724a4441891706d624923a4cd11074d1d1e6238bc7078230e22bec9030afa154c617472f891a143a396cbb1005e2f221eec033175102be05783dc8e5714944b9472791ea262c4e58a8513a51c9647a84d511ed1c8e21988c88e3726e426a89b68e2f12245d5438d83de0e32387cc391b7e2fda384c14318011be624d848d14350a5e004848682b70a5c0ad86c880270734009432f806e0cba0a5c3c102950e860e683a08dd7288c56245858caa16121a8c31706a10d1e08b834685bf08ec16f412983ce04a236fc45d1ac11b66327854085b3195416c44ff89ba13fa367c6551ae11b2e4928a1d122d1b2628481cd010e0f2426746b3931a263c2ba89828d630b0443046ab97f2313c1168bb08d4b2efc5ea822d174d1a8e01b8a810671012e0258957056e267232fccc90cbd05164d289a30c9a051234ec98f086623820a2c7bf114e267c49b89a312e2264c47189a50b320434187814489db0ecc2768c708d370d6c1ae84930d2b00540fa467d857a0aec45f45918b220aec16089a287d7)) (q (ReplayFast.packedGroup 6 0x70e30883cb08ae085450084e514fa12f4098812a834f0be416a413189ce119a096c021026204b40fc41a5858e2fb202bc1d503c6078410b83270431001e0038056833f0e0c04340f781ee05720ccc40d06c1064e16183a519ae18c42e041918b8629ba0bcc5210dad056e29c854e82af22c44db89ad1372160443141498d0e0cf2097c3b102b6168a067c0cf0a9103f63378d4e808303f402041158706055a089cc41178e2ebc61c8c2b0e6e311a084c1851b3103e615d831e817b13a405e40f78706013a07acbd304162dfa078c29b03e501864f880c3015208c2012c061004a06fc17b827b05de008416a80f110de062c4f880a902ea08c464884770c1503c605f80f90ec9018617f802584f60f8c1c0802100c20be416a8291001217b4135827b01e20a6414d84a5102e0db4010835101721d4c0c980c10ac2009402487010eae15fc2aa80ed97ea30cc1058b8c80c30e0413d80f100c2071c16181c9014e155a030c383064a008416a830701da0b841bd83e305360182053c0a708a503b62f480ed034903c613d82f506020e0411282ad0706069c39386430f4215d41a884d50e1103be1b2891a814b275427d89d0812311dc40b406f85b6227a02ec3d3001e2c7c28984a10a22169424384e907c223f2015c4b10952318a010c02100ba00ac0b6819080bb00ac0cf80211a2609ec524402b804200ac0b6805d0057070c0158021026e0fe41c781d50749017601080f101ea03740ff83a0805700ac05f8021025e1d92015c27b0042070c437818b01520d1c3da4021805600840c8823d149100ae02e8021047a00ac1d2405d8056008418081c30706030c0ec858c8057008415683ff07fa0fdc0e1827b058a0b34180845500ba02fc11c802b04a2079c1a883d90c6a0424680820517ba0eec32c859b02f100ae01081c307fa0e0c1bd827b058a0b341fb830108aa017411c812f0a9202fc1ff847b04fe04cc1f782250056095440b826480bb01741f140659a4a161a02ec41b0316156a021c05d16a500ae1b68199032e0fdc0e18121070602d4021801701ee0c24015402187fe029410f8ce3091a130401e81d500de0fdc1c180211a1a148c4a981c90c5e0a1c1728d2907aa044c08a811908aa01a4688814906120f940774021814a02fc10f8ce3091a122c01e806f07ee070c1fe83ef06f6293c0488cdb1a22019401083db089a0f9437f8c40843f0e94037c27b014a02fc0978dc7149215241f182c504aa07dc249806e81df247c2d482a6814b070c06180a7014a27c407782e3074903be09981c3018602a40538c9903e203ba10ec90f056e24ca102c96d12ca10d446c40f789762cdc0d1406180c203da015c2a5040a0a940158bf880af00b44628056840b015c016825a83df12dc33f41e58c7218bc28741a1939a1b3c4d8419d90e2342c11085e7082d020e04189f083271cb435586a5084e0cf437d87050da61b0c4218bad186a32f45fa416b972e31746258bb509fe308a0b3c85d0196219a0abc3f7039a013c135827b0986059c1bf83f506f2055a0b3c7870cc618641ef854e82af059c156815710ce27344c488b7136201543a8823482cf09ec1f1878717b619bc16185310c1105961d184a282c71c5c2508b1f0b5e121a084c983085e2622056c865108e219c084886a809f013c2e7804f07fe02b20adc3bb075e3162077c27b07c502b6027815b0cc20b3c05682c709ee0ab41fa83fb0b9609ec303861704fa0c0c40b87bf14ea29241f184870c12093c28c86c701de18f20adc0b3015b152c02780ad029a0734281850707e2121a056c04f058e19a404385cb015a05361118a05040a2b6a056ca010a9603dc0a680ad09e235b429b8252829b0bcc28a84bf03c9051609d86de81f30a641f140ed8bd21142059c0870a25013e043804f011e125c043804f091e023c120837f06f215342a580ed129a058c0b38a4901f204bc05982c506060bbc50081f7043903e6120816d149205440438a2d05aa09fc181826b06da05142008a730566100c40b80f8828b021c10a836d02a20eb41f383d30756100c07cc7b107b20d44016833d0e021cd421c8d810ecd03b62ae804f81f2021c076804f055a05141fe83f7026633043098544828b021c07c80ed009e0ab4660861304fa205c0a2837707e60d7a0a2c27b05e20c0c16a8315055a13dc1c287bf0d5e051424385190971051616a813585360f8a07cc04f010e0734331854b0a06141c076827b0c0e14fc16a813505e203e430483e281f30c5c026821d05be064a076c2f9009f021c289827b010e0dfc1bc854d0a96013c07680f9062e2c240a2815105de0f8c156808704fa09fc1ec8b7d06da0d4440b833b08561c0402983f70e6a0a6c07b85a519f2100c0ab8438828b051418340f994020854156814d0c1612641f181e701f20e2c0de8157943a1d9a0a6c307028a13a410f85e906b5051630e840481db021c07640f983e60df414d80f881db280413e82e5058601040f280ad043a055c0fb80170f5d013e0438145140209f41358041029a0c5c584853505de05940b5821d14ba013c0ad80ec829b28040a6816502d61ea20a6c14d060d056e0fb8465069e03dc207840a828b0c8c18880871402085417282f7058611541f385af01ee104c0a28585043905160d083e281b70f4443940af88b2117422f89d8810f) (q (ReplayFast.packedGroup 6 0x58c04580af040e033a057c001006a00e4016812d009201a405780f116c5033e57280af019e09f45874069800200d401c802d15ca0524034408b815e2b9454d80cf154901a60578ae514ce033c53640358092000413380af15ca116c22c8a3d164e2c842fb8b73163601a40b786bb0e6210ec0a881110116023c52b803d044a00d20b7c677007202fc58a40399426000457280390776289201cc00100722892078c2a701e22d1a01cc0af15ca00e401b81ce807301240b7803913fe058c5254039815e2b9401c81cf819e28aa0b7cae5096e000413380af148e290c1dd84370e6a0d52024ca0700022b24010826715ca05bc02483bb076a0a045218b55007605b40694049805a2b940678b35017e330c02440cf896e033a0b7c0af15c105260b78149015e2cf20b7c0bf198632ca0a4cae5096e0cf43808735086e2cd2096cae5096e099c0578a471486033e0a48436800300045644035806a2a1a000c23f0002017e01d816f079a04b40674001847e2b94151871f05662b94151871f08ee00040e7805f14c5073e1e08cb30562073c37d400195ca0a8c38f8477096e00041e08cb317721bec1e181cf8cee073a000c9f914be000405f42b388ee02bc5728a5b16662cf41e082b1054e2cba151c02d006e27e211fc267147a0a8c5188267006e2b941e08a3f047e2912158c45b08b20f0c20689dc854f36ec5c542a384ce0a1c519826704fa28ec10389f484cf2b24151826715ca00cc05782a7167a28ac11f820d07822c3c13e8a6c854f12dc262803319e21bec38086770e6a0d0c59782a717462cd2153c45b08b2103423b89c2854700cc0578b3916d2289c6788cc3017d099e57280330e3e02bc5ad8cf10df619dc59981cf86862d62057cae5015e090c56484b7039e099c01984c5054e1c7c5a184e90a222d6425f8a950416287a133ca410e3e00b44fa41cf815e28dc57282431592117c22c82a3054e144c2f681cf04ce0e041bd89b084cf1284027826706ee2e242068b61144a08345864267870a099c1f983e908fa0ac2153c45f08b20de41bf89b085472b9456484b7098a2b3a0e7c45b08b2073c1dd86bc84870574043423f80920756661834282bb0e0c11f815d074902be12180af15260dec0ea40af9592075457280af0a26008422f845b08b20e041bd805313b6275c33d83c116be292a140c3bb0782299a0eac281015f0e0c043837f15ca0e0c047845f08b61164588816d15ae292c1df8379152602bc4ed89d7073610620dfc03319e102fe22f845d16cd02a622c898908ba34c2042cced1b021a62040c2e301520214040820903aa0e5c05f82a681530b8c0df82ad13e2062c43780a90412170413786310c720acc15142e385ee008432f42e180420e0c280802107060aec157889485bf189c2c342b7856e0e0401089b5045e22c207dc43f01f50b765f88982858b13ec24242b79306072449d414d910624a43c4885281ab053406a4115829a045202fc14d00bd04b60a6812c838705340e14061829a0182012c14d0049068e0a681a2856705343c241e5829a0792158c14d09750a9e0a68764833705340cd4297829a0a5a152c14d09490a7e0a684f2853b05342164031829a00c207dc14d01f50a6e0a682b0825705340954299829a0bca14ac14d192908e642688f711d612d44794221829a13ba033c23907fe019c14a89f304410a5601082ef011d085e1de821683d706cc0f5429180aa228a067c14d019d09b61fe867284cb053424141ad835606b4451802110b9096e28f898084a705340de8428849f0bdc124c2f5119d080e1f780d884030f8c1018249041a080460b420387c62e1c5cc8203049309ec47d421787762f5a0f7c30f0e990626010876c81b7085c3a580da82f7031c0734115897a0f2409540458962155401481ef19661afc2f985ef0df6011437e4059878200dc1958555018e093c2d984d309da17cc2f786fb0e0206a40a986d30eae210c1308903021636ac2cd86e50dce1b8c36d81890c5a0a5402c84d902f5027e08a838480bf0f0c06a4045865e04fc0d486d304c204ec4218555018e074c1e080370656027c16e84dd0d72011412984c706910116022805f0ce9027e2cd830d0216031c0e9803706561b9437386e30db61dcc0c4862d04da2ad404f84c70a7a1364124852884ab00bc014803716f1094e5fd8779156909463138dce83df07bc024424f896215fc6a485b2849b1484126423b8caa0a7211acb8f187230ec621897f0af108c623b817301a1033e067861a8447031c2aa8ca281a318543b440cf81a2033c386421f847a253207cc1b301f108660dd84690f7e00842a941db99d61cca039c1db00e5068e17581a2842f06a40d581ad108908164d4843311c907fe1ff865e82d31b04293865e81ab334c206849b06e60ea40b480d481e712cc07941a7832e063c0ba416382da08f40474135879a2afa078c16d022103065ff8bb5045a317202ec0c10c2e0e0c1d286eb097e0a1c02e864681830fd401081a7062a09ec181829701e20f8a029c0c105f209ec5248053026a0a5a060c79307ce079c11183f50c1a090c1c180bf018207fc288816305e60a7c15087650a921584557803d051d07fe25f83a481e3008414d846501e20b546e38ccc83f307e415d82c112e907e645082bd113103c631c8631025203c20ecc3e911e5) (ReplayFast.packedGroup 6 0xc0444182f9007e010418180f1108e01e41bb81168203360445b4041916e0be46c088a2807f00fc1c1884706fe22dc17a82f905ee0b9444188bd01e2165c44d403f807e01041fa86c080830dfc45b88a3116201046ab88bc80830dfc45888b711460c0c69d80f0807f228c1bf8a1d116d00ee2b98bdc804724a4490891f122e0ee444140118642361c08a400d807e00ec0208101060209f40be8455007e0894008800d0016008c17a870f029218d4351417d807e0894008800d0016008c13e82f50e1e05d61fd86c082df05c43c8415997522ff45fc87130b650556298852d0a5e1a546674149916e0aec4c44147860603c209ac2270512089c143813504de044a09acbaf0b3a089430b850d1886089c60f84bf050e074402d8515178e135c274802f187a11dc0e18c39188e12b41e0868f0df61c1c1ac83570806112c1e18c3f046a0cb461d407389ea01ca096c5bb111d04ae1d688171a3604ba094c49f0922144208dc219008e238a02bc1ed00ad02fe05f8c9c822f228c45c884711fe22ba08ac6590ca627ba088c22d17f9020e08d8082821f185c059410b840e311a030c9c700c1021e10082cf010e175c1d24087859e25f40c782e50cd6021c64e83a50512118c14f800b002a1e9a043c2cf0cd6075c32084cb0a6611e42e9403987823132018c2ad039a042c2ee8383010e042c33481cd055a043c22480310eaa0a6427380388063042c0e682ad0892043c33480310c92118c2d3803985de00e2018c031021f0ab412e410b855a163c360410987e622c2078c0f110ea04240858383109a01542d8810f06fe042a078c11111c20ff447980f11439044620a810b821216c439288f501e2042c47785990b0e1ddc3a08115109a32244bc811110e9045647a80f10212042c47785990b621c942c387770e82008443a838114de23ca078c1090252045c08a88e10042213417c88f907fa03c41244129858221d208bc383109a04544708109022e21d41fe88f305f20b9447c88df0bb211ac1fb88ec822f0b040844115857a0422088c3fd11e5043e1bc82388217042c1f7887482170fa4479810b109a0334084410b82120e0c47a802110ea16c408583e911e629bc39e8773021e08ea085c02110ea04243b1874114de0762084c109055a04440858a1d11c1042e08482cf11ed042608a88f7021204440858469022a0bd446780f105f223e2085c11502160e0c4268055082a21d2085c8f7022a042c08b88d70c7e06343cd8bec822f18fc0e28875056a2e3a085c383109a045447b82d310ea015416588d702160ab40888dcd0d52145c0dc8ce506f223aa08ac155022323cc1fd88f6821f23dc160853b0e4a0b7a084c9a1109903c647a88f312f21d1437b823711c20e544698225016a0b9436e400381e2000c1c640f1858e000c33480eb887a353c0f9820081ab174c23185a70c1103463a885c4819f048c07540cd8cae015416081091b41032609481f4817f07341eb40af9252245c0648924800300040f740458002011202cc00100b102a60008cee8117000464b405f80021a0a026c0010d69012625f80128073182426681f70f4a013201ac11704a500160b881348007073400180050b06180c08a4005833e000c25e86690b920a6428a40038706067c2478669009e174c23185a7053e0972000c00316720014000820b1519001650c800380062b4c0028ac880030a2400040058002001425683430cee1bec19b8039051a292a002c00100921c2c33b87150df6043c0028aa1051a29aa002c001078a117c22d8037066e0ce423f83bd06a6001401a8b4a807319dc37d810f0e8627fa01ac0d516c1000e00180350072295a01ac05f17021c7433c80030069017e0018005000200e452b83b304622c8201cc00315d600e438e8679006b02fc509400380060ebc1db805f006a00e202fc08b017e19dc37d8579000a29ac02f800104f22bda045c00513f2017c512400380061bec33b80488007116c22e803507260e440018481067900d638e8679009100160028477015e28dc564803308b6116401a80a90116033452d40a9819a02a45358a37159200cc22d8459011500d60668a67015e2b245b08035166902be5648001015e0ef45b08a25041a2c34141820b153502be0668a5b14d602a656484ad146e00cc0ea833a800b02a400280d1000102a60028a3708b223cc054815915ad02a60668a4a800b0334000856d0c52116c0be845d08b200144e189bf028e2bfc0ba81c101520fb44e68591141900165ec8001000a1844067400588b611644e18bd906f210840a88ac9146e00042b6862b0c4a116422280051396273c0578b4f0db212b426240af946e2b24019845f08ba12cc67884fb098a1bec14280af165d0016222844317b20de42108151019a28dc564803308be117422c840d01e212cc6788ced0df6089433b8285000a0d1452d8b85166503c60668ac9000215b431586250c3e11645368b3d141600d44ef854113c5033e1bd8379016503361458000815f00145ca408b82b210e439a8701067101a60f28b2902561e02024c343017e289a01cc559019a0e6201ac1d50e5100061338ae50002012401c803500d228f459083bf14ae058c543820704fa2c0a034c03500720124000826715ca0eec1408a4302c62a6c103827d161900d601c8049000200d4016812d00d2)))) (q (q (ReplayFast.packedGroup 6 0x16c0e4838300020e04676837b004205244c481fb1361016e1c18001070233b41bd80170042016c3df812b1311016e1c18001070233b402981c705ca01840bd8164800300040e38017014e08040e481c703e207d4161819309120e9467189f08003016c0008017070603c406b84331a5a262a02dc0170042016c042807d10fa08bc4744085870602144d4407d802e016c01083810f7e00041c1836708ea1d1437b8d8d07060dec4cb869905cd016e0e481c712fa005c010838300fa241443e88d5120e06d402d407d8392071c4be8109035e0e0c2b284750e7e1d7c03e837b02c501f611d89d480030004495405b89aa05e2000c001002e233c2db87450dee17c417289168003005c46785b70e8a1bdc2f8873f0ebe0e0c493865b00b60c1c0e3800080b70e0c4938911038e25f40e4891501e62422000c5b70e761d642ef87390dc21d0421981af016a0c2c29286e902be176409d8d3705b601d402d8d03005e031c061807d012a1a2402f86c50da6084c12f8293000105ee61383811aa105961c08924810b0214084c38313a502160848d2c81031dfc492401785fe0e041c1801705ee014c040817b06060212040c08107021b2a00bc27d009e0bfc13f80170049057600b815d0b4e0b1c1d2823d0bc905760048381002e0bfc1fa803b08aa2fc4010815d0cbe31020aec0090702005c17f83f50076115413d83d8802f005c09c800917e20e041c1815c827331845cd820b1806059413d8c44802f137c004c0090b16005c13d85cb03120d4405c83bb054a0f6200bc3f50cc2162c29383a50272118c5a08201050e168406a829f048e005c3a482b683130fd400c417b81023112095c12b0c1e13420b2cc61041a2e6a0b1c51f0a4225220aec60b044a0212045c5b50b7216ec045415780b61a04109412d809e3242085c1b703762152074c711177d039e0d58dae8167013c0c1401981ce00641fd803f01d2006405989830576042a087c45500762e5a085c9b519d61bc43538b8f007e0b1c0f5895c816702cc17c89ba816700645f88863136a03a432880b306f22a0c4d640e98032039c01f805510c60b7410080e7007e01544318383136e03e437686cd056e079c54e837b1359039e1ff801980320e0c431837f136a039c02a803f082a03a2073c9b906fe26d432b8379135a0e0c54188628033039c00c838106ee055a073c3fd003326dc38d89b5025a008443180191306043c1b84019936e1c6c0968acd021626dc38d8019025a008407380b30cce26ea096c9b5137200fc06681b50dae04b4431401982161c6c4db86711306039c01f80190a3e0ddc4d6410b8cda19bc4da80e99306043c50e40e79306043c4dc86590042218c0db831f0dea1d0407389bb0cca2ba44da40e78bda09b2059c5ed01ce218c1a6803f00aa02cc5cd82f500c5039e07383770ce22b340ab40e78e36218c4db89b503722aec39f875f05ea1dd448f406b80d601c41ba40c58ba20c1a01bc6a101d200dc0bd810b076e30bc10086a101d200dc07380c5078205ec0858c3702ba30c414481630b9e0e920b1c3ad0abe0c4c1f084110c2a16540b1803f09fa14dc14e4163875a0fa422a410b84e61a84074826f0782301435080e904d60f040858b9c82bb0ef407441418cfa21ca094c3fd007d043e15e89b8802b002c00a81ed07d503ee029810e809f014c02740a98276176405440f78d5e086a02ec3f70405014e1c1805302ba1272029c15d0706144c029805d070603dc23184a10a26185c3308b4101f613a42a383810a460e941438309085503ee1c1851306060e0c28980f70cc201745a0861708c612841bd8165157a0e041f283830e2e144c02e812901f612fc30b83d881ef0e0c289805d0a46185c1c0802108020dec1818607052e16b41f081890946105c1f28c4080bb017417c814080bb050407b827f02c6014e029818b00b9058e0a0838100420a5c0b1852b05a9058e0a080090c0e09920a0c0f709bd04b629082b682571484268408d9b363682031ca91123d012e15e84d504220c7c31385be807b0ccc0c2844e80732e9c5dd83c1176100d6631803917a500c65bc8b7b16ee04b45b740038706023c120827b0706058c001803104de06a2001c003091a338a001c03d07060734247808d00c600d40de8141052a09043c382ef145a0bdc13d8a970006058c13481a9051205cc6b9812b07560f4c02541a982a230e45e38c2b0ef6031c27682890e8d03ce32a87ac806700cc079419f835206b207cc65d01f10606143828917ad0176309805c82fb0c640ed40f3845603ca02bc27b00ad045e1a08c3e822b332c5d74109886603c2080c07910d213ec43640ab814a24a2020cdc51a5900fe01f88a30156040201fc2f5110602ac45b8041117a00fc45c8109108e060417b80f08213072408480f1008222f401f88b905ea220c08a888a8213010445e803f11720bd444180ab116e035e0d7843309f60b143118c24815702ac1568d0d07f61b04055c3fb022e03c401f88b9008222f432788bb021210d42ba80ab07d222cc06b87710eb20bd430088828157045c0788041021222f445d8575086a228c0558621167d045e08b82f7114504561258114822f00fc45c8041117a193c17f888309f60e0442381b7046e1bbc3ac83fb07e622ec45885750bf6188c268411585d2226a020c0410702) (ReplayFast.packedGroup 6 0x1084042810907ea1784211402f9312029c01f8379131603344c6806903722aec05d873d0e7e061404c80970d4e145c09380b7005e029c4c4880b101e0fd40728019131e03841998caf00fd02864c480a715d21cfc28b863706060c0407880790c1501de0538ae90e7e1d7c2f6880b101e262c26a823b0a86258c28d851d0aee15c435b8cbf0e06089418180f1011e10c403c80a10e862ec2032c80d1576189c032404d886611cc39d87590bbe1ce437087450ca20c2c2ff82db027635e42ec86e900ee17f42aa8107009a017c04c81568257057c49241158b3e1e641e08c0681cb062417c83ff060604ac18082f10cc203942938179029e0802072c13d05f20c0c293811507fe0fb4005858b12de10840b4803f01e205944af80e502c104f618082f90c1502162c1858900260212040c6690101046e009838c822b004c3c34113802617e2085c0130df104260098cc681f7004c5ed40eb8026353a068c0130a9d03261f4800a80b312c402c4081802603aa034c291014d013e0d781ab0211011e023804e80630834018404f8432032408d40498c2601a200ac0f1125201e4068400b8486005c30982430102013c1fa801504821e2c1fb83e704de080407d83d30226002c08a810a8017191c007800b097e004c3db872f0f1a36a40fa83ab0e42012208ac2f917de0c0c17c802100f20522040c2430102005a034c013097a01a2085c04f175e2edc1068b74817b199c679408181020c0c121808f0c2e02f40a38019086234ec5da807905f2029a05ec6170606090c047801309420204027815f176a0f942f0813d07fe0fbc55e80bd022a042a09ec3030486023c040815f009e2ebc17c813d009e061c2c840818486249400c82430606233c218824305f202020b6c243002d03ee00980fa81fb004c07e415b8026056a026c30f013601320a1c03f00aa0252085cd2113c103260db80c8815b0c0c0474045808a05cc0b680ad07ea173c08540ad808a05cc0b680ad04fe042e40b8018815b01140b9816d02a20fcc1f383f704fe0f4c1c3803f015a09ac02a87b0808b023c11e810b008a09fc602404584fa023c11e810b177e2e0c0278c0317f20f04022826b17e9042e047823d04fa09fc0858d67041600d2085c08f044a050c1a84085839a0212000c001021501ce0e6807282030004080411b8002046a0bcc0010db90536000814c81b7000406d409f8002027a0bbc001043d059e0008a6882cb00040b340ad800202b20b1c1cd099d057e00087a282bb00043ca414980021ac2023c001008d007e000801e828300044a6413180020f3a047c001011d04ae00081ca821f000442b410980022152079c00110b1035e000886681a3000443540c98002213a061c001070902d6000885a814f000442e40958002214a046c00110d9022661c8bf9040e2e42042c6690811020e61c8c1f0d1a311203ec32b1a0e06fa03aca6f0e7e145c046406f85763532030c5751551016e00988cc80a7004c2b1405183721b546724041925e0af448c403385161a92012c3c1008900862f58140802f144c009c243002a12fc00180930f16002c1bf8243009e09742a6854b039a013c00b829b0c7213340cd822101920a7c24d84eb00260a840c7836903261b0409a8752802f073400b85030c0e088200bc21514022a8c28a813103ea07dc14c80130542065c0c781a70326098a00ac04f0749002661c8b8f188a022460f4001800209fc000828907490006029800100420e0417c8383002a002436086431b9601844e5401584fa0574012400180b6000400b838100420e0c05a807d048e07243df804100de26a445488e51026205410285b70e721b8400a8d170b6e1cec2ef85250dd2057c69b84f7041e01d4019825501be060c5cf805102ad00560e481cd00420e0c15682e10eba169c00a8083034a0dbc12c82db12e501be020805b070601f40e48367002e00841c087bf0002021469e80cb0e721b840e481cd00420e0c15682e10eba0aec2d3801510f2232404181a506de096403740858082016c00b802107060214053404180b601f40e4801700420e043df837b012a030c05382bb0081030e34e825b16e1029e50e805a812b025402d80170702008406180a702ba340406540a7814e08341fa810e818701f404a81c902ba263204ac07d039200842d886c1012a135400b8021070201f40e487bf00b6030c537819105b21b5c2fb8250818700841c087bf06f6371450e8b710a3e229204ac07d0392016c00b802118ae13541c087bf012a032c5b8825111590256010869d06d6371203ec05b002e0e04010838300fa196c0ae809501a21efc061817d01961bcc3af80d706d6012c2a180f30bee223206bc3811a01034617a80008187196c1c080210f7e1a7469e873d0e7e1dcc3af8381131a13540688627047502560ae805b0002005c01082f5014e1a74010801700b601f40ae800105ea029c1c087bf0cb634f439f875f018617ac16089ab012a0bb40fc40c3911203cc45540a7857a0aec3b78d2c812b16dc39d87590bbe10cc292815f0bb204ec0bb8d371a0613e403a832904aa33fa042c2bb0e4621e203ec15d00b60e0c000802105ea1d74030ca1d1315016e00082f502ba0e044c4801700b600841c085910f7e3554379875f06f6068202dc3810706272a000c381070600044e5801701e2)) (q (ReplayFast.packedGroup 6 0x12c42d8805f04ae1c043ab8071920615ec2be85f700320f0c618406b8b6204e4213806b04fa09ac3528039111e1aaa035c42700d609c4036818880d7109c09c8039051e15541ff86ab07ba0cfc06083cd00be006200fc28904fe0e92007c4f717620a1c0078ba8800713dc00a8225007e01ac143828b003e0304038819d00ea0f1c0014075850e1aac1dd842680d713dc143828b084e1aac1ee80c1067e01ac2a8833080d70a1c13883dd09560cfa02fc05f00d601d45bf83c1172101d603a805e80d7017c0358075802a0a1c27b86ab00260eec5d480c1010205c4078406b80be00ac27b8035102e0e9c08a8199007e01ac036c6a507821aaa035c26f00d62f245e68bc506561d0c26d81d30aaa1c0c35b84c9179501ae1e0812304f630e202fcbbb09ee109c6288015044a020401f80f104f6311c14382f7042e01d469682bf00da0fec0424049802a017a01ccbf5045a2eb2019c1111765005601c80150092022403580c10d5600641dd83bd0066109a035c287002a00e400c8289102d0146091803e80730fcc024801505e2164c1b18303044a023c01f801f00a201ac07b401f825a138c143808c802b0c0c21082f9002a111c220805107ea11841128039003d005623b80510c2a005400c40398b2234b401740158606005455f8225011e012414382f101ee138a00ac2f906060894047803901ca00540af803f06d600ba046c59d0f32048c6624049811a002c11283f300910236005861707e603241bb810b0c0e00641d1812e811308940564063804a09bc61540038006018a042c0030155020e00189268023000c00840818006040203fc003014901f6001817880ef000c0a6407580061a62036c00319d9018600189e880b7000c4a040538006274a028c0030185006e001875c8027003c0ee827d0111003e0078167044a36fa007c139001e08b46df400f83ba04e45ba8dbf040e09f46e8400982a2023a002c5f70195000e1bf801b0cd2003c068852f01d6173c00482ad013e00641ff80030d960c14040400384f6000c00980b909c61aac1dd8b6d0782030400286a480770f0400c401b801e0ab4100801b143a00bc33780fd0586056a00dc37f139a0de406b8009001e0ab44d8809d003603f4089802f0ea2273c0db81e9007e0fbc1fb89bf00c2006200dc0d70402079c49f8a9d0da21b3434b86ed003603c409580e68037003c1568303139e05fc17b802e8013002413d800e8013002417a800300260914107802f001e0ab417f830105da03c40cf831b0dda1b8400d83fd1b02273a00dc00f055a36ac1fe8a1d12ed002617a802f044a003c1568009000600fc0d9827b01660bfc180801b041e03c4176831b0dda1b8402a808d1b5602d200dc003002614ec5cd8b931706136c2fa81de801f003c12e83a50cde335c0c680fd00b617040ad400f805e0dfc12e80090006004c00785670036014c0688c3d18722ebc6228c43187608d450e866909b61dec26480d7104227344e7807d0ade2ada00dc1ff0dfd003e02d837f04ba006c319852d0a6204741d2803b001e09dc06a403b87ee006402e81028037016c1bf80d10cd20e9400783ef07ee364c06c81030031003e017803f0d8201bc50e80d680130de4001801319420024122801b00fe0dfc1568925012a06e401d803f028601d4576800e80770ab420a86ca8037002465080030026091403f825d03ce006c1fe834b07fe249404a891d12522ba4051874512161bdc07e81fd005d006e004807f0e1e002465080030026091403f811b04ba025c5f7400f924a00bc04a80511239002613d800919420d740368d6d0d360972004cca1001e002412e815501a219a43ce805306fe0fdc17f8003002614ec01d845502d50026144825d02aa0dfc0298ca10006004c004816f0026000c6508009081a2e3c03f853b178e047c0148082801f01fc12e800f06fe0fd41fb809717de0212007c25d02aa1734007801b00ee0342042cb8f02ba01543024077994201fc31786690cde198c3368077084202ba03bc003002614ec2b480768037328403f8003002614ec20681a30cc619b40ca816a801f003c00d82ab012501fe03f8085023501fe112808500fe0264050825d02aa000c09a83790b9a029c05bc6c1068e1bfa053c22500a60312050c0030026138a042c07f0109026603f808504ba025e0aa80fa810b004c0018c9080ff0de46504003808a0e9411e800280ef00ec0b5401f805e007c69686f50d2e249406b893f02be1a2a02fc225002d002609a88d1001100be017812900ee0c0c02f80f080ef026403f8985021a029c02a81b1005e263c042898d0b32193404b8ab280bf029c03b8981013a01fc4c2810d00aa280c04c8b8f0142017c0228b748143029c02a8077130206c4672405f83621a4c34886a700be054c0924099824205d40174077814e01fc4c2802f06f2262c6448076812f0fcc359408587f600ba03fc3e9005d01de1fd898c805f00bc04b8085131a026403f873d0ee6262403b83791302029c32b8a83003206e42cc80a1131e1acc3a7820d0b7902661fb802e812f0fbc4c2408587fe00ba03fc0a713122ba403f4077805e0ffc4c683f70032262c053898909aa258c03b86b280d30fdc00c402f80d200fc0538989037200bc4c08ce50a2e1cfc537807f931a029c4c481b915760aa4237898b131e) (q (ReplayFast.packedGroup 6 0x440018001069a0b3405e803109aa2b3431880650046004c01b400b80020b9401580010022000c00b8005059a0bdc01e804905ca2b34318864b038a0d34187809b0a42002c0098137020a046400784710006012400f89690151002e00080110006001417b803d009211c4000801100060d3400e84d5004500160018001001609ec17c8015000a007400d805500190056000800b0162010a005c00b002a002613f826b04fa002200ac003002a0114356401580020b3c1d240118006011a007c0470c9e00b401480210bb20512002c005007e000402380cd004a009c172802d001e093a006c2c1171d0006006802f000600040238011002a35541c4803a802b000c0178d81008100461ff801104f600fc001802f00de0aec01a40118006011c0088023002a0e9415682d109aa00ea00ac003041a00e402a8034800b001400a4049800a013a020c005008100060028000808f00140414045800a1e0a021c005010d00ae002802a807b0014467403b800a03ba01cc0050c0900de002821c806b00140ae4033800a24c2018c005126500b60028914805300144964027800a1f8a012c0050fc10086002890c803f0014489401d800a24ba00dc00511090066002809480270b2413a84fc801304e41a880b9095e03b40128010800b0bd400b80050602002417f801307ea006c11e81e1051208cc137802f07f600641d388170c8a1d1c60681630039006e1d28013800a09fc1fa803280130ffc002c031000a002410081e7005e02dc010801f0036052415d82bd0026148404d831d0be100260028031005e02dc15e820103ce0ff402383010011001601882ad000a080412183a5055a08f43b6801b03c6078401482ed05fe009c01780210292036c180826f05760af42f181f90cba363409d8cb500e6232c28f809d0dda23041a582b8800b00c405b83f707fa0ab4002802f06020e9415782bd03c608cc3ff802d1a5a171c4b5403384f612bc1a8803b017100c6018801704861ab45c78139178e0a243568c4700c630e2018c01704f612bc121813904f600441a8803104fe02e2018c27b004a09ac0764009848e0022002c46d000900b605f8004805701f4002402980ae0012013c6c70009008e0118c008023008c5c14009800a00446c086ed02620024030402383ba0e9413e827f0006077405c80f515620d42003c00b000e05b200fc02f045e00fa004c6cd04990016002800312150016011893f00b603cc004803f019a250c02a801f01e2001417e8945086600f41fa893a801300141a680f3003e03c4011893f1286016c26a87e90fce06ac00183f700ca20344b1893b0a3a15dc2ba800880470fec4a1812900b6135400389450c9e03cc5a483e91279007e002800305f6242a002c05b000a00bc07981b707fa00fc15d80f900aa1bc435383e91aee24f2002c05b001604e401780f3036e197400f893f0e3203c40118943016e00140254023927e0dc415d83ff007d007e00f802f01e6253c0118951004e0aec1ff888c804f0dc44a74023805e03cc0db84d5057a019200fc02f01e606dc181893f01e2007c4a184d5057a0dac5ae803f07de24f200fc3f50d0a24ea00bc28709c100361fd83fd00060ddc03b801f07fa0fcc23b8019012204bc00682ff01a500564438015021d003e09d864f0866003a00ac933019a24c2009c8cb000e230a007c00f01be0cd2007c4730e76177c0dc804d01c634da004c4310ae216ec5b587610a3632fa003c3f307fa000c1fd83e906020be40114003844a002400a8017000601140154003800e000c007802d084d003e00481390ada017a001c007004e1a94009827d084a000c1e680188007001c00486ab0272003c2d986fb0e0e29dc00a80510516109c06080030bee00cc0ac8053008601fc28f84070115009e003877d0272009c0918dd104d6001c09c8039004e048c6e886ab04fe00942134027807e00261fb80290012001c00c8027005a01b4213402d84fe00ae00383a4805301a40148009044a0eb404781410606019c40b4029844a009c00385ab001204e401483f7028200641de82288053001c0744009844a059c0138007026608242124007850e0a24003822504f62f1c6238c39005209bc6158009065d00a6003827b18722ebc144800704f6311c5e38cb30df61b4c5618029002a08941378c2b065e09840a882d7060e3434005813904560162014c28904f6009c09c8121000e2f1c6238c39096204fc615805d022d009e1fe800a800f001c00583fd0091001e0138797004e001c144826f02721e7c0bb8123005a2f5c5e2807b17a1009e003826f0512009c09c802b18a230b45c884b1005200c440b8c4b0bee088a018c007044a0502015c00704de0a2401384a7041a00aa013c289027208945bf8bc917ae2f140168555067e05045e84007804e0a24003803504de08340158b90804f0a1c5e9820d16fd001e013800704de00aa003c06b004e04e406e826f000e00c45db40078b661c1401b8079000d00ae5c6814b1739009e09c802b0d562e446268bb118a2009c13785bb185a240c3b582870d3e2f2409180fe80d7048c5c8826f171a052c1448b9c80a3007c035826f07fe01ac13d8071188e06040288b9c80e301ac13d85b1027201d461c8c2d050e2f2439680c700be01c43b5869f019e2e4203ac075027101c6258807080eb) (ReplayFast.packedGroup 1 0xe000413d80088003000c68680008007000c00c80030002001416680bd05ee00f4024800b0066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20056 : (runProg 6 (evenMask 217) (s20056,get4 s20056 0) p20056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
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
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h20 h24 h38 h88 h90 h94 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20056 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4468,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z978 20),(R Z5970 u68 68),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u108 Z2291 108),(R (R (R Z7212 u24 24) u88 88) u116 116),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R Z3203 u30 30)⟩,⟨⟨Z275,Z4941,Z275,Z275⟩,⟨(R u90 Z1328 90),Z6186,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u49 Z2511 49),Z3325⟩,⟨⟨(R u90 Z505 90),Z5188,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z6454 u98 98),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,(R Z2778 u38 38),Z3637⟩,⟨⟨(R u15 Z732 15),(R (R Z5717 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6749 u68 68),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R Z2991 u26 26),Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4605 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1074,(R Z6008 u68 68),Z1074,Z1074⟩,⟨Z2348,(R (R (R Z7401 u24 24) u88 88) u98 98),Z2348,Z2348⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z318 15),Z5000,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1387,(R Z6223 u116 116),Z1387,Z1387⟩,(R u113 Z2537 113),Z3420⟩,⟨⟨Z565,(R (R Z5384 u38 38) u102 102),Z565,Z565⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6555 u98 98),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u63 Z2815 63),Z3716⟩,⟨⟨(R u79 Z753 79),Z5747,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2121,(R Z6870 u68 68),Z2121,Z2121⟩,(R u127 Z3045 127),(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4720,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1121,Z6079,Z1121,Z1121⟩,⟨Z2380,(R (R Z7508 u24 24) u88 88),Z2380,Z2380⟩,(R u127 Z3257 127)⟩,⟨⟨(R u104 Z394 104),Z5045,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u20 Z1414 20),Z6348,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u113 Z2576 113),Z3495⟩,⟨⟨(R u79 Z645 79),(R (R Z5478 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,(R Z6600 u99 99),Z1783,Z1783⟩,(R Z2881 u24 24),Z3762⟩,⟨⟨(R u79 Z787 79),(R (R Z5806 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2156,(R (R Z7054 u24 24) u88 88),Z2156,Z2156⟩,(R Z3094 u44 44),Z4120⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4857,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),Z6140,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7564 u24 24) u88 88) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨Z463,(R (R Z5139 u38 38) u102 102),Z463,Z463⟩,⟨(R u94 Z1482 94),(R (R Z6395 u24 24) u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u49 Z2717 49),Z3589⟩,⟨⟨(R Z697 u30 30),(R (R Z5621 u38 38) u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1922 u102 102),(R Z6691 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2952 113),Z3830⟩,⟨⟨(R u90 Z907 90),Z5848,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u108 Z2218 108),(R Z7133 u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3153 127),Z4305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4512,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z985 20),(R (R (R Z5976 u24 24) u68 68) u88 88),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2318,(R (R Z7254 u98 98) u116 116),Z2318,Z2318⟩,(R u94 Z3213 94)⟩,⟨⟨Z294,Z4955,Z294,Z294⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z6196 u98 98),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,(R u113 Z2525 113),Z3372⟩,⟨⟨(R u15 Z517 15),Z5315,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6464,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2792,Z3644⟩,⟨⟨(R u15 Z741 15),(R (R Z5721 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2084,(R Z6775 u68 68),Z2084,Z2084⟩,Z3002,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4620 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1083,(R Z6022 u68 68),Z1083,Z1083⟩,⟨Z2354,(R (R Z7410 u24 24) u88 88),Z2354,Z2354⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z334 79),Z5009,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1392,Z6232,Z1392,Z1392⟩,(R u49 Z2542 49),Z3436⟩,⟨⟨(R Z588 u44 44),(R (R Z5388 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1659,(R Z6564 u98 98),Z1659,Z1659⟩,Z2829,Z3724⟩,⟨⟨(R u15 Z759 15),Z5751,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2134,(R (R Z6903 u24 24) u88 88),Z2134,Z2134⟩,(R u127 Z3057 127),Z4064⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4749,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z6102,Z1148,Z1148⟩,⟨Z2393,(R (R (R Z7525 u24 24) u88 88) u98 98),Z2393,Z2393⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z415 1),Z5055,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1426,(R (R (R Z6363 u24 24) u88 88) u98 98),Z1426,Z1426⟩,(R u49 Z2597 49),Z3527⟩,⟨⟨(R u79 Z657 79),Z5487,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),Z6616,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2885 u24 24) u40 40),Z3767⟩,⟨⟨(R u79 Z794 79),(R (R Z5810 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2169,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2169,Z2169⟩,(R u108 Z3100 108),Z4144⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4873 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,Z6156,Z1287,Z1287⟩,⟨Z2454,(R Z7651 u98 98),Z2454,Z2454⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z482 u26 26),Z5147,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 Z1529 94),Z6404,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u113 Z2732 113),Z3596⟩,⟨⟨Z712,Z5639,Z712,Z712⟩,⟨Z1990,(R Z6703 u116 116),Z1990,Z1990⟩,(R u113 Z2958 113),Z3847⟩,⟨⟨(R u20 Z922 20),Z5869,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7169,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u127 Z3166 127),(R (R Z4335 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4520 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R (R Z5990 u68 68) u98 98),Z1025,Z1025⟩,⟨Z2328,(R (R Z7307 u24 24) u88 88),Z2328,Z2328⟩,Z3220⟩,⟨⟨(R Z298 u102 102),(R (R Z4982 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1341,Z6204,Z1341,Z1341⟩,(R u113 Z2529 113),Z3392⟩,⟨⟨(R u15 Z531 15),Z5352,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6490,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2802 u102 102),Z3651⟩,⟨⟨(R u79 Z745 79),Z5725,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2104,(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),Z2104,Z2104⟩,(R u90 Z3009 90),Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4676,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1102 u24 24) u30 30),Z6031,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2361,(R (R Z7497 u24 24) u88 88),Z2361,Z2361⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5022 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1400,Z6298,Z1400,Z1400⟩,(R u49 Z2546 49),Z3456⟩,⟨⟨(R u108 Z604 108),Z5414,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6572 u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2841 127),Z3742⟩,⟨⟨(R u15 Z763 15),(R (R Z5792 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2142,(R (R (R Z6949 u24 24) u88 88) u98 98),Z2142,Z2142⟩,Z3071,(R (R Z4088 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4788,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R Z1176 u88 88),Z6120,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2398 u102 102),(R (R (R Z7530 u24 24) u88 88) u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z437 65),Z5086,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1436 90),(R (R Z6372 u24 24) u88 88),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2652,Z3542⟩,⟨⟨Z671,Z5508,Z671,Z671⟩,⟨Z1891,Z6624,Z1891,Z1891⟩,Z2912,Z3813⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5814 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2181,(R (R Z7091 u24 24) u88 88),Z2181,Z2181⟩,(R u108 Z3116 108),Z4168⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4905,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6168,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2477 u44 44),(R Z7758 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3300 127)⟩,⟨⟨Z486,(R (R Z5160 u38 38) u102 102),Z486,Z486⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6418,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u113 Z2744 113),Z3616⟩,⟨⟨(R u94 Z716 94),Z5659,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 Z2006 104),(R Z6714 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2968,Z3859⟩,⟨⟨(R Z964 u84 84),Z5882,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2278 108),(R Z7185 u116 116),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3185,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4592 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1053,(R (R Z5995 u68 68) u99 99),Z1053,Z1053⟩,⟨Z2343,(R (R Z7319 u24 24) u88 88),Z2343,Z2343⟩,Z3224⟩,⟨⟨(R u15 Z305 15),Z4991,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1375,Z6218,Z1375,Z1375⟩,(R u113 Z2533 113),Z3399⟩,⟨⟨(R u79 Z545 79),Z5369,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1606,(R Z6537 u98 98),Z1606,Z1606⟩,Z2806,Z3686⟩,⟨⟨(R u79 Z749 79),Z5734,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2109,(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),Z2109,Z2109⟩,(R u63 Z3024 63),Z3976⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1110 94),(R (R Z6048 u24 24) u88 88),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2370 u38 38),(R (R (R Z7502 u24 24) u88 88) u98 98),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5026 u38 38) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1404,(R Z6314 u99 99),Z1404,Z1404⟩,(R u49 Z2550 49),Z3467⟩,⟨⟨Z618,Z5462,Z618,Z618⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6591 u99 99) u116 116),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2855,Z3758⟩,⟨⟨(R u15 Z767 15),(R (R Z5800 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2146,(R (R Z6957 u24 24) u88 88),Z2146,Z2146⟩,Z3084,Z4104⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4804 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1235,(R Z6132 u98 98),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7556 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z452 65),Z5123,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1468 u30 30),(R (R Z6388 u24 24) u88 88),(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R u49 Z2701 49),Z3572⟩,⟨⟨Z689,Z5605,Z689,Z689⟩,⟨(R Z1896 u38 38),(R Z6663 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u49 Z2932 49),Z3823⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5824,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2210 u44 44),(R Z7108 u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3128 63),Z4188⟩⟩,⟨⟨⟨Z261,Z4918,Z261,Z261⟩,⟨(R u90 Z1324 90),(R (R Z6178 u24 24) u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2492 108),(R Z7783 u99 99),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3320⟩,⟨⟨(R u90 Z499 90),(R (R Z5164 u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z6438 u116 116),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,Z2764,Z3620⟩,⟨⟨(R u15 Z727 15),(R (R Z5679 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z6721 u68 68) u98 98),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z2986,Z3864⟩,⟨⟨Z969,(R Z5959 u68 68),Z969,Z969⟩,⟨(R u108 Z2284 108),(R (R (R Z7205 u24 24) u88 88) u98 98),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3198,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4480 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z979 20),(R (R (R Z5973 u24 24) u68 68) u88 88),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2295,(R (R Z7213 u24 24) u88 88),Z2295,Z2295⟩,Z3208⟩,⟨⟨Z276,(R (R Z4943 u38 38) u102 102),Z276,Z276⟩,⟨(R u90 Z1329 90),Z6188,(R u90 Z1329 90),(R u90 Z1329 90)⟩,(R u49 Z2518 49),Z3327⟩,⟨⟨Z507,Z5190,Z507,Z507⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z6455 u98 98),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,Z2781,Z3639⟩,⟨⟨(R u15 Z733 15),(R (R Z5718 u38 38) u102 102),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z2992,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4608 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R Z6014 u68 68),Z1075,Z1075⟩,⟨Z2349,(R (R Z7407 u24 24) u88 88),Z2349,Z2349⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5003 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,Z6226,Z1388,Z1388⟩,(R u113 Z2538 113),Z3432⟩,⟨⟨Z579,(R (R Z5385 u38 38) u102 102),Z579,Z579⟩,⟨(R u94 Z1644 94),(R Z6556 u98 98),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u63 Z2820 63),Z3718⟩,⟨⟨(R u79 Z754 79),Z5748,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2130,(R (R Z6878 u68 68) u116 116),Z2130,Z2130⟩,(R u127 Z3049 127),Z4028⟩⟩,⟨⟨⟨Z88,Z4733,Z88,Z88⟩,⟨(R u94 Z1122 94),Z6087,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2381,(R (R (R Z7509 u24 24) u88 88) u116 116),Z2381,Z2381⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z5052,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1421 90),(R (R Z6353 u24 24) u88 88),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R (R Z2593 u98 98) u116 116),Z3496⟩,⟨⟨(R u79 Z646 79),(R (R Z5479 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1786 u36 36),Z6607,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R Z2882 u24 24) u40 40),Z3763⟩,⟨⟨(R u79 Z789 79),(R (R Z5807 u38 38) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z2163 108),(R (R Z7068 u24 24) u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z3095 u44 44),Z4128⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4869 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1262 90),Z6147,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7565 u24 24) u88 88) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨Z470,Z5144,Z470,Z470⟩,⟨Z1499,(R (R Z6396 u24 24) u88 88),Z1499,Z1499⟩,(R u49 Z2719 49),Z3591⟩,⟨⟨(R u94 Z705 94),(R (R Z5623 u38 38) u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1923,Z6695,Z1923,Z1923⟩,(R u113 Z2953 113),Z3831⟩,⟨⟨(R u90 Z908 90),Z5849,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u108 Z2219 108),(R Z7136 u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3154 127),Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4517 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z986 20),(R Z5978 u68 68),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2321,(R Z7256 u98 98),Z2321,Z2321⟩,Z3217⟩,⟨⟨(R Z295 u102 102),(R (R Z4957 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z6198 u99 99),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R u113 Z2526 113),Z3375⟩,⟨⟨(R u15 Z518 15),(R (R Z5318 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6472,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2794,Z3645⟩,⟨⟨(R u79 Z742 79),(R (R Z5722 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2095,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2095,Z2095⟩,(R u90 Z3004 90),Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4628,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1086,(R Z6023 u68 68),Z1086,Z1086⟩,⟨Z2355,(R (R Z7489 u24 24) u88 88),Z2355,Z2355⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z335 79),Z5010,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1393,(R (R Z6238 u24 24) u88 88),Z1393,Z1393⟩,(R u49 Z2543 49),Z3437⟩,⟨⟨(R Z590 u44 44),(R (R Z5389 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6566 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2834 127),Z3733⟩,⟨⟨(R u15 Z760 15),Z5752,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2135,(R (R Z6932 u24 24) u88 88),Z2135,Z2135⟩,(R u127 Z3062 127),Z4072⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4757,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),(R (R Z6115 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2395 u102 102),(R (R (R Z7527 u24 24) u88 88) u98 98),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3264⟩,⟨⟨(R u1 Z423 1),Z5056,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1427,(R (R (R Z6364 u24 24) u88 88) u98 98),Z1427,Z1427⟩,(R u113 Z2633 113),Z3528⟩,⟨⟨(R u79 Z659 79),Z5492,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R Z6619 u116 116),Z1871,Z1871⟩,(R u104 Z2888 104),Z3769⟩,⟨⟨Z810,(R (R Z5811 u38 38) u102 102),Z810,Z810⟩,⟨(R u108 Z2174 108),(R (R (R Z7086 u24 24) u88 88) u99 99),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u108 Z3107 108),(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4874 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z6159 u116 116),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2470,Z7677,Z2470,Z2470⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z483 u26 26),(R (R Z5157 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 Z1530 94),(R Z6411 u98 98),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u113 Z2733 113),Z3613⟩,⟨⟨(R u94 Z713 94),Z5648,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1993,(R Z6706 u116 116),Z1993,Z1993⟩,Z2961,Z3848⟩,⟨⟨Z937,Z5870,Z937,Z937⟩,⟨(R u108 Z2275 108),(R (R Z7174 u24 24) u88 88),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3175,(R (R Z4336 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4541,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5991 u68 68) u98 98),Z1046,Z1046⟩,⟨Z2331,(R (R Z7308 u24 24) u88 88),Z2331,Z2331⟩,(R u94 Z3221 94)⟩,⟨⟨(R Z299 u102 102),Z4987,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1357,Z6210,Z1357,Z1357⟩,(R u113 Z2530 113),Z3394⟩,⟨⟨(R u79 Z539 79),Z5359,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6492,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2803 u102 102),Z3661⟩,⟨⟨(R u79 Z746 79),Z5728,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2105,(R (R (R Z6798 u24 24) u68 68) u88 88),Z2105,Z2105⟩,(R u90 Z3010 90),Z3894⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1107 94),Z6035,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2364,(R (R (R Z7498 u24 24) u88 88) u116 116),Z2364,Z2364⟩,(R u127 Z3250 127)⟩,⟨⟨Z349,(R (R Z5023 u38 38) u102 102),Z349,Z349⟩,⟨Z1401,Z6302,Z1401,Z1401⟩,(R u49 Z2547 49),Z3458⟩,⟨⟨(R u108 Z607 108),Z5417,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6579 u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2847 127),Z3745⟩,⟨⟨(R u15 Z764 15),(R (R Z5797 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2143,(R (R Z6951 u24 24) u88 88),Z2143,Z2143⟩,Z3073,Z4092⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4790 u38 38) u102 102),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R Z1177 u88 88),Z6122,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2399 u102 102),(R (R (R Z7543 u24 24) u88 88) u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5093 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1439,(R (R Z6379 u24 24) u88 88),Z1439,Z1439⟩,(R u20 Z2662 20),Z3553⟩,⟨⟨Z676,(R (R Z5589 u38 38) u102 102),Z676,Z676⟩,⟨(R Z1892 u38 38),Z6628,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u49 Z2920 49),Z3816⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5815 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2187 u98 98),(R (R (R Z7092 u24 24) u88 88) u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R Z3119 u116 116),Z4172⟩⟩,⟨⟨⟨Z244,Z4910,Z244,Z244⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6174,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2478 u40 40),(R Z7765 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3316⟩,⟨⟨(R u90 Z488 90),(R (R Z5161 u38 38) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u94 Z1536 94),Z6420,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u113 Z2745 113),Z3617⟩,⟨⟨(R u94 Z717 94),Z5660,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 Z2007 104),(R Z6716 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2976,Z3860⟩,⟨⟨(R Z965 u84 84),(R Z5954 u68 68),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z7188 u24 24) u88 88),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3188,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4596 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R Z5998 u68 68),Z1070,Z1070⟩,⟨Z2344,(R Z7340 u116 116),Z2344,Z2344⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z4993 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,Z6219,Z1376,Z1376⟩,(R u113 Z2534 113),Z3412⟩,⟨⟨(R u79 Z550 79),Z5371,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6539 u98 98),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u63 Z2808 63),Z3697⟩,⟨⟨(R u79 Z750 79),Z5735,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2110,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2110,Z2110⟩,(R u63 Z3025 63),Z3980⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1111 94),Z6055,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2371,(R (R (R Z7503 u24 24) u88 88) u99 99),Z2371,Z2371⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5027 u38 38) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1411 20),Z6328,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u49 Z2551 49),Z3488⟩,⟨⟨(R u15 Z621 15),(R (R Z5474 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6594 u99 99),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2859,Z3759⟩,⟨⟨(R u15 Z768 15),(R (R Z5801 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2153,(R (R Z6958 u24 24) u88 88),Z2153,Z2153⟩,Z3086,Z4108⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4840 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1251,(R Z6135 u99 99),Z1251,Z1251⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7561 u24 24) u88 88) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨Z455,Z5124,Z455,Z455⟩,⟨(R Z1470 u30 30),(R (R (R Z6390 u24 24) u88 88) u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u49 Z2706 49),Z3575⟩,⟨⟨(R Z692 u30 30),Z5606,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1918 u102 102),Z6667,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2940 113),Z3826⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5828,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2211 u44 44),Z7112,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u63 Z3140 63),Z4264⟩⟩,⟨⟨⟨Z268,Z4919,Z268,Z268⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z6180 u24 24) u88 88),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z7793 u99 99),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3321⟩,⟨⟨(R u90 Z501 90),Z5166,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u94 Z1540 94),Z6444,(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2768,Z3632⟩,⟨⟨(R u15 Z728 15),Z5691,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6730 u68 68),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R Z2988 u26 26),Z3866⟩,⟨⟨(R u20 Z972 20),(R Z5960 u68 68),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R (R Z7206 u24 24) u88 88) u99 99),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R Z3199 u30 30),Z4456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z980 20),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2300,(R (R Z7214 u24 24) u88 88),Z2300,Z2300⟩,Z3211⟩,⟨⟨Z284,Z4948,Z284,Z284⟩,⟨(R u90 Z1330 90),(R Z6194 u98 98),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u49 Z2520 49),Z3352⟩,⟨⟨Z512,Z5191,Z512,Z512⟩,⟨(R u94 Z1546 94),(R Z6456 u98 98),(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2783,Z3641⟩,⟨⟨(R u15 Z735 15),(R (R Z5719 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6760 u68 68),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u90 Z2995 90),Z3876⟩⟩,⟨⟨⟨Z35,(R (R Z4612 u38 38) u102 102),Z35,Z35⟩,⟨Z1076,(R Z6015 u68 68),Z1076,Z1076⟩,⟨Z2351,(R (R (R Z7408 u24 24) u88 88) u116 116),Z2351,Z2351⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z328 79),Z5004,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1389,Z6227,Z1389,Z1389⟩,(R u113 Z2540 113),Z3433⟩,⟨⟨Z586,(R (R Z5386 u38 38) u102 102),Z586,Z586⟩,⟨(R u94 Z1645 94),(R (R Z6558 u98 98) u116 116),(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u63 Z2824 63),Z3719⟩,⟨⟨(R u79 Z757 79),Z5749,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2131,Z6884,Z2131,Z2131⟩,(R u127 Z3050 127),Z4036⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4740,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1125 u88 88),(R Z6091 u116 116),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2384,(R (R Z7510 u24 24) u88 88),Z2384,Z2384⟩,(R u127 Z3260 127)⟩,⟨⟨Z406,Z5053,Z406,Z406⟩,⟨(R u90 Z1423 90),(R (R Z6354 u24 24) u88 88),(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2594,Z3517⟩,⟨⟨(R u79 Z647 79),(R (R Z5480 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1787 u36 36),Z6608,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2883 u24 24) u40 40),Z3764⟩,⟨⟨(R u79 Z790 79),(R (R Z5808 u38 38) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u108 Z2165 108),(R (R Z7082 u24 24) u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R Z3096 u44 44),Z4132⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4870 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1265 90),Z6148,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7566 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨Z472,Z5145,Z472,Z472⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z6399 u24 24) u88 88),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R u113 Z2727 113),Z3593⟩,⟨⟨(R u94 Z707 94),Z5634,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1977,Z6697,Z1977,Z1977⟩,(R u113 Z2955 113),Z3832⟩,⟨⟨(R Z913 u84 84),Z5850,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2241 u99 99),Z7159,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u127 Z3162 127),Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4518 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z990 20),(R Z5982 u68 68),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2326,(R Z7287 u116 116),Z2326,Z2326⟩,(R u94 Z3218 94)⟩,⟨⟨(R Z296 u102 102),Z4965,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u90 Z1334 90),(R Z6199 u99 99),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u113 Z2527 113),Z3378⟩,⟨⟨(R u15 Z519 15),Z5350,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6479,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2800 u102 102),Z3647⟩,⟨⟨(R u79 Z743 79),(R (R Z5723 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2096,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2096,Z2096⟩,(R u90 Z3006 90),Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4636,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R Z6026 u68 68),Z1095,Z1095⟩,⟨Z2358,(R (R (R Z7491 u24 24) u88 88) u98 98),Z2358,Z2358⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z340 79),Z5011,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R (R Z6294 u24 24) u88 88),Z1394,Z1394⟩,(R u49 Z2544 49),Z3452⟩,⟨⟨(R u108 Z595 108),Z5406,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6568 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2837 127),Z3735⟩,⟨⟨(R u15 Z761 15),(R (R Z5789 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2136,(R (R Z6946 u24 24) u88 88),Z2136,Z2136⟩,(R u127 Z3063 127),Z4080⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4759 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R (R Z6116 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2396 u102 102),(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z426 1),Z5075,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1432 90),(R (R (R Z6368 u24 24) u88 88) u99 99),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u113 Z2635 113),Z3536⟩,⟨⟨(R u79 Z660 79),Z5504,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1885,Z6622,Z1885,Z1885⟩,(R u104 Z2899 104),Z3773⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5812 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2175 108),(R (R Z7087 u24 24) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u108 Z3109 108),Z4160⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4875 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1317 90),Z6163,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7685 u116 116),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z484 u26 26),(R (R Z5158 u38 38) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z6412 u98 98),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,(R u113 Z2738 113),Z3614⟩,⟨⟨(R u94 Z714 94),Z5649,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z2001 u40 40),Z6712,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2965,Z3854⟩,⟨⟨Z960,Z5871,Z960,Z960⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7176,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3177,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4543,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1048,(R (R Z5992 u68 68) u98 98),Z1048,Z1048⟩,⟨Z2338,(R (R (R Z7310 u24 24) u88 88) u98 98),Z2338,Z2338⟩,(R u94 Z3222 94)⟩,⟨⟨Z300,Z4988,Z300,Z300⟩,⟨Z1366,Z6211,Z1366,Z1366⟩,(R u113 Z2531 113),Z3395⟩,⟨⟨(R u79 Z543 79),Z5361,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6535 u98 98) u99 99),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2804 u102 102),Z3665⟩,⟨⟨(R u79 Z747 79),Z5730,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2107,(R (R (R Z6800 u24 24) u68 68) u88 88),Z2107,Z2107⟩,Z3012,Z3902⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R (R Z6046 u24 24) u88 88),Z1108,Z1108⟩,⟨Z2367,(R (R Z7499 u24 24) u88 88),Z2367,Z2367⟩,(R u127 Z3251 127)⟩,⟨⟨Z353,(R (R Z5024 u38 38) u102 102),Z353,Z353⟩,⟨(R u20 Z1402 20),Z6304,(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u49 Z2548 49),Z3460⟩,⟨⟨(R u108 Z610 108),(R (R Z5455 u38 38) u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6587 u99 99),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2850 127),Z3746⟩,⟨⟨(R u15 Z765 15),(R (R Z5798 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2144,(R (R Z6955 u24 24) u88 88),Z2144,Z2144⟩,Z3075,Z4098⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4795,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1179 u88 88),Z6124,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2400 u102 102),(R (R Z7553 u24 24) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),Z5101,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1445 u84 84),(R (R Z6380 u24 24) u88 88),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u20 Z2665 20),Z3559⟩,⟨⟨Z684,(R (R Z5599 u38 38) u102 102),Z684,Z684⟩,⟨(R Z1893 u38 38),Z6659,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u49 Z2921 49),Z3817⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5816 u38 38) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2189,(R (R Z7093 u24 24) u88 88),Z2189,Z2189⟩,Z3124,Z4176⟩⟩,⟨⟨⟨Z247,(R (R Z4912 u38 38) u102 102),Z247,Z247⟩,⟨(R u90 Z1322 90),Z6176,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7766 u98 98) u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3317⟩,⟨⟨Z496,(R (R Z5162 u38 38) u102 102),Z496,Z496⟩,⟨(R u94 (R u90 Z1537 90) 94),Z6426,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,Z2750,Z3618⟩,⟨⟨Z719,Z5661,Z719,Z719⟩,⟨(R Z2029 u99 99),(R (R (R Z6717 u24 24) u68 68) u88 88),(R Z2029 u99 99),(R Z2029 u99 99)⟩,Z2977,Z3861⟩,⟨⟨(R Z966 u84 84),(R Z5955 u68 68),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z7202 u24 24) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3191,(R (R Z4436 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4600 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1071,(R Z6000 u68 68),Z1071,Z1071⟩,⟨Z2345,(R Z7392 u116 116),Z2345,Z2345⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z309 15),Z4998,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,Z6220,Z1381,Z1381⟩,(R u113 Z2535 113),Z3417⟩,⟨⟨(R u79 Z555 79),(R (R Z5382 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6540 u98 98),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R u63 Z2811 63),Z3699⟩,⟨⟨(R u79 Z751 79),Z5736,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2115,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2115,Z2115⟩,(R u63 Z3036 63),Z3992⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1119 94),(R Z6063 u98 98),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2377,(R (R Z7504 u24 24) u88 88),Z2377,Z2377⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5028 u38 38) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1412 20),Z6336,(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u113 Z2572 113),Z3489⟩,⟨⟨(R u15 Z622 15),(R (R Z5475 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1736 u36 36),(R Z6595 u99 99),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2860,Z3760⟩,⟨⟨(R u79 Z785 79),(R (R Z5802 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2154,Z7023,Z2154,Z2154⟩,(R Z3092 u44 44),Z4112⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4850 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1254,(R Z6136 u99 99),Z1254,Z1254⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7562 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨Z459,Z5126,Z459,Z459⟩,⟨(R Z1471 u30 30),(R (R (R Z6392 u24 24) u88 88) u116 116),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u49 Z2707 49),Z3578⟩,⟨⟨(R Z694 u30 30),(R (R Z5618 u38 38) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1919 u102 102),Z6668,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2943 113),Z3827⟩,⟨⟨Z864,Z5843,Z864,Z864⟩,⟨(R Z2212 u44 44),Z7117,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3151 127),Z4268⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4920,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6182,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z7814,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3323⟩,⟨⟨(R u90 Z502 90),Z5173,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u94 Z1541 94),Z6446,(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2775,Z3633⟩,⟨⟨(R u15 Z730 15),Z5697,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z2066 104),(R Z6731 u68 68),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R Z2989 u26 26),Z3868⟩,⟨⟨(R u20 Z973 20),(R Z5962 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z7207 u24 24) u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R Z3200 u30 30),Z4460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z984 20),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2303,(R Z7235 u116 116),Z2303,Z2303⟩,(R u94 Z3212 94)⟩,⟨⟨Z285,Z4951,Z285,Z285⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z6195 u98 98),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,(R u49 Z2524 49),Z3359⟩,⟨⟨(R u15 Z513 15),Z5192,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1550 94),(R Z6458 u99 99),(R u94 Z1550 94),(R u94 Z1550 94)⟩,Z2790,Z3642⟩,⟨⟨(R u15 Z736 15),(R (R Z5720 u38 38) u102 102),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2083,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2083,Z2083⟩,(R u90 Z2998 90),Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4616 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R (R Z6019 u68 68) u116 116),Z1082,Z1082⟩,⟨Z2352,(R (R Z7409 u24 24) u88 88),Z2352,Z2352⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z331 79),Z5008,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1390,Z6230,Z1390,Z1390⟩,Z2541,Z3434⟩,⟨⟨(R Z587 u44 44),(R (R Z5387 u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1657 u88 88),(R Z6563 u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u63 Z2826 63),Z3722⟩,⟨⟨Z758,Z5750,Z758,Z758⟩,⟨Z2133,(R (R Z6887 u24 24) u88 88),Z2133,Z2133⟩,(R u127 Z3051 127),Z4052⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4742 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,Z6095,Z1129,Z1129⟩,⟨Z2386,(R (R Z7511 u24 24) u88 88),Z2386,Z2386⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z414 1),Z5054,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1424 90),(R (R Z6356 u24 24) u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u49 Z2595 49),Z3524⟩,⟨⟨(R u79 Z648 79),Z5484,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1788 u36 36),Z6615,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2884 u24 24) u40 40),Z3765⟩,⟨⟨(R u79 Z792 79),(R (R Z5809 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 Z2166 108),(R (R Z7083 u24 24) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3097 u44 44),Z4140⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4872 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1277,Z6155,Z1277,Z1277⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7646 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z480 u26 26),Z5146,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 Z1528 94),Z6402,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u113 Z2731 113),Z3595⟩,⟨⟨(R u94 Z711 94),Z5636,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1989,Z6700,Z1989,Z1989⟩,(R u113 Z2956 113),Z3842⟩,⟨⟨Z917,Z5852,Z917,Z917⟩,⟨(R u108 (R u100 Z2270 100) 108),Z7162,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u127 Z3164 127),(R (R Z4333 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4519 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5984 u68 68),Z1023,Z1023⟩,⟨Z2327,(R Z7291 u116 116),Z2327,Z2327⟩,(R u94 Z3219 94)⟩,⟨⟨(R Z297 u102 102),Z4980,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u90 Z1338 90),Z6202,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u113 Z2528 113),Z3380⟩,⟨⟨(R u15 Z525 15),Z5351,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6487,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2801,Z3649⟩,⟨⟨(R u79 Z744 79),(R (R Z5724 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2099,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2099,Z2099⟩,(R u90 Z3007 90),Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4660,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z6028 u68 68),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2360,(R (R Z7495 u24 24) u88 88),Z2360,Z2360⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5021 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1399 20),(R (R Z6296 u24 24) u88 88),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u49 Z2545 49),Z3454⟩,⟨⟨(R u108 Z601 108),Z5413,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6571 u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2840 127),Z3739⟩,⟨⟨(R u15 Z762 15),(R (R Z5791 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2141,(R (R Z6947 u24 24) u88 88),Z2141,Z2141⟩,Z3068,(R (R Z4086 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,Z6118,Z1168,Z1168⟩,⟨Z2397,(R (R (R Z7529 u24 24) u88 88) u98 98),Z2397,Z2397⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5079 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1433 90),(R (R Z6371 u24 24) u88 88),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R (R Z2645 u99 99) u116 116),Z3539⟩,⟨⟨Z669,Z5505,Z669,Z669⟩,⟨Z1886,Z6623,Z1886,Z1886⟩,(R (R Z2907 u88 88) u116 116),Z3810⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5813 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2178 108),(R (R Z7089 u24 24) u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u108 Z3113 108),Z4164⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4899,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6164,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7755 u98 98),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z485 u26 26),(R (R Z5159 u38 38) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z6414 u99 99),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R u113 Z2739 113),Z3615⟩,⟨⟨Z715,(R (R Z5654 u38 38) u102 102),Z715,Z715⟩,⟨Z2003,(R Z6713 u68 68),Z2003,Z2003⟩,Z2966,Z3858⟩,⟨⟨Z961,Z5872,Z961,Z961⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7184,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3182,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1052,(R (R Z5994 u68 68) u99 99),Z1052,Z1052⟩,⟨Z2342,(R (R (R Z7317 u24 24) u88 88) u116 116),Z2342,Z2342⟩,(R u94 Z3223 94)⟩,⟨⟨(R u15 Z302 15),Z4989,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1369,Z6212,Z1369,Z1369⟩,(R u113 Z2532 113),Z3397⟩,⟨⟨(R u79 Z544 79),(R (R Z5364 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6536 u98 98) u99 99),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2805 u102 102),Z3680⟩,⟨⟨(R u79 Z748 79),Z5731,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2108,(R (R (R Z6802 u24 24) u68 68) u88 88),Z2108,Z2108⟩,(R u63 Z3019 63),(R (R Z3938 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4692,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1109,(R (R Z6047 u24 24) u88 88),Z1109,Z1109⟩,⟨(R Z2369 u38 38),(R (R Z7500 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5025 u38 38) u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u20 Z1403 20),(R Z6312 u98 98),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u49 Z2549 49),Z3465⟩,⟨⟨(R Z612 u68 68),Z5460,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6588 u99 99),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u127 Z2852 127),Z3756⟩,⟨⟨(R u15 Z766 15),(R (R Z5799 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2145,(R (R (R Z6956 u24 24) u88 88) u116 116),Z2145,Z2145⟩,Z3082,Z4100⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4798,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1180 u88 88),(R Z6131 u98 98),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2401,(R (R (R Z7554 u24 24) u88 88) u116 116),Z2401,Z2401⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5118 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R (R Z6387 u24 24) u88 88),Z1447,Z1447⟩,Z2700,Z3560⟩,⟨⟨Z686,Z5601,Z686,Z686⟩,⟨(R Z1894 u38 38),Z6660,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u49 Z2926 49),Z3820⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5819,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2209,(R (R Z7094 u24 24) u88 88),Z2209,Z2209⟩,(R u63 Z3127 63),Z4184⟩⟩,⟨⟨⟨Z249,Z4917,Z249,Z249⟩,⟨(R u90 Z1323 90),(R (R Z6177 u24 24) u88 88),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R (R Z7767 u98 98) u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3318⟩,⟨⟨(R u90 Z497 90),(R (R Z5163 u38 38) u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6435,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,Z2753,Z3619⟩,⟨⟨(R u15 Z726 15),(R (R Z5676 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6718 u68 68),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z2979,Z3863⟩,⟨⟨(R Z967 u84 84),(R Z5958 u68 68),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z7203 u24 24) u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3194,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4604 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,(R Z6007 u68 68),Z1072,Z1072⟩,⟨Z2347,(R (R Z7399 u24 24) u88 88),Z2347,Z2347⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z315 15),Z4999,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1382,(R Z6222 u116 116),Z1382,Z1382⟩,(R u113 Z2536 113),Z3418⟩,⟨⟨(R u79 Z557 79),(R (R Z5383 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1629 u30 30),(R Z6548 u98 98),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u63 Z2814 63),Z3703⟩,⟨⟨(R u79 Z752 79),Z5739,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2119,(R (R Z6819 u68 68) u98 98),Z2119,Z2119⟩,(R u63 Z3037 63),Z4000⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1120 94),(R Z6067 u99 99),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2378,(R (R Z7506 u24 24) u88 88),Z2378,Z2378⟩,(R u127 Z3256 127)⟩,⟨⟨(R u104 Z383 104),Z5034,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1413,Z6344,Z1413,Z1413⟩,(R u113 Z2574 113),Z3491⟩,⟨⟨(R u15 Z634 15),(R (R Z5477 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u38 38),(R Z6596 u99 99),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2880 u40 40),Z3761⟩,⟨⟨(R u79 Z786 79),(R (R Z5803 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2155,(R (R Z7039 u24 24) u88 88),Z2155,Z2155⟩,Z3093,Z4116⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4855,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1259 u26 26),Z6139,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7563 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨Z460,(R (R Z5129 u38 38) u102 102),Z460,Z460⟩,⟨(R u94 Z1481 94),(R (R Z6394 u24 24) u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u49 Z2712 49),Z3579⟩,⟨⟨(R Z695 u30 30),(R (R Z5619 u38 38) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1920 u102 102),Z6672,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2946 113),Z3829⟩,⟨⟨(R Z889 u26 26),Z5847,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2214 u44 44),(R Z7131 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3152 127),(R (R Z4280 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4940,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6184,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u49 Z2510 49),Z7839,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3324⟩,⟨⟨(R u90 Z504 90),Z5182,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z6448,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,(R Z2776 u38 38),Z3635⟩,⟨⟨(R u15 Z731 15),Z5703,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R Z2990 u26 26),Z3873⟩,⟨⟨(R u20 Z974 20),(R Z5963 u68 68),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z7211 u24 24) u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R Z3201 u30 30),Z4464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20056 ok20056)
