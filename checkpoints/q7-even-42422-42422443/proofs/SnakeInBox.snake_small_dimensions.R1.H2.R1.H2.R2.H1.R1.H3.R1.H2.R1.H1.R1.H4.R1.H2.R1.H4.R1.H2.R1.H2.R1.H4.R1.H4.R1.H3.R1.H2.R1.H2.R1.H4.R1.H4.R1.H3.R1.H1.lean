import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s31376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 9002812842170206535722) (lf 57349)) (node (lf 127005338443943) (lf 14227865616) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328519691862294538) (lf 954868686601584698) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 1062957277017636932) (lf 7584211023) (lf 7584211023))) (node (node (lf 756688309476966532) (lf 3219847) (lf 882808885621522488) (lf 756688309476966532)) (node (lf 15906218125) (lf 1116994972370796602) (lf 15906218125) (lf 15906218125)) (node (lf 134704738771093) (lf 630578720997998600) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130743) (lf 6272523563778688778248) (lf 16712130743) (lf 16712130743))) (node (node (lf 151734014066692) (lf 107213658783784) (lf 8560262135479863541828) (lf 151734014066692)) (node (lf 1107989974220161190) (lf 8043645193033766928412) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1567320846489067610) (lf 1044912086343999500) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067180253) (lf 7231889365801174908940) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127537679366701088780) (lf 94568200896528) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 1116985074618466344) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1044957720505810986) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 972858889278521364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3490139) (lf 7453367404769078444074) (lf 1597575)) (node (lf 31338833174537) (lf 116558702772252) (lf 31338833174537) (lf 31338833174537)) (node (lf 1941701) (lf 1135023667215827008) (lf 1941701) (lf 1941701)) (node (lf 7852679251) (lf 1044957722384859206) (lf 7852679251) (lf 7852679251))) (node (node (lf 24740957921293) (lf 107212852920336) (lf 990900775847247928) (lf 24740957921293)) (node (lf 3154485265) (lf 136353670168696) (lf 3154485265) (lf 3154485265)) (node (lf 103367511432038939215052822) (lf 882780300131205128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943320) (lf 765686707202113544) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7822122132367603810436) (lf 94565516730412) (lf 9003056054142271029322) (lf 7822122132367603810436)) (node (lf 103916399583387) (lf 9150566931048665137180) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 891794096455729172) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 1044912086343680012) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939732) (lf 864776894657298448) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 837764095133827116) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 1099000916571226162) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 9002893894868871446548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3309923) (lf 9003074050948594499626) (lf 1220741)) (node (lf 90068884532266470469812234) (lf 92369178198056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512453668972421186) (lf 136347495694414) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867109) (lf 1098989367538212938) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973575) (lf 107212853936156) (lf 1099005860212703288) (lf 1140973575)) (node (lf 7583637521) (lf 1135043455740772472) (lf 7583637521) (lf 7583637521)) (node (lf 189124053827673) (lf 1062924286098661384) (lf 189124053827673) (lf 189124053827673)) (node (lf 8389615675) (lf 990866690986672136) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307280507029) (lf 107214866874426) (lf 119307280507029) (lf 119307280507029)) (node (lf 68723839311917) (lf 9150359772062875484200) (lf 68723839311917) (lf 68723839311917)) (node (lf 876611) (lf 1099000914557960212) (lf 876611) (lf 876611)) (node (lf 8658067577) (lf 8707754992490189996044) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 819749693805658128) (lf 1564823) (lf 1564823)) (node (lf 12027736550504384708614) (lf 116559776186412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 129757338239032) (lf 7315742763) (lf 7315742763)) (node (lf 3178809) (lf 765703199876530214) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 9002893911361545863218) (lf 13356032135)) (node (lf 4094009387) (lf 963865987970154542) (lf 4094009387) (lf 4094009387)) (node (lf 8929206032956583854226) (lf 119854284406874) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114389) (lf 1099000919121363032) (lf 16712114389) (lf 16712114389))) (node (node (lf 3422773267) (lf 878296495806578716) (lf 7969939299124273365052) (lf 3422773267)) (node (lf 16443220147) (lf 954857689471877148) (lf 16443220147) (lf 16443220147)) (node (lf 50033349713947) (lf 1004406080392364044) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084797) (lf 8117540244724680163336) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550643867) (lf 117660831187030) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472877) (lf 837761897184313384) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 1044926379995160614) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 9002758786880050085908) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 1116988373152940048) (lf 352291) (lf 352291)) (node (lf 1908933) (lf 9150449847353957941294) (lf 1908933) (lf 1908933)) (node (lf 68727060930605) (lf 1099000917242314812) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260741) (lf 8560136018197622521894) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548869) (lf 3277139) (lf 972870983906426922) (lf 548869)) (node (lf 127005875364007) (lf 119853210615824) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 116560715579450) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 1098986069003329604) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3506557) (lf 1044938474622779448) (lf 5033517067)) (node (lf 3154468879) (lf 105563317600320) (lf 3154468879) (lf 3154468879)) (node (lf 134704470204565) (lf 1004384089891045384) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 8707493781512778776584) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 1116999921246863400) (lf 8707854102468317904964) (lf 10268876947)) (node (lf 35737953558569) (lf 9298023790048298139676) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766869) (lf 1062972117002059788) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224653501) (lf 8560054939110678544396) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86322065875085) (lf 105563317338128) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304800) (lf 6862972516317008347180) (lf 106115624304800) (lf 106115624304800)) (node (lf 7986798663) (lf 882810542271004722) (lf 7986798663) (lf 7986798663)) (node (lf 3178773) (lf 1098959680723943444) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3318163) (lf 8707746001783609655338) (lf 1089541)) (node (lf 7046897705) (lf 85772108431388) (lf 7046897705) (lf 7046897705)) (node (lf 1941645) (lf 1116998268757999680) (lf 1941645) (lf 1941645)) (node (lf 7718199347) (lf 1098987168514957382) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887652997286160605194) (lf 107214061027344) (lf 1044946171204288568) (lf 9887652997286160605194)) (node (lf 7583686697) (lf 117657945636950) (lf 7583686697) (lf 7583686697)) (node (lf 135804116066455) (lf 909832137216704520) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554777) (lf 801715504221143048) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838921751) (lf 878307492130979886) (lf 9002984000946279481426) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 1134992876326748188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695256) (lf 945837291984273428) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105535) (lf 7305757406889440149516) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 774711497837576208) (lf 221199) (lf 221199)) (node (lf 178125514752004) (lf 864785691690139692) (lf 178125514752004) (lf 178125514752004)) (node (lf 13282160193960349040680) (lf 122608700391480) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162411) (lf 8117477200926966628372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3228009) (lf 1062947375842525234) (lf 4764803079)) (node (lf 102815948431499) (lf 819749700382408748) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222074355730) (lf 117661972168790) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1675407238955417700) (lf 1044950569250971730) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5301723143) (lf 107214598766646) (lf 7748515319844572790844) (lf 5301723143)) (node (lf 11289920815357025861650) (lf 7084306414808068325404) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14564384921) (lf 1099000913752653832) (lf 14564384921) (lf 14564384921)) (node (lf 16980599027) (lf 7231970428395444469768) (lf 16980599027) (lf 16980599027))) (node (node (lf 720660063086346376) (lf 117660831105102) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559227) (lf 954858789788827688) (lf 12953559227) (lf 12953559227)) (node (lf 106994141370981130044981282) (lf 1004400584578973734) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 8560262104693537964044) (lf 8658034801) (lf 8658034801))) (node (node (lf 1318945) (lf 116559775629328) (lf 1318945) (lf 1318945)) (node (lf 15503777927) (lf 981879283209945132) (lf 15503777927) (lf 15503777927)) (node (lf 109412288176133265261412394) (lf 1004410481660166204) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359035) (lf 8560090982201348735014) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188959098322862084) (lf 3539315) (lf 9002920932959310135346) (lf 1188959098322862084)) (node (lf 59927477723179) (lf 837769596450062390) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311307530389) (lf 9298276025712291807322) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298276040563618513108) (lf 1062972122370768988) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10403094675) (lf 981891931620196380) (lf 8117540273311982485564) (lf 10403094675)) (node (lf 1548437) (lf 774704905331245084) (lf 1548437) (lf 1548437)) (node (lf 121510733439179) (lf 891817738975625228) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558077) (lf 666609714423037964) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550627467) (lf 119859854573658) (lf 12550627467) (lf 12550627467)) (node (lf 16980091037) (lf 7896071247040891846696) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 1099000915765919782) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 8117333085738890510356) (lf 3293443) (lf 3293443))) (node (node (lf 1876137) (lf 1116992771199516688) (lf 1876137) (lf 1876137)) (node (lf 15637979273) (lf 9298140893534214635566) (lf 15637979273) (lf 15637979273)) (node (lf 13429788193594314407980) (lf 909834889686761540) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211591) (lf 7969885243834116915238) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3539287) (lf 7231970447087142141994) (lf 155659)) (node (lf 1035927981531660455) (lf 136347495825424) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1663117) (lf 1135009369001033786) (lf 1663117) (lf 1663117)) (node (lf 7584211053) (lf 1004413780866187334) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624254603) (lf 3408255) (lf 909834881834975288) (lf 13624254603)) (node (lf 131403384971407) (lf 14228324430) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002017000365523092) (lf 860285394489851912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440393833) (lf 666607515399782408) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86321931657349) (lf 878304193461829676) (lf 9003074065242245660740) (lf 86321931657349)) (node (lf 1405158271937331240) (lf 963886878959517724) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 14832803997) (lf 1004393986301149204) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131228) (lf 7969795157547918180364) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506840682645) (lf 10201333776) (lf 121506840682645) (lf 121506840682645)) (node (lf 140750441922720) (lf 783720900679024684) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638257831) (lf 1004413779524010034) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 7748479269057321205780) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 7969939289228668715050) (lf 1409392645)) (node (lf 15637749927) (lf 783718704340123688) (lf 15637749927) (lf 15637749927)) (node (lf 1062970471896088716) (lf 9298276011418640646208) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443662547) (lf 1004421477716131914) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246859) (lf 13086867472) (lf 990910671452045368) (lf 10537246859)) (node (lf 4362444841) (lf 119856968892506) (lf 4362444841) (lf 4362444841)) (node (lf 9076798002144061472918) (lf 972852292678778888) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360920) (lf 8560090965708674318344) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14429659287) (lf 107214061436974) (lf 9003002018643323879512) (lf 14429659287)) (node (lf 1548349) (lf 6862963506918730334248) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450662432) (lf 990873288056496148) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056383) (lf 8117414146134136815628) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 864783491727163408) (lf 1319055) (lf 1319055)) (node (lf 1745093) (lf 864785692898099244) (lf 1745093) (lf 1745093)) (node (lf 16712016103) (lf 118760074313784) (lf 16712016103) (lf 16712016103)) (node (lf 3326251) (lf 8560262109091584475156) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3506539) (lf 7969840214434912895026) (lf 9597689991)) (node (lf 129204361715851) (lf 116559776514092) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361361107) (lf 119860995424346) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114419) (lf 990910671653404760) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140973581) (lf 14228676760) (lf 8707746011679214305340) (lf 1140973581)) (node (lf 12550824083) (lf 756690505747988508) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026649) (lf 1004393985764278284) (lf 136903762026649) (lf 136903762026649)) (node (lf 16846315739) (lf 8117414143935113560072) (lf 16846315739) (lf 16846315739))) (node (node (lf 972865490711134344) (lf 119860996104282) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107373) (lf 9297942731852075089960) (lf 12685107373) (lf 12685107373)) (node (lf 1876163) (lf 882810541465698342) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 9003001976861882023948) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346513) (lf 1116987273641295888) (lf 4362346513) (lf 4362346513)) (node (lf 15637995717) (lf 1135001672419639340) (lf 15637995717) (lf 15637995717)) (node (lf 15906726059) (lf 1004418178241675324) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 891803990382542886) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188972292932182020) (lf 3277173) (lf 8560262125584258891826) (lf 1188972292932182020)) (node (lf 7315234829) (lf 100065759461430) (lf 7315234829) (lf 7315234829)) (node (lf 134704470319301) (lf 122605479125012) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 1062977062656868447) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 878296496611885096) (lf 8560280145480326545468) (lf 12013756563)) (node (lf 134153036513428) (lf 783712104586002460) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029675162) (lf 909804096918732812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 8559955859918876213260) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 136352529055840) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 9298023796645367906344) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1004410480452206634) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 801722101290909716) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 116561117970448) (lf 1368103) (lf 1368103)) (node (lf 15638143113) (lf 7084387493895012302902) (lf 15638143113) (lf 15638143113)) (node (lf 15906726061) (lf 972885278027612228) (lf 15906726061) (lf 15906726061)) (node (lf 3162443) (lf 8560262118987189125158) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 8560136020396645777450) (lf 1204357)) (node (lf 1384489) (lf 774704908015599644) (lf 1384489) (lf 1384489)) (node (lf 15906611403) (lf 981901279884951616) (lf 15906611403) (lf 15906611403)) (node (lf 13577380161132323242088) (lf 990900776048754758) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 1044942872669356088) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 117661972496470) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587159) (lf 122604673761288) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306077753) (lf 747672308692598792) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108257235077) (lf 963877534184423468) (lf 8560262138778398425162) (lf 117108257235077)) (node (lf 67623924949035) (lf 1117009266290393116) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 1004406080929234964) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 882782497342423052) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730837) (lf 756690501989793808) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 819749697698054188) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1044940128856637490) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 8707709960891962720276) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 8707836073776157229098) (lf 10000343173)) (node (lf 1400875) (lf 116559508078632) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 117654187327566) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 1044946171204460618) (lf 16309182643) (lf 16309182643))) (node (node (lf 11611119757) (lf 13087014928) (lf 1044956066809086008) (lf 11611119757)) (node (lf 7583834157) (lf 136349643374688) (lf 7583834157) (lf 7583834157)) (node (lf 1549304248956297302) (lf 1044940126038065160) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410315186392) (lf 891787497708126216) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14429642887) (lf 107214598160438) (lf 8707908158857985982556) (lf 14429642887)) (node (lf 33539064438813) (lf 7895981175048344272936) (lf 33539064438813) (lf 33539064438813)) (node (lf 827427) (lf 1044916484390510612) (lf 827427) (lf 827427)) (node (lf 1958111) (lf 7969876222341210996748) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 92366493253648) (lf 1269903) (lf 1269903)) (node (lf 56630687883271) (lf 94564443078700) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712016041) (lf 127550328922168) (lf 16712016041) (lf 16712016041)) (node (lf 3277107) (lf 9003001981259928535060) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3260781) (lf 9002857882564526833714) (lf 11208351879)) (node (lf 1053937981860438154) (lf 94568201453612) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410953375891) (lf 136353669906528) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028053) (lf 1044957723592818776) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1812111379) (lf 13087473776) (lf 8707755018878469062716) (lf 1812111379)) (node (lf 133603213598867) (lf 6420241642551826022428) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 105012756152332) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 8707745983091911983112) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 136353669906467) (lf 6107144219) (lf 6107144219)) (node (lf 12953559213) (lf 819747498674798632) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1004418176765280294) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 747678905762365460) (lf 17249018049) (lf 17249018049))) (node (node (lf 12953329821) (lf 116559909863440) (lf 12953329821) (lf 12953329821)) (node (lf 1630345) (lf 7084387489496965791790) (lf 1630345) (lf 1630345)) (node (lf 9224444023324234301610) (lf 1004423675799896124) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 1062940778772758566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325701) (lf 3424633) (lf 9003001997752602951730) (lf 92919001325701)) (node (lf 15906218155) (lf 864793393237590074) (lf 15906218155) (lf 15906218155)) (node (lf 134705007239381) (lf 122609103093823) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986667575) (lf 1099005867393450088) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 864783491928686632) (lf 9003056046445689634876) (lf 1220629)) (node (lf 65424767508531) (lf 9150422815860589019164) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057755) (lf 1004421473555382284) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 7969741114352389636108) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 138551552344176) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 116559507750952) (lf 1581247) (lf 1581247)) (node (lf 1941733) (lf 1004418177033715754) (lf 1941733) (lf 1941733)) (node (lf 3293449) (lf 882786895388934164) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 1135012667535654928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081278475) (lf 9298023804341949300790) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484269) (lf 1004423676336767044) (lf 16980484269) (lf 16980484269)) (node (lf 3293515) (lf 9003056034351061729318) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 90117) (lf 3162451) (lf 846770192461004842) (lf 90117)) (node (lf 100616656707719) (lf 14227996688) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772377291) (lf 864793389479493690) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 1062957271447494724) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3375485) (lf 891816085010481208) (lf 1138699)) (node (lf 1062952877763674252) (lf 1135009370880311354) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134705007206597) (lf 1004379691844468744) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 630578718380752904) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243008891726479364) (lf 92366493253667) (lf 8707836088069808390212) (lf 1243008891726479364)) (node (lf 1107989974220161174) (lf 864776896805077020) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1567305453124927516) (lf 1044957718492545036) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067180221) (lf 7305676342096147333132) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736280084) (lf 95667712540688) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575929) (lf 1116985074618597416) (lf 4362575929) (lf 4362575929)) (node (lf 7047274567) (lf 1062972119015325738) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 990873288056438804) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3178845) (lf 7748515309948968140842) (lf 1204363)) (node (lf 57728185999399) (lf 963856092365504540) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613965) (lf 9150548936441364922432) (lf 1613965) (lf 1613965)) (node (lf 7852679219) (lf 1062958376529264710) (lf 7852679219) (lf 7852679219))) (node (node (lf 80999653353768227677749252) (lf 107213658325008) (lf 1044943972181000248) (lf 80999653353768227677749252)) (node (lf 7583686701) (lf 138552693424252) (lf 7583686701) (lf 7583686701)) (node (lf 119311441748167) (lf 1004410478170505224) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 6936741458422261956616) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 107213927350316) (lf 9003074068540780544074) (lf 1237015)) (node (lf 138001394393259) (lf 1116978477548699676) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 1062926485121597452) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939724) (lf 85769423388688) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 837764096207568940) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 122608163455032) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 8117459186528457113620) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1613957) (lf 3342691) (lf 882803388063350834) (lf 1613957)) (node (lf 102816082665643) (lf 1116985076766146600) (lf 102816082665643) (lf 102816082665643)) (node (lf 12470404365078690807826) (lf 138546787385422) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681444) (lf 1099000918181838922) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 107213659242536) (lf 1099008059235991608) (lf 3154255887)) (node (lf 7583834129) (lf 6346436651858344083484) (lf 7583834129) (lf 7583834129)) (node (lf 14564384981) (lf 1062972116733624328) (lf 14564384981) (lf 14564384981)) (node (lf 8255332443) (lf 1044909887320424456) (lf 8255332443) (lf 8255332443))) (node (node (lf 88520954912905) (lf 116561320345664) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311901) (lf 9297933724652820332584) (lf 68723839311901) (lf 68723839311901)) (node (lf 876579) (lf 860280998456541222) (lf 876579) (lf 876579)) (node (lf 8658067569) (lf 9002902897670079692812) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 837764092583575568) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 1117009267364134956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960523) (lf 134155384815672) (lf 7449960523) (lf 7449960523)) (node (lf 3277113) (lf 7969759143044550311974) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3441009) (lf 9002902918560800620594) (lf 7305658333200028598407)) (node (lf 3020251149) (lf 95667712950318) (lf 3020251149) (lf 3020251149)) (node (lf 8929206034056095482002) (lf 1117012562409160794) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 1044956066809110620) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570256915) (lf 878304192388087836) (lf 8560235109484052758588) (lf 5570256915)) (node (lf 1466517) (lf 7895981168451274506268) (lf 1466517) (lf 1466517)) (node (lf 67626072629275) (lf 882810539720867852) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732019293) (lf 8560262102494514708488) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698127515) (lf 117660831318102) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 9150422822457658785832) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 1062954526560845862) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 765693304271880212) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 1135002771930857488) (lf 417827) (lf 417827)) (node (lf 1613961) (lf 9298023799943902789678) (lf 1613961) (lf 1613961)) (node (lf 13429788193594314408036) (lf 891820491177246788) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293509) (lf 8707709970787567370278) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 90119) (lf 3293523) (lf 990885382684344362) (lf 90119)) (node (lf 127005338427527) (lf 1117012562409111568) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663173) (lf 1117009268303659066) (lf 1663173) (lf 1663173)) (node (lf 16040943791) (lf 1099000917779185732) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3539325) (lf 1062952873400696888) (lf 9597722763)) (node (lf 7449468971) (lf 105563317731392) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 860278797419986952) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577650871) (lf 9002641686692668473352) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108257235091) (lf 1135014319756378152) (lf 9003002007648207601732) (lf 117108257235091)) (node (lf 66524816023607) (lf 963856087936253980) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 1098955282677751820) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527069) (lf 8707628891700623392780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 14228324368) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441922748) (lf 7084333445201925619756) (lf 140750441922748) (lf 140750441922748)) (node (lf 6912794663) (lf 882803389875388466) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 7231970434992514236436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3375457) (lf 9002893906963499352106) (lf 872488965)) (node (lf 7046766601) (lf 1116978479696379932) (lf 7046766601) (lf 7046766601)) (node (lf 15906611397) (lf 1135012667535917120) (lf 15906611397) (lf 15906611397)) (node (lf 111830139851395719213236274) (lf 1099000917913403462) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9887652997285959254020) (lf 107214597963792) (lf 972892974139195448) (lf 9887652997285959254020)) (node (lf 4362461201) (lf 1117010365533585494) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061571270) (lf 909801897895477256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283625) (lf 6936777487219280986120) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893331) (lf 107214061289518) (lf 9003056058540317540434) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 9298275991627431346204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600517664) (lf 1004418175557320724) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056439) (lf 7453331359479384997900) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 783718697226534928) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 954868685662060588) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196222757368004648) (lf 122608834625592) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195179) (lf 9002920916466635718676) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764852231) (lf 3260777) (lf 1098976173398360114) (lf 4764852231)) (node (lf 129204227498123) (lf 837764098891923500) (lf 129204227498123) (lf 129204227498123)) (node (lf 120410953392339) (lf 1117010369560117334) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768868) (lf 1044957723190165586) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 11745222795) (lf 107214867202106) (lf 7969876248729490063420) (lf 11745222795)) (node (lf 12550856883) (lf 954855490448588828) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043033) (lf 666609717040283660) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980599019) (lf 7453331357280361742344) (lf 16980599019) (lf 16980599019))) (node (node (lf 7969714099905612644488) (lf 13087014990) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115557187757) (lf 783718700582027304) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892581) (lf 105014500982822) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 8707836057283482812428) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 963864884028997648) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575395639430) (lf 9298140892434703007788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 891816086688284732) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 9002812839971183280166) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061023700435124228) (lf 3178869) (lf 8560235103986494619698) (lf 9740061023700435124228)) (node (lf 59926403964941) (lf 864791194214334518) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330785989) (lf 138546787516512) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 1099000919389798492) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 107212853477404) (lf 8560262131081817030716) (lf 12013707411)) (node (lf 2007229) (lf 9150359765465805717532) (lf 2007229) (lf 2007229)) (node (lf 138003542139091) (lf 891789698409218060) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889492573) (lf 6936642381429482881036) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698111115) (lf 1117012567442522202) (lf 14698111115) (lf 14698111115)) (node (lf 139100905906333) (lf 864783493874843688) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693637) (lf 122606955462698) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 8560054943508725055508) (lf 3318163) (lf 3318163))) (node (node (lf 1417349) (lf 864793387331960848) (lf 1417349) (lf 1417349)) (node (lf 1908953) (lf 95665028595758) (lf 1908953) (lf 1908953)) (node (lf 13429788191944845590572) (lf 909834883244310596) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227975) (lf 8560199068592405823526) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 7453331375972059414570) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 138546787516432) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832722117) (lf 1135009369001164858) (lf 14832722117) (lf 14832722117)) (node (lf 70926084186217) (lf 1004418178912763974) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476787339) (lf 3441023) (lf 945863679390810168) (lf 11476787339)) (node (lf 855780147877691534) (lf 10201333838) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834291348) (lf 1004400582565707784) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66528440393785) (lf 6936642379230459625480) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537345173) (lf 878307491996762156) (lf 8560262136579375169606) (lf 10537345173)) (node (lf 1405189058732695592) (lf 981901277469032476) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 139103053717661) (lf 1004396185324437524) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131196) (lf 8560090967907697573900) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914654638221) (lf 10201464848) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 9150368781461153497132) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 1004418177570586674) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 7969840197942238478356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 9002956957358282653738) (lf 4630618117)) (node (lf 128104447402121) (lf 819747501359153192) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556295) (lf 117661971955790) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 990902975072010314) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988683) (lf 14228676624) (lf 1044953867785797688) (lf 11610988683)) (node (lf 3020234769) (lf 1117012564556841050) (lf 3020234769) (lf 3020234769)) (node (lf 9076798001593970114710) (lf 1004421473286946824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 9002812823478508863496) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159251) (lf 107214061568046) (lf 8707908156658962727000) (lf 12282159251)) (node (lf 35738222026797) (lf 7084324435803647606824) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 990873288258060308) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 8560136003903971360780) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 116559507161104) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 864785693971841068) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 122610042732600) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162419) (lf 8707836061681529323540) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 8117414167024857743410) (lf 10134560903)) (node (lf 129205167022219) (lf 963864888458526764) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410819158163) (lf 1117012568583372890) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980549875) (lf 1004423677678944344) (lf 16980549875) (lf 16980549875))) (node (node (lf 18143082815497) (lf 117660831645782) (lf 9002893916859104002108) (lf 18143082815497)) (node (lf 16308986035) (lf 756690506821730332) (lf 16308986035) (lf 16308986035)) (node (lf 16711884953) (lf 860280996711710732) (lf 16711884953) (lf 16711884953)) (node (lf 16846315707) (lf 8560136001704948105224) (lf 16846315707) (lf 16846315707))) (node (node (lf 972865490711117960) (lf 14228676704) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12685107357) (lf 6863008542915004121128) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 1004410480183771174) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 8707908114877520871436) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830161) (lf 1135001672419213328) (lf 6509830161) (lf 6509830161)) (node (lf 13356277897) (lf 1116987273641852972) (lf 13356277897) (lf 13356277897)) (node (lf 16040943787) (lf 972880879511134268) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 909818389160460326) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001325703) (lf 3309941) (lf 8707836078174203740210) (lf 92919001325703)) (node (lf 59927477723149) (lf 100065759592502) (lf 59927477723149) (lf 59927477723149)) (node (lf 117112149942421) (lf 122606687084582) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 1062977070374420584) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 878297596123529256) (lf 8707854098070271393852) (lf 14161240211)) (node (lf 1499191) (lf 954865386053386268) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1004413776973873164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 9002677717688710758412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 138551552344160) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 963886879764824104) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 891817740988891178) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 8117369114535909539860) (lf 3211529) (lf 3211529))) (node (node (lf 56628540137479) (lf 105559559241744) (lf 56628540137479) (lf 56628540137479)) (node (lf 1044953874094915720) (lf 954868686333149238) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16980484325) (lf 1004421477313478724) (lf 16980484325) (lf 16980484325)) (node (lf 3195211) (lf 8707836071577133973542) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 8707709972986590625834) (lf 1597573)) (node (lf 3825541159) (lf 837755302798901276) (lf 3825541159) (lf 3825541159)) (node (lf 14832722061) (lf 116561118232640) (lf 14832722061) (lf 14832722061)) (node (lf 1990771) (lf 1004423676470984774) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 13087473699) (lf 1062957271447273528) (lf 1155085)) (node (lf 8781505959233624260750) (lf 119860995752026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 860290892048072712) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305946681) (lf 6936723444023752441864) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14295441557) (lf 981891932693938220) (lf 8707836091368343273546) (lf 14295441557)) (node (lf 94905178124558541550665770) (lf 1135023664799907868) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 882810540257738772) (lf 794719) (lf 794719)) (node (lf 9445872510601273245884) (lf 891789696731381772) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730829) (lf 774704900767711248) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 9150404810258172526636) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1044957721042681906) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 9002857866071852417044) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122437) (lf 3195235) (lf 9003001993354556440618) (lf 1122437)) (node (lf 32438747504683) (lf 963862689435271208) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 1117010363385823310) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1044957722653294666) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907278172292) (lf 13087146000) (lf 1062970465587003448) (lf 774704907278172292)) (node (lf 7583670289) (lf 138548666663008) (lf 7583670289) (lf 7583670289)) (node (lf 189122443157590) (lf 1044909887320743944) (lf 189122443157590) (lf 189122443157590)) (node (lf 1153058410180968664) (lf 909801896486043656) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14429905047) (lf 116561320263734) (lf 9003056064037875679324) (lf 14429905047)) (node (lf 68723570860077) (lf 8043555127638289121320) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 1044957719029415956) (lf 876647) (lf 876647)) (node (lf 1827007) (lf 8560172032700990390284) (lf 1827007) (lf 1827007))) (node (node (lf 1564827) (lf 1116985074618007568) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511682) (lf 963886880033259564) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129425576) (lf 127558314950712) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309875) (lf 8707908119275567382548) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 7969876243231931924530) (lf 13355835527)) (node (lf 1053944578930204810) (lf 1116987275789402156) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8929206034056162730178) (lf 138552693194848) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980582645) (lf 1062968272133914712) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422724115) (lf 136352529318008) (lf 7969903270327254335548) (lf 3422724115)) (node (lf 1089973376620322962) (lf 6715389547731715719196) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 67626206978123) (lf 122604942196748) (lf 67626206978123) (lf 67626206978123)) (node (lf 9298289549712696230074) (lf 8707754990291166740488) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 136353670520952) (lf 6107389979) (lf 6107389979)) (node (lf 12953559197) (lf 9297978760649094119464) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 1004421475300212774) (lf 1925315) (lf 1925315)) (node (lf 141304157634752) (lf 6936723450620822208532) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 12953329817) (lf 981880382318559248) (lf 12953329817) (lf 12953329817)) (node (lf 14564253833) (lf 837765195719196718) (lf 14564253833) (lf 14564253833)) (node (lf 1941613) (lf 1044940129527726140) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 1098969576328593446) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10268778629) (lf 3449251) (lf 8707908135768241799218) (lf 10268778629)) (node (lf 103915460059277) (lf 116560716038202) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510599237781) (lf 122609640030271) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130803) (lf 1099008059235991647) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243008891726479364) (lf 878307491728326696) (lf 9003074060844199149628) (lf 1243008891726479364)) (node (lf 65424767508519) (lf 9297996768450533867548) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555816989) (lf 990868890211549196) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 8560036924712169029644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237020685) (lf 1135043453861691459) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 1117009267095699496) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 1004421475568648234) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 891794094777892884) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120682653817520134) (lf 6443089936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328519692063694914) (lf 1117009268035223606) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135037413930598572) (lf 1044942878508122180) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342667) (lf 7748434245155675324458) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3195219) (lf 882798990016839722) (lf 155653)) (node (lf 127005875314855) (lf 136353669906448) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 864793390553235514) (lf 14698504331) (lf 14698504331)) (node (lf 7449960527) (lf 1062972120760156228) (lf 7449960527) (lf 7449960527))) (node (node (lf 2885787659) (lf 3391869) (lf 972880879511109688) (lf 2885787659)) (node (lf 1433647) (lf 963875883574804544) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 860268901815189512) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 6936606350433440595976) (lf 16577880247) (lf 16577880247))) (node (node (lf 151734483853316) (lf 92366493474856) (lf 9002983993249698086980) (lf 151734483853316)) (node (lf 1107989974220062870) (lf 864776897878818844) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1567320846287716380) (lf 1062954524816015372) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224719085) (lf 7969759128750899150860) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280076) (lf 100065759117328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 1134999473396514856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 1099000916034355242) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 1044916484390191124) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3244381) (lf 8117450191423830261802) (lf 1597579)) (node (lf 57727112241161) (lf 981870490875019292) (lf 57727112241161) (lf 57727112241161)) (node (lf 1941725) (lf 981890278326222912) (lf 1941725) (lf 1941725)) (node (lf 7986896979) (lf 1062958370959122502) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887580933094851559428) (lf 94562496643088) (lf 1062958370958917688) (lf 9887580933094851559428)) (node (lf 4362461225) (lf 981902376712224854) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415315) (lf 891817738707189768) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 8117333079141820743688) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838659603) (lf 1116999921515298860) (lf 8560262143176444936274) (lf 5838659603)) (node (lf 138001260109995) (lf 1134992876326617116) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 909808494965243924) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 1098955282677432332) (lf 2105583) (lf 2105583))) (node (node (lf 8117414155484147122316) (lf 1116978477548142608) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 9150422824656682041388) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 107764957872184) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260711) (lf 9002902902068126203924) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3178857) (lf 972875381952938034) (lf 1105927)) (node (lf 96218878664843) (lf 1134999475275661352) (lf 96218878664843) (lf 96218878664843)) (node (lf 12470512451469747699730) (lf 981902380738756694) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 1004421478253002834) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 107213927677996) (lf 7305793462074738245692) (lf 5301739535)) (node (lf 1466419) (lf 6420223628153316507676) (lf 1466419) (lf 1466419)) (node (lf 119311441764505) (lf 1098983321566609416) (lf 119311441764505) (lf 119311441764505)) (node (lf 8255266907) (lf 1062924286098341896) (lf 8255266907) (lf 8255266907))) (node (node (lf 119307817394325) (lf 107215269527616) (lf 119307817394325) (lf 119307817394325)) (node (lf 68723570745373) (lf 6862972514117985091624) (lf 68723570745373) (lf 68723570745373)) (node (lf 942147) (lf 1004396186532397094) (lf 942147) (lf 942147)) (node (lf 8658067553) (lf 7969939272735994298380) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826959) (lf 864785690750451728) (lf 1826959) (lf 1826959)) (node (lf 15503909063) (lf 1135023665873649708) (lf 15503909063) (lf 15503909063)) (node (lf 8255266891) (lf 882810542942093372) (lf 8255266891) (lf 8255266891)) (node (lf 3309881) (lf 8560054953404329705510) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1122313) (lf 3457393) (lf 7748542335944778924082) (lf 1122313)) (node (lf 7315234859) (lf 95667713081390) (lf 7315234859) (lf 7315234859)) (node (lf 121510599237843) (lf 1135026961187078234) (lf 121510599237843) (lf 121510599237843)) (node (lf 16980549861) (lf 1044957723861254236) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 116561320050716) (lf 8707809062073997606972) (lf 5570453523)) (node (lf 2007219) (lf 8043555121041219354652) (lf 2007219) (lf 2007219)) (node (lf 104576584825608357357961242) (lf 882782499154460684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 8707908112678497615880) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550627475) (lf 1135024766928781398) (lf 12550627475) (lf 12550627475)) (node (lf 12684992669) (lf 9297996775047603634216) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 1062972118746890278) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 6936741465019331723284) (lf 3252619) (lf 3252619))) (node (node (lf 1417385) (lf 864791188308672528) (lf 1417385) (lf 1417385)) (node (lf 15638143173) (lf 116559910404142) (lf 15638143173) (lf 15638143173)) (node (lf 110016824881924623630630956) (lf 891820484734795844) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342661) (lf 7969876236634862157862) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 1044928579018096682) (lf 155655)) (node (lf 127005875298439) (lf 7516979216) (lf 127005875298439) (lf 127005875298439)) (node (lf 1810635) (lf 9150566947541339553850) (lf 1810635) (lf 1810635)) (node (lf 16040911023) (lf 909835989198389318) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 3359103) (lf 1098981670956531768) (lf 10403029131)) (node (lf 96218744414351) (lf 1116998270905679936) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 1004393985495842824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9150697582724241866934) (lf 6124985639985762959368) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 878297596391964716) (lf 8707908145663846449220) (lf 10537312403)) (node (lf 66524279136297) (lf 85768350056476) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 1099000914021089292) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 9002776796880513089548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186381) (lf 117657945423888) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151776) (lf 954858790057263148) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040927463) (lf 1004410480989077554) (lf 16040927463) (lf 16040927463)) (node (lf 3227925) (lf 7305757411287486660628) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 7969885246033140170794) (lf 1409359877)) (node (lf 57728185999369) (lf 1134992878205894684) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832672909) (lf 1116998268758130752) (lf 14832672909) (lf 14832672909)) (node (lf 16577896691) (lf 1004418179181199434) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887652997286160605188) (lf 107214866432016) (lf 990907372917112888) (lf 9887652997286160605188)) (node (lf 7583834159) (lf 1135024764043100246) (lf 7583834159) (lf 7583834159)) (node (lf 8191327264458147414166) (lf 1004413776705437704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 7748434226463977652232) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10268893319) (lf 116561320198190) (lf 8560280160873489334360) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 6420241649148895789096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537184) (lf 972858889748545556) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 7748479264659274694668) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 819747494782369808) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 7896071249239915102252) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044840) (lf 122609103093816) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3244331) (lf 8117513229723985657876) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764917767) (lf 3309929) (lf 7231970451485188653106) (lf 4764917767)) (node (lf 102816082649227) (lf 864785696656195628) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092925651) (lf 1135024768069632086) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 1062972121699680338) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 13087473742) (lf 8117450201319434911804) (lf 11745222791)) (node (lf 12282388627) (lf 7895963154052764991516) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 1004384090159480844) (lf 16711885013) (lf 16711885013)) (node (lf 16980599003) (lf 7748479262460251439112) (lf 16980599003) (lf 16980599003))) (node (node (lf 972865490711134356) (lf 117661971955779) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115557187741) (lf 783718701655769128) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 122606687027238) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 9002983962463372509196) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346525) (lf 94564442800144) (lf 4362346525) (lf 4362346525)) (node (lf 1630405) (lf 94565516967980) (lf 1630405) (lf 1630405)) (node (lf 16846266603) (lf 1004411581171810364) (lf 16846266603) (lf 16846266603)) (node (lf 3522875) (lf 846767993437749286) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188972292462395396) (lf 3195253) (lf 8707809056576439468082) (lf 1188972292462395396)) (node (lf 4094009357) (lf 963870386016665654) (lf 4094009357) (lf 4094009357)) (node (lf 134705007206611) (lf 1135043453861691488) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147507) (lf 1062977062656868415) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 107212853608476) (lf 8707836083671761879100) (lf 14161191059)) (node (lf 16443220117) (lf 9297933718055750565916) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956933029675210) (lf 1004411577950584844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 7231790286609372577804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 1135026965952036954) (lf 14698373275) (lf 14698373275)) (node (lf 9298023808194401632412) (lf 864783494948585512) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7852564549) (lf 882810541734133802) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 8707628896098669903892) (lf 3326211) (lf 3326211))) (node (node (lf 1876141) (lf 102262098051088) (lf 1876141) (lf 1876141)) (node (lf 1777801) (lf 1116988373153480750) (lf 1777801) (lf 1777801)) (node (lf 13429788193594314358828) (lf 1004413780731969604) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260743) (lf 8560235097389424853030) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 7969840210036866383914) (lf 1106053)) (node (lf 1035927981128999046) (lf 1135043453861691408) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15906463941) (lf 105559559356480) (lf 15906463941) (lf 15906463941)) (node (lf 7584194665) (lf 972886377539240006) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476885643) (lf 3473791) (lf 972885277557686328) (lf 11476885643)) (node (lf 1071961176664260774) (lf 10201464910) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 74771019005960) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 8117233999950018412552) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 117108525703317) (lf 107213927071788) (lf 8707836089169320017990) (lf 117108525703317)) (node (lf 1531963) (lf 116558702313500) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 1004400583371014164) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 9002812825677532119052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386137229) (lf 136349643374608) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 9297942734051098345516) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1004421476105519154) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 8117414150532183326740) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 8117540263416377835562) (lf 4630683653)) (node (lf 15637749897) (lf 837761899868667944) (lf 15637749897) (lf 15637749897)) (node (lf 43435743043599) (lf 14227865678) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 1004423676739420234) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049477) (lf 117660831105040) (lf 1062968266563715128) (lf 95118293049477)) (node (lf 7583670313) (lf 1135026963066355802) (lf 7583670313) (lf 7583670313)) (node (lf 1777753) (lf 990866691188293640) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284696) (lf 846751500763332616) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 9003056061838852423768) (lf 14429642899)) (node (lf 35738222026781) (lf 774711500119310376) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 1004423673115541524) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 8707709956493916209164) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 963862685005709328) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 9150449846254446313516) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 122610311200824) (lf 15638257833) (lf 15638257833)) (node (lf 3195187) (lf 9002983966861419020308) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 8560136024794692288562) (lf 11208302727)) (node (lf 837765199746654346) (lf 981879286968041516) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 133604958691475) (lf 1135026967092887642) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662549) (lf 1044953867785797695) (lf 16443662549) (lf 16443662549))) (node (node (lf 1140957193) (lf 119859854901338) (lf 7969885255928744820796) (lf 1140957193)) (node (lf 16308920467) (lf 9150341751067296202780) (lf 16308920467) (lf 16308920467)) (node (lf 1117012018962530456) (lf 1004396184787566604) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 16846250203) (lf 8707709954294892953608) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 14227996707) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 7084369471799921393704) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 1004411579695415334) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 9003056020057410568204) (lf 17249050873) (lf 17249050873))) (node (node (lf 6510092321) (lf 837765192095219728) (lf 6510092321) (lf 6510092321)) (node (lf 1777863) (lf 1135001672419770412) (lf 1777863) (lf 1777863)) (node (lf 16846250155) (lf 972880879981101116) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 972868784883171366) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10268778631) (lf 3342709) (lf 9002983983354093436978) (lf 10268778631)) (node (lf 12684992683) (lf 1116992773347541046) (lf 12684992683) (lf 12684992683)) (node (lf 134704470319253) (lf 105014501302310) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896951) (lf 1099005865245966440) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 878304193193394216) (lf 9003002003250161090620) (lf 14161436819)) (node (lf 31339772796967) (lf 837755299040804892) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1004418175020449804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 747674507715854348) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18143888187405) (lf 136347495825443) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 981901278274338856) (lf 516151) (lf 516151)) (node (lf 1908965) (lf 1004411579963850794) (lf 1908965) (lf 1908965)) (node (lf 3227913) (lf 9002812830075578630164) (lf 3227913) (lf 3227913))) (node (node (lf 88858040197222780681601030) (lf 105560632983568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 864791190456238134) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 990899682979577924) (lf 139104127590573) (lf 139104127590573)) (node (lf 3244363) (lf 9002983976757023670310) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 9002857878166480322602) (lf 1138823)) (node (lf 2751782921) (lf 864776900563173404) (lf 2751782921) (lf 2751782921)) (node (lf 15906463885) (lf 116561118363712) (lf 15906463885) (lf 15906463885)) (node (lf 7986913395) (lf 1044943978019749958) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944059559947) (lf 13087146019) (lf 1098986069003108408) (lf 15944059559947)) (node (lf 3154485289) (lf 14228324448) (lf 3154485289) (lf 3154485289)) (node (lf 103367511432038939215151174) (lf 1004406080123928584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926621024345) (lf 7969741112153366380552) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14295474325) (lf 107213927219244) (lf 9002983996548232970314) (lf 14295474325)) (node (lf 94905178124558541550665754) (lf 963856089681149980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 882786897200971796) (lf 778331) (lf 778331)) (node (lf 974959) (lf 972854491232010252) (lf 974959) (lf 974959))) (node (node (lf 6936696433977169445004) (lf 783712100156669968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 7084387488397454164012) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1062972119552196658) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 7969876226739257507860) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 8707908131370195288106) (lf 10000375941)) (node (lf 58827026571307) (lf 981877087944785960) (lf 58827026571307) (lf 58827026571307)) (node (lf 63228026216531) (lf 119853210615886) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 1062960569982378058) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 136352529055760) (lf 1098999263142838328) (lf 1171471)) (node (lf 4362412049) (lf 136349643374704) (lf 4362412049) (lf 4362412049)) (node (lf 189124053770326) (lf 1044957718224109576) (lf 189124053770326) (lf 189124053770326)) (node (lf 2056315) (lf 945830694041878536) (lf 2056315) (lf 2056315))) (node (node (lf 7896026202252887867526) (lf 116561320296506) (lf 9003074085033454960744) (lf 7896026202252887867526)) (node (lf 68723570860061) (lf 774711501327269928) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1062930883168428052) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 8707745985290935238668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 1134999473395925008) (lf 1826971) (lf 1826971)) (node (lf 12027664488512300269574) (lf 981901278542774316) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 129755190755384) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 9003056024455457079316) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 8117450195821876772914) (lf 11208417415)) (node (lf 1053944579064422538) (lf 1135001674298916908) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8043744303020015894674) (lf 138552693194864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 1062968266563772504) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5570207763) (lf 138551552573564) (lf 8560199080687033729084) (lf 5570207763)) (node (lf 1548467) (lf 6862963500321660567580) (lf 1548467) (lf 1548467)) (node (lf 67626206978075) (lf 846753699987947532) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 8117477194329896861704) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 138552693776508) (lf 10537361555) (lf 10537361555)) (node (lf 16980123837) (lf 7084387486198430908456) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 1004423674323501094) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 7969741118750436147220) (lf 3162371) (lf 3162371))) (node (node (lf 105563922071704) (lf 95663954444304) (lf 105563922071704) (lf 105563922071704)) (node (lf 15637995657) (lf 954868685796278318) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930667) (lf 1044957721713770556) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 7969840207837843128358) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11342520453) (lf 3506553) (lf 9003056040948131495986) (lf 11342520453)) (node (lf 12684992653) (lf 981886983549435962) (lf 12684992653) (lf 12684992653)) (node (lf 134704738771141) (lf 127558314950719) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130791) (lf 1099008066416705644) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891726479364) (lf 116561320149032) (lf 7969885260326791331908) (lf 1243008891726479364)) (node (lf 93696104730989123407855638) (lf 954868684588318748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 1004423672578670604) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 765688906225369100) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569877) (lf 85772107743248) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 963862686750916648) (lf 1564855) (lf 1564855)) (node (lf 2007269) (lf 1004423674591936554) (lf 2007269) (lf 2007269)) (node (lf 3178765) (lf 909808493555810324) (lf 3178765) (lf 3178765))) (node (node (lf 100617059377319) (lf 117661971955728) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175256455500754599946) (lf 9150566945342316298294) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 1044942872669577284) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 7969795174040592597034) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 286725) (lf 3227987) (lf 909820588183715882) (lf 286725)) (node (lf 100617059360903) (lf 138552693194768) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 9150449853951027707962) (lf 15772246155) (lf 15772246155)) (node (lf 7449927727) (lf 1098986074036666436) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 3416479) (lf 990895278289027128) (lf 5033271307)) (node (lf 3154468903) (lf 981890282084319296) (lf 3154468903) (lf 3154468903)) (node (lf 134705007206549) (lf 666607518017028104) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 8117197971152999383048) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 107213658914856) (lf 8560280149878373056580) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 9150449837458353291292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 1062926485121916940) (lf 14832853205) (lf 14832853205)) (node (lf 141304224653533) (lf 8117333081340843999244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736230924) (lf 102264782405648) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 141300197728417) (lf 9298275998224501112872) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449927751) (lf 122607492333618) (lf 7449927751) (lf 7449927751)) (node (lf 3326221) (lf 1062930883168108564) (lf 3326221) (lf 3326221)))) (node (node (node (lf 873778601320824964) (lf 3277149) (lf 8560172049193664806954) (lf 873778601320824964)) (node (lf 3825541129) (lf 85772108300316) (lf 3825541129) (lf 3825541129)) (node (lf 1810573) (lf 9298140903429819285568) (lf 1810573) (lf 1810573)) (node (lf 8255332403) (lf 1062972120894373958) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887652990688889487364) (lf 107213926793232) (lf 972888576092618808) (lf 9887652990688889487364)) (node (lf 3154452497) (lf 117657945505878) (lf 3154452497) (lf 3154452497)) (node (lf 118211661586583) (lf 1004411577682149384) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 8707628889501600137224) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838659591) (lf 1135014320024813612) (lf 8707836095766389784658) (lf 5838659591)) (node (lf 7010609527555859234970) (lf 1116978477548830748) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 70925010313249) (lf 1004413777510744084) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105567) (lf 7231970430594467725324) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615890572) (lf 1134992876326060048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 178127595151426) (lf 9297996777246626889772) (lf 178127595151426) (lf 178127595151426)) (node (lf 108807751488355205487820840) (lf 107758515421240) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309863) (lf 7969903248337021779988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 1044932977064607794) (lf 2617319431)) (node (lf 129204361732267) (lf 783720903363379244) (lf 129204361732267) (lf 129204361732267)) (node (lf 12470512453668770955282) (lf 117661972037718) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675405039932162148) (lf 1004423677276291154) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5301723147) (lf 107214061895726) (lf 7453367414664683094076) (lf 5301723147)) (node (lf 11289920813158002606098) (lf 6862945485923151052828) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711885015) (lf 1098953083654496264) (lf 16711885015) (lf 16711885015)) (node (lf 8255135803) (lf 1098953083654176776) (lf 8255135803) (lf 8255135803))) (node (node (lf 119307280490633) (lf 14228676686) (lf 119307280490633) (lf 119307280490633)) (node (lf 11658900736126696652828) (lf 7084333443002902364200) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 942115) (lf 860285396503117862) (lf 942115) (lf 942115)) (node (lf 8658067521) (lf 8117540246923703418892) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 94563234840592) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430036103) (lf 963864885774172204) (lf 14430036103) (lf 14430036103)) (node (lf 7181262891) (lf 882808887433527356) (lf 7181262891) (lf 7181262891)) (node (lf 3326265) (lf 801731996895559718) (lf 3326265) (lf 3326265)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 7969903264829696196658) (lf 9740061023700435124228)) (node (lf 33538124898317) (lf 1116988375301029934) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704738771155) (lf 1135026961187209306) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980549845) (lf 1062970465587028060) (lf 16980549845) (lf 16980549845))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 9002956967253887303740) (lf 10134659219)) (node (lf 16443138197) (lf 774704904257503260) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357895706) (lf 1004410478438940684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558125) (lf 9003074032256896827400) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111123) (lf 119859854442586) (lf 14698111123) (lf 14698111123)) (node (lf 16980091053) (lf 954868685393625128) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 1098983323579875366) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 7231889370199221420052) (lf 3285391) (lf 3285391))) (node (node (lf 1384581) (lf 100062001020944) (lf 1384581) (lf 1384581)) (node (lf 14564237449) (lf 981880383795314734) (lf 14564237449) (lf 14564237449)) (node (lf 13429734148749317144620) (lf 1004411581708681284) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162439) (lf 8560172046994641551398) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3490135) (lf 1062942977796014122) (lf 286727)) (node (lf 819750800968704134) (lf 136347495694352) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1941707) (lf 9298140900131284402234) (lf 1941707) (lf 1941707)) (node (lf 62129856946281) (lf 909835982755938374) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 3383707) (lf 891820483057057848) (lf 11476770955)) (node (lf 131403384971431) (lf 1135012669415194688) (lf 131403384971431) (lf 131403384971431)) (node (lf 9002984002601856041108) (lf 860280996443275272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 6567707497755597504520) (lf 2039929) (lf 2039929))) (node (node (lf 14295408787) (lf 878301994438541356) (lf 9003056050843736145988) (lf 14295408787)) (node (lf 66524816023593) (lf 1116978477548552220) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353237) (lf 860278798225293332) (lf 16980353237) (lf 16980353237)) (node (lf 139104127525053) (lf 6936777489418304241676) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521223348365) (lf 119856968712208) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231151776) (lf 783720899605282860) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257863) (lf 1004411580500721714) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 7453331363877431509012) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 9002920928561263624234) (lf 4630585349)) (node (lf 11342766217) (lf 774711505085366312) (lf 11342766217) (lf 11342766217)) (node (lf 15906414733) (lf 1135012667536048192) (lf 15906414733) (lf 15906414733)) (node (lf 16846332147) (lf 972888576562495562) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049483) (lf 107215269134352) (lf 1044950569250865208) (lf 95118293049483)) (node (lf 7583686673) (lf 119856968761434) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061571222) (lf 1004418174752014344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 8117369107938839773192) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282175639) (lf 963877534318641198) (lf 8707854113463434182744) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 6715389554328785485864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 1004421474092253204) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 7969840193544191967244) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 837761893560287248) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 8043645201829859950636) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860028456) (lf 122609640030264) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309867) (lf 8117540251321749930004) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 7748479285549995622450) (lf 4765048839)) (node (lf 129205167055019) (lf 94568201175084) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211795902611) (lf 119860995293274) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320661) (lf 1099000918718709842) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9346855575561) (lf 14228324387) (lf 8560172059089269456956) (lf 9346855575561)) (node (lf 16308953267) (lf 8043537106642709839900) (lf 16308953267) (lf 16308953267)) (node (lf 14564368537) (lf 860278797688422412) (lf 14564368537) (lf 14564368537)) (node (lf 16980598971) (lf 7969840191345168711688) (lf 16980598971) (lf 16980598971))) (node (node (lf 972861642219094152) (lf 117661972848726) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139101174472891) (lf 9150368779262130241576) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990885) (lf 860290894061338662) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 8560280119092047478796) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 94565516541968) (lf 6509830173) (lf 6509830173)) (node (lf 14564253893) (lf 1116987273641721900) (lf 14564253893) (lf 14564253893)) (node (lf 15906726091) (lf 1004413780195098684) (lf 15906726091) (lf 15906726091)) (node (lf 3326269) (lf 882796790993584166) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1188972292932182022) (lf 3228021) (lf 8117540267814424346674) (lf 1188972292932182022)) (node (lf 7315365933) (lf 981884784526180406) (lf 7315365933) (lf 7315365933)) (node (lf 121510330785941) (lf 1135043453861691504) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147495) (lf 1062977068226936936) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 9002983988851651575868) (lf 14161207443)) (node (lf 2007189) (lf 7084333436405832597532) (lf 2007189) (lf 2007189)) (node (lf 8191345281055680184474) (lf 909832137485139980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 7969660049559096819724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 13087146080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 9150449844055423057960) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 882798991828877354) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 9002776801278559600660) (lf 3350935) (lf 3350935))) (node (node (lf 125355869667460) (lf 1135009369000722448) (lf 125355869667460) (lf 125355869667460)) (node (lf 1908873) (lf 1135002771931398190) (lf 1908873) (lf 1908873)) (node (lf 16980484331) (lf 1004418178778546244) (lf 16980484331) (lf 16980484331)) (node (lf 3342663) (lf 8117540261217354580006) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 8117414162626811232298) (lf 1138821)) (node (lf 1035927981531652230) (lf 756690509506084892) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13624713357) (lf 963886881375436864) (lf 13624713357) (lf 13624713357)) (node (lf 8657969257) (lf 1004421477447696454) (lf 8657969257) (lf 8657969257))) (node (node (lf 13624500363) (lf 3506559) (lf 990899676335603768) (lf 13624500363)) (node (lf 1071961176664260750) (lf 136349643374670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 105012487716872) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 9002677715489687502856) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268876933) (lf 116561320181804) (lf 9003074066341757288518) (lf 10268876933)) (node (lf 33539064487979) (lf 116558702444572) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763703452) (lf 122605479067668) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513899808129212) (lf 846753699786588172) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572181645) (lf 138548666662928) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 7084369473998944649260) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1004423675128807474) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 8560136008302017871892) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 8560262121186212380714) (lf 9463472261)) (node (lf 127554691580040) (lf 864783497632940072) (lf 127554691580040) (lf 127554691580040)) (node (lf 12322920488879339945998) (lf 136353669906510) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 1044946177043005514) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246853) (lf 119859854393360) (lf 1098997064119550008) (lf 10537246853)) (node (lf 4362444817) (lf 10201464928) (lf 4362444817) (lf 4362444817)) (node (lf 66526963769431) (lf 1004423672310235144) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 882780298319167496) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159239) (lf 1135014320159031342) (lf 9003074076237361938520) (lf 12282159239)) (node (lf 68723839311931) (lf 954857690277183528) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 1044940126843371540) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 9002857861673805905932) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 92365419511824) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 9298023798844391161900) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016101) (lf 127556167467064) (lf 16712016101) (lf 16712016101)) (node (lf 3227955) (lf 8560280123490093989908) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 8707709977384637136946) (lf 13355786375)) (node (lf 1053944579064430763) (lf 94568201322540) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 133605361377491) (lf 14227996768) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 1044953867785855064) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 13087473760) (lf 8560181066288524214332) (lf 1204243)) (node (lf 133602945163411) (lf 9297915703657241051164) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 1004400582834143244) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 9002857859474782650376) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 14228676720) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 819747497601056808) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 1004413778718703654) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 9003074034455920082956) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805813401) (lf 864786790262095888) (lf 10805813401) (lf 10805813401)) (node (lf 1908935) (lf 9298276000423524368428) (lf 1908935) (lf 1908935)) (node (lf 15772246187) (lf 1004421476776607804) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 1044926379994841126) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342520455) (lf 3252619) (lf 8560280139982768406578) (lf 11342520455)) (node (lf 11611234445) (lf 1135007171857055798) (lf 11611234445) (lf 11611234445)) (node (lf 121510599237829) (lf 122608834625599) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 1099005860212703327) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 864783491727163427) (lf 8707908141265799938108) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 837755300114546716) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810525) (lf 972854491702034444) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 6936723446222775697420) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129505521677) (lf 136352529055856) (lf 51129505521677) (lf 51129505521677)) (node (lf 516143) (lf 116559507619880) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 1004413778987139114) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 846758097833099284) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952419553314) (lf 1116998268757737488) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 58829979639883) (lf 864791191529979958) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 990899676537126980) (lf 15906676909) (lf 15906676909)) (node (lf 3260747) (lf 8707908129171172032550) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 7305793452179133595690) (lf 1204359)) (node (lf 7046766631) (lf 85772108152860) (lf 7046766631) (lf 7046766631)) (node (lf 1810629) (lf 1117009268706312256) (lf 1810629) (lf 1810629)) (node (lf 8255348851) (lf 1044943972181205062) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944059559941) (lf 13087473680) (lf 972886377069330488) (lf 15944059559941)) (node (lf 4362461229) (lf 14228324464) (lf 4362461229) (lf 4362461229)) (node (lf 103367511432038939215151126) (lf 882810539452432392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 8560036922513145774088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14295408773) (lf 94565516541987) (lf 9003002010946742485066) (lf 14295408773)) (node (lf 94905178124558541550600218) (lf 9298122869240100470812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 1004410478975811604) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 990868890009927692) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117288054694580748428) (lf 837755296490422288) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 954865387127128108) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1098983324385181746) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 8117450179329202356244) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1155205) (lf 3260771) (lf 9003056036550084984874) (lf 1155205)) (node (lf 90068884478223274941366282) (lf 92369178066984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618214931) (lf 7516979278) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867123) (lf 1062972121162809418) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140973579) (lf 138551552344080) (lf 1062977062656868408) (lf 1140973579)) (node (lf 7583834153) (lf 138548666663024) (lf 7583834153) (lf 7583834153)) (node (lf 1549304248956297302) (lf 1062954524547579912) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615707) (lf 972852292208754696) (lf 8389615707) (lf 8389615707))) (node (node (lf 84122774184073) (lf 963877535123947578) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221912093) (lf 774711502401011752) (lf 35738221912093) (lf 35738221912093)) (node (lf 942187) (lf 1062972117538930708) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 9002893890470824935436) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 783720896249823248) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 116559776055340) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 129749620613176) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 9003074038853966594068) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 8560172053591711318066) (lf 13355901063)) (node (lf 1417261) (lf 864786796167823406) (lf 1417261) (lf 1417261)) (node (lf 8929188018558074372242) (lf 1135043459767304312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114405) (lf 1062972122102333528) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570224147) (lf 878294296783290396) (lf 9002920938456868274236) (lf 5570224147)) (node (lf 12685041813) (lf 7084324429206577840156) (lf 12685041813) (lf 12685041813)) (node (lf 67626072694859) (lf 846753702135431180) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084845) (lf 8117513223126915891208) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 981902379597906006) (lf 10537361547) (lf 10537361547)) (node (lf 106115557073053) (lf 7896044225443127574568) (lf 106115557073053) (lf 106115557073053)) (node (lf 1089999768121016514) (lf 1044940128051331110) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3187075) (lf 8560036929110215540756) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 95665028186128) (lf 319523) (lf 319523)) (node (lf 1777861) (lf 864786793483468846) (lf 1777861) (lf 1777861)) (node (lf 68727060930661) (lf 1062972120223285308) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227973) (lf 8117414160427787976742) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11342651529) (lf 3187075) (lf 9003074055346641010738) (lf 11342651529)) (node (lf 15906349229) (lf 102264782848058) (lf 15906349229) (lf 15906349229)) (node (lf 119311307415701) (lf 860264503768612872) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 151734483853330) (lf 963877533915988008) (lf 7969939303522319876164) (lf 151734483853330)) (node (lf 855784546461073558) (lf 7896071240443822080028) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057693) (lf 1044940126306500620) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 6936741460621285212172) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 92369177608208) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 92366493712424) (lf 1564847) (lf 1564847)) (node (lf 1876165) (lf 1044940128319766570) (lf 1876165) (lf 1876165)) (node (lf 3195149) (lf 945837291111645204) (lf 3195149) (lf 3195149))) (node (node (lf 96218610196615) (lf 119860995244048) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328513094792527882) (lf 1116992771199860790) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211047) (lf 1044957722250641476) (lf 7584211047) (lf 7584211047)) (node (lf 3490127) (lf 8707664936990316838954) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p31376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41123afc57d216e46443ed875f1006464c26b84e922fe42ac7c08621088e03941719044a327151c2a8854d081146462b083aa8a8f15842bf9095074e46443ef876510ae1e043ed875f1072151475f857f212a0e540488f1d0056025c8049193010615f485b85c10a8e465482251b18dda17aa2a2c545101146a620690a68ec71f9c3ed45458ec6151478e808f201246dc2bc857d216e46ec31190450a7e42d413285478ac246a22a2c57d216e46ec31190450a8e151429f853d0af246c485a51a98bd61bbc8d451b1806646c416e8273210946ee8c887630ac215fc84a8395074e1f6c3af88392376429c04b900903c217042a48583237b0f6484f43a7872a0e9a8ddc5bf0ec615fc84a83950afa42dc2b0883907b2427c2c18549236e07848dd9009210a1bbc04785eb04e63c728ddc1e305ba41128dcd04505c63e028dbc3950ac2215c3b287df074d46d62a491b390a621fc41c51a78c2a179a404c3e321291ea62df85e68f4305c408147638f4215f485b85510af200ec85a80270ec6185412f857f212a15e485a85610f523c7413e8277210a402437785c10bca214c42b875f0eca1ecc3ef8395230e46947c0915b01d641123d4c25f006646943ef876510ae17a42f386ef0b82421413a90088ec71e842bf90950afa15843b18f1d00661ea440491a5872a0eba404c579216a154401d802701ae42dc2b0854d0fb61f7c3af87650f66215c40482dd208a078c31182c9062a096c804919b8b8209ac2f348098af242d485b90851012456637785e88f5315e430a90b48ec71e842a8803b004e15e485a87a9210a202430a8762908f075c0a647638af242d42be90b70dde1d8c2f44809a10a15e413790b48ec715fc84a8395007615f485b856110aa215c3b18765108e1f7c4049187010204247c047a980761e842a880270f523e0406b857f212a0e542bc90b50afa42dc2b0854d230e1f6c3ef86150ebe1d943d9885705ba466c82285e703c6188c1648265062a096c8044809843208bc2d485851fa91ea60ca80ba8f4320242bc90b50f4242142bf9095006a0ba47c047a180aa3f5410f85610afa42dc02280551faa015c84f8583003e20248d2900904d2170437787a10ebe45623d0c2690b82000c0ef854f0f421ea43d981fb0482456c179831505b641128d2c80900a6014400a8db11b6615fc84a8033006a3c747c08277017606240c781c69013014c02880150afa42dc2b0854d1b6236cc2bf90950af242d48d3900910123c7413b825904b60a148d290852366071c0b09178a3671bbc02b909f00aa3f540ef8583072e011400a80bb031e0eac7c087db0fbe1f843af87650ece466c3d0885710e2178c0fc85a30c9546960298051002a469419081c6901301547ea857f212a15e485a8057213e160c1cb82710ac215e485a83ab0fbe1d9441281df0afa42dc2a8854d236214fc2df90a70812135c40490850dde1034858817f0a0920263f087670af242d42b082e9101146c62b083ab0fb61d7c41c8579216a15248d786230dde41148d4c2dd2109469e02a8fd50afe42542bc90b500ae427c0ef8583072e01142be90b70ac217048d3825f2352097c2e081df04fa42143778615043e0a1c2f281f9229e214a8d3c57f212a15e485a85c100ae427c1cb857d216e15848d3908504d21bbc8d7c3ab0bd646b63ef91ab90ee215a8d3c0551faa15fc84a8579216a170402b909f03be0e5c2b08265234e46a678e808507561f6c3af87a9050e08fa8d3c05300a200546d88db3234a071c0c6c18d017546960c980baa34715fc84a51a1850e4022404c8091f01467e2c1919d8c2a16a28c7d18f0f512026404887122fe192437690b0a33716fc85385410a7e106c8c390b10fc21bb48ccc76710e219228cac2c503c615842a8854b1b62188c2a485830b0a427c7ea80610796465410a91978d1604ec1815195845e3afc06a8271014d464e13591918af242d23f8c7f1231f21fc3ed518d81aa3afa8c5c4231e3946260a1813f038d461e2b68035075d461606e8102a3071a2c09d84aea303073c0d5852d0f36223c415517f89ae13a4855839b0c420374223478f90be1e3a8bec7f110fe1df2353c6a70d561cf28bdc1b1035e0a643998304a2f3023c05d45ed80ba08522f4c5ed0a6a17a28bbc5bf0bd51dae2b287730ef21d8c3b5886d109a191c29e85aaa2eb3ddc1758f889eeb0bac16e8f74a2e71b5c194516f800e00148b7517181d2039c0e3471b86fe0a5a38cc7190e421c6a8b7c623058d45961349164a2ab45543d4516d90fe1fc23f3c75f0fcd45ae00380010b0a07e28adc007000a456a8b4c7e710fe21128b3c87f0f51459600380030b8208fa8b1c6ef0bd51f1e09881c68edf1dbc3e351618ece20228afc5ab22bb1d8c423515b862e188c16447b98ece1ee23f4c7630fd11e8e3d188810f69456642985ea8ff31fe43d751578fe2455643f8852a2a722043d151518aea15fc2bc910c85270dfc14947f98ed61fe28a7c87f0f411ede3db87ad90ee1eb28a6c5850b5504e609a8139004d452e09b8133004d4526096812b004d0e3e1bc838ea28f018410a51458f92223c441501b84e2098c80d4a05940a280425b89fca28706bc0db81a29253450c4a288af055e24a28a1d14312660aac45d5143855a0b0c454514180b201740e343a9872a0ea289fc1d50709) (ReplayFast.packedGroup 6 0xe6c220444987361122221c39b088510de29084368f371f643cd47d78fb21f5a3e6c7d90f9906ae41a81aa8f2f20d43cb47ff906a1ffa3e8c8351041004e3e880128f9f1f443e747878fa21e1a3bdc7d10ef51ef63e887bc8ed320a43b4478590521e12405c8291015219643388648ffb219c3fe480d90f62032438c8871109207e443881e907f223c41f476d911e1db240ec88f10391f2644787c890bf217c438482790be209a40cc85f10311f0e42f87c2904b21dc41247f590ee1fd23c0c8770f0120564408814907321fc41c475d90fe1d72401c87f10051c7e44a871e90d3226438f485191221c7a421c8970e3d2106449871e907f223438f462b90d218aa2e4c8510b91152641f8548907b20f42a4483b9076152241cc8390a911e7e42185488f3b21042a441ab8f3a06aa3cdc79f03551db63cd81aa80271db400947698ed2004a3b0c76100251d763ae8012863b0dcc18e431f86e60c7a272c51d09c9127628f849c893f147c24f44a18a3e128221cc52108710ff61cc83fc88030e6420043fb87320fea223c39b088d14b628d852c8a53146c294452b8a3614aa91ac1d5246948be117922ea45708c49155217845e485a8eac52523a947de1bd91f6a4c3074c8e351d38b8e474a8ddc6392375461e1ca91868d770e5c35d48338a4620ca8b9c37b22e50a561bf829485370dfc14d44ed8a4613b2204c3a108110c061be8300860b0df4182430786fa0c1a22dc3a308b50cbe1bd832e86530dec194432786f60c9a231c3a308c511761d1845c8967149425944b18a4a12c2257c525095d0bfe1be82fe86070df418143cb873e0f2a230c3a308c112ae29284aa895b1494256438b86f20e2a1c4c379071113d629184f489e3148c27844ef8a4613ba279c52309e548fe1cf923ea4631324918521d8af24872901c3a324050d8e0ec8362a30714948c1519786fa465a92fc86b0c8d0a5e10782150b2a0a5a92ed147042a16441f9525b8066493292cc0352349495e0819255a3964692929c0dd07591e4641487910201203e41a880e8f7f21ec3df525184860c9a927c647249b4694925c7e310e5492606d83aca48f07641c7524583b60e3a921d1cf10e549062cc85910d65151602a8544a47f01842cd83caa47b03340658026a477006c2a881eea473155c0108212a46f0df4340812f060548d628d87530a5948ce15982b513e9117e1d1845ea46304c41e2522f80764814916c54b03dd48ae2c891b3002a0852913c15703051e663ec87989ebb3d744d482b913713d7615b82c3167d14c628d85309d2b3d747ee81791df13a1e1be812f05fd29ae417887990f621e2519ca6b146e0c2c5194a6b861a0c3c5354e7fa44e3a1c0be817f1cfd3a1e74a81791d0d48a62c885baa44f3a4c742817b1da1489602a80390101010e2bf8042875b0e5401a810123960eb2911cb6f15aa0cd45b1445f8c72117a8fdc3a3073a123a57cd1fb160e2be41998aeaa443057c057819c878b149434383c50961487e2929147240a1a1c258445f81ea117a8fdd1fb176a0cd45d2521d807e0a040f7521b8aae008410a432b86f60caa90cc1ad036e052290bc03b00aa020290ac5c1010a152411f88430f631f443d85213836a070c0a4521194ea290c1848a8ca41f47f40eb81b70341483600d80210101482e9009204a413007c04052078a4a1352902c0550429480e291852508b548062cc85950e7947fe1218328858f078c16351fd83ae05228fdc339067e301a8fcc3a301da117a8fbc6cf065547d61d1845ea3e7160c02491f18b5601b48f7c84d0ef320a43bc51ed8b2208421c6c37903b60d741c6432d86f60cb28f5c5d7012e096a14cc37f05313c2e1bc81d907113bfe7858eff04ca3cd2785c26f04c23c2a80dc26d203547a62b385aaa3cf03548f2c9ab13620ab44dc51e3852a4786306860b0abd477e0f0808504810ebe13583aea3bb0f2c1f951db8ace0eb28ecc72b0e421ae28ebc7430ded475609884ae875700cc1d551d383c2022412043af8ad617041ca81e1010a00cc120918f075d1f8e41487e2a3a306b40db8150a39f20a43c851cd872a05ec8c3875f23971f943c9c7d10f25010e02181eea28f166c8a351c98eae1c5a1b1c3630eae0e3a1c2c7470709471e28d874f0a5d47161ca83ab8ad60eaa8b1c56922c5470e36487550e7947061cf8525079546fe044823e8f6721fc3d9415385520afc4eb414f829e06bc0a951bb81ea118a17ec37505f946de2a387dca36715d40f751a3805e0eaa02dc39f00b60f2a16bc02722960b5c18151958aea464e13b9191807e07ba8bfc82d0f2b221c3ca46cb83b604c40a846c98d961b242af439186f21d641c8485786f20e42273c15909cd20ce368845109e11dce3ea8767906a20ca0d3c12f03b605420d2c1a5035a069a3b2c549236617aa3afc0db02051aee2c5804f0781151e44087728a0b14142ba90b28a8b01841f945058a8a3afc2bf90950a8e141485383990ac215e485a83ab0fbe1d9442b85bf0afa42dc30a85e30bce1bb413890b1084e3c7235bc6bb0e461ada2a3c02f2345141628283950a8d1416282854788164252282c5470aa21534204875f0afa46443ef8765104a1d9c7c0840f09ae42c485b90b50dda14140bd84111e391d9e3af90b123221f843b388710afa42dc2b08579216a1bb417186490c46)) (q (ReplayFast.packedGroup 6 0x343c01882dd1a8e036c1758d670c461a3c99982f985d6359c2b685691aa210846b14267999e352c0b9837b036606ec1be83791a9e099c17c82ef1a1e06740bc8adb15ba2b7c185833715f2196c57642f982e6333c6a782671a9606cc0dd837905f2343c0ce817907062b7a17ccd6702e6333c1338d4b0e521cdc02083191abe1acc34c82f8863305cc66782671a960de48d9823519160e0c06a89c485f30dec1bc8af90226296a133c27304ce358c6a182f786f60dfc3e341739a9605cc13e8d4f03da07948c98d43243a0dec1bf837907060bdc1728d47062e2f645ae82a713d50bde6a783831ac61cc4394837f06f2359c38986ef17c62dc415389f882e7079412f8ccf17f2343c0188d4b15de353c1b382dd05d609fc13a8d471ace358c6a1856902e60a2e31180db266e0c2c99941738ad2036c667803118ea0dec1b7837d06fe0de4998817302ea4cd45ae8b55168e2dc418c82f705f20a2c14486e7235d4cd631180db266a4cde16387910f754cd618693338202490c323533180624cac997c7830f1e03ea577cd4b1a1e333c0d981bb06fe0de41988179070606745648aef05522c125fcc2e91a9e0b8c6a38d4b05de07941bd872906fa1cdc1bc8383265e4cc45fc82791a860c5c5f8830d14f24ccc6034bf99a9e352c6b387310e520df439b83791ac61c4c3778bf9061a2a3c6189333828e1ad2998c2e91a9e0b8c6a382ef1ace0794398837b0e520de45ae83171a8609e46b187130dde2dc2997cccf06f2322c06a822713614cb62b191a6a657021405553298fc64692993c08f04a94c962c1932380920f02990c58323d14c7e31480e508894c763118646a637046c0a6531986fa0dfc02a820ea62f0dcc360883ea62b1b0437c52b7804e48f495b53138262052a969c1d3018a4b4c298531183b60e22987c047005e01b48db83a8a5931d14964431d82ae1b0418e530d8e8a13e4297530b87621242940c34504764a02984c345067a2e8a983c4ff03094c1630c88650e3d49c627f833d24e11c76417883110f22194352871d0c314c0e8a58027059a0c0a980c2d106554bfe27e8c5aa4a3073c0ac84fb24a214b297ed2fd217e1a6c89e52fd8d2e1a7c8614bcb82fa05fc7774ae595ca2f2c27d8aec95cb13e427f8ae4a5f747ac27a809502ce096c2ad8026a5f3180441f46fb8bc21bea97bc13b09654bd627c8a2ca5e719c435152f182ba0672977c0f301de071a976cac1096e2ab2975c11d03394ba693a812f05be0532973c16106a60672972c16106594b8e56084f915654b863a785e10d7e13e437c52df85a247da17ec12905f94a9e95391a4a5bb174412c52db8216046401352d9806e02ea96bc5d504b54b5635f86f8a5774aec0c152d3886e4b463fe8830a59f04ec25852cd85824b2e15d8b40a59314b48ed86f6a4d71d1493552c7a47a0a62962c3a3074213ba961c4cf02990bf633c82fca5831e6c40052bf898a12c2606c6c10d7e3032957c8570e461c9495752bd9116061295dc7970f9549c60ab86c124e2061295cc03d01754ade122871aa56b0dcc3e4876d063a048c16283029077457441d52b3899e053a956c1fd052a0a4c39992aca56301fc36552af83fa0a64956c1bf06094a0e1a59282a557029c3c387e4a5531f948d252a78b564a968ae87dca547014404052a1a3b614b2942c80d105d207e40f882ca5074a14121838f035a06c4941529f8e5a49ca94ec055004d49960ab9264a53705740af8026a53307c411b5265867a499294bc16303454a56391872b0e2d4a4e3c3885ca5231a0c39e528f8c1210da946c62310714a2e3928298a513072c9438607867a181a943c4ff0e8a14ba942c2430e421c9419681b924e54a0e939872d06594a060ab92658d820c7a3e3c5d104ad044629287c6820f0444083802683531ffc42140bd817a06a493251e38e9e478c930527fa2ba215293ec2930532182c12d527b837e052293cd14b060949de36c84f48c0f1b040ab837309fe1d140e7851b105620b43e4879510e20c7c18e8183030a1be437b8897010a170431180db0bce214c8b387b3107208fc16386770c0e20fa93ac12f06050b66369816505b20cba939c2430e3549c637c888b8f32222a937c12f060949b602a8212a4d7478c2975263839e498a934c1d7022a067a933c16d0db213ca932c31f04721c6a331c5f30cc61c42931d26124a345fc0c2523382ae061290ad24b074d4846925864aa3ff200c92f51e38df2476e438882ca39b1f8c3ce47b18f621e7a029c1d910ad01460288053038d46fe2b785baa363076c42b51af8356210a8d1c0370176460600e8080a2f715b4927513f8ade48a2273c6bf09cd3dd63a284ff0a5928ce8bc80bb01960a4a44cc035249d225e37b85690df122560f0921485af0df416b48938a364602448c395235d223e1bf91e2911b15a48d8488786f64942158c2b12465221601791da91030dfc8ff487f946648420a9c2c102a50e161b8838490f70e548d14877806a4732433c5c7237d139e28e84e6906b06cc8bd482985d23dd2120c1e1048108fe0f0823e8a5f146c29743bb872e0eea1e0c397078107ee0ef81fa83ef077c0fb41f983be07e20fac1df03e90ffe1cc83fe86370dcc18d42c983c60b22410c371227d1f6601a83a8888b0e6c22243bd872e0ef21dfc397077d0f0e1cb83c28883) (ReplayFast.packedGroup 6 0x108c6fd41b386f6086469b8da502e62f6417b9337036637ec70e8cb91cde33fc02480d504e2102c71b808718eb029c3bf854700d506ce0b99337036635cc2e085bf0e5218540e0472999a6343c67741c182e64cdc1388c7501aa327c2058ca88367380465f8d0501aa36f46d281c10e5206cc39b83df02a21ae472d869f132935ce6b98aef8ac605cc30a85e704be09941388aef19a5371630a82710bcd36de2c18d7f8ac646726b9c173266e08645ec885b10aa1e148ae8db71afe158c30a82711b1205cc5ec8ca51ae6035468780a7010e38326dbc563233e33a26c4c5830b5135fe42d878510a6459c042826b047e029c1bc8615055607945d94c97992e216a6b6c5a924fe179a17bcd371afe0bdc2108d6c9aff0dec69b8da51afe10846fd4d7f884205cc99b8da5193e321467180d504c6213464bc7851a9531d60f289ce86f734dc1bd837f02e60df41088553041e007412e8c751ada108c373c37b06fe05cc1be82110aa6083c00e825d1b4a35fc3739319192e36246474c759b6e31d40b986e706fe0df41bd82110aa6083c00e825d2632369464b8d890842327a6c4c37f06f208ac8f3842119c5325e0d981c10e520df439b837905060bac17481490d6621fc66c8c9701aa463a63ac1730dce31d498c828104fa36242118c9e9b1337142118d889b8b0dec2118e011b8a08ac30a831716c1463e1bf8379045647926dbcda51bf636dc2118cfe9b6f36940b9931919721b9c12f837f06fa083c02280d51a961dfc2a38db700d534de0b99337074a36940b981bb1a6e32e46a391a50fb61f943ee91670f0e45746ed85a90c2a32fc17b840f0852323c6548c7f0b8e02241318e23814e0abc11f4d379a6e08ac69b8173074a36940dd887b0fbe46ac3ee915d0fca1e1c3bd8bd9231e388c9168d729c4705cc5ec8d0f05ee2bbc7068e2304be16fc8d3522d82e60df41bf922d0b52160410b804500d948b60b98bd90c2a388c20784291c1a33a404480d504c6029a8c7c173074a36940dd887b22b71f943bd8d4e9a6f05cc1d28da5037621ec3ef91ab0fca1dec3ed916717b2387469b8d7f009207846db806b01aa33fc21484111cde38dc2e0826510ce39d615785e69b6f36941138db69bb708a464b4da582e60df41bf823123d9366637691769abf1bcc1a34cc5805e46948db806a8f63171c3d891d2993708b401787e50ef601b2648d18f234932165ec8de30b06369410c81bb0b5616a434c861526623802373c37d06fe083c00a8d9880532bbc99b8c8f06f60de464b802905ca32441758c9b07061b9a014d33706fa0dfc6628d5f005200540f3820e805300a46a38d9904324a9a014caef266e323c6a38029006a32146cc821923d221143d982e305d232448ad8c9a9b330df41bf922d0421354600a81ee9a6f2f6470e933719720124017837f06f2343c71b82f71cde16fc8d287e50fbe1dec8d58aef04be09dc2f38cff02a63542577c37b06fa0dfc534c25715de09520ddc1bb1bf615ac7378a691afe0bde13c82f694d306ec6fd856d1cea2f6470e9337197200bc29b8db7197207041bd81b306fa0de417282eb05de36646ed8d3702920c5c06d8a7914d20b2418487bb26731de46a741bba66e07041bd81b303760df41bf85630ace15947008e072662083c10882ef18ea487400e855305d6346c0a48d8919c6067412e8dc502f235b418b8a1aa6634cdc70381c103660de46d281e505ee35b417582ef26614cde1179318a66337140a4838304c229326b3d15d0b4d358e1848bfa9abf331434c8c969aa303540354c7586f60df41bf820f0422007c63a4d4f809201b26a5c085014d351e5ec837d06fe16042c1821700aa32926a1c7e310f5343e1bd837f0bae025c12e4ccf8b8220e2645c5c707fd31d62aa82da8633159418c4c07878211145fcd1610fd92f8e2b2869723e51d863f4876097c3261418589888633188c18c4bd986fa0dfc5cec59b00c2085a577c553003a085a52fc58307751f1e04485c708011cc604380aa86df18545b643198d2e191a17cc6310cd1099e07a863905b508ee3db82c882e70dec1bc817304ce00fc18c8d4306de46cc11a82f90476343c17182e91a8e353c373c31704c22e7217cc36f04ce00fc0b991b3046a322c6a583831a9e0b7417482eb1a8e343c6b3802d05f10dbe6a5836f0dce0bac1c18d4e8dcf0dbc6af8d4b0e521cdc6b386b30d3205cc1bf86e7053e0adc4f046e797260aac4e8436f82e60dfc1bc836f171627141578bb286df357c0b982670632350c6a587290e6e0dfc1bc82611a9e0bac6b386b30d3227dc1508be0847703e40b982670632350c0e0837b03660dfc1bc814914f2297c11d8a4c86330dec1bf932684cf352c0b9837b0e521cdc1bf8379199e099c1758d6706320dbc3738d5f0d661a646038be10476350c17b82711ac51b9e1b78ccf04ce0ba4687803105d6359c16e8d471a9605cc0e081b306f21b9c02191b31aa200ec2b68149266a28da373c36f04ce0ba466781c103660de411a8c8b029203544c4436f8632333c13382e91a1e00c41758d6705ba351c6a58173051615a46b182f704c6350a18cc26706320dbc66782e91a1e00c41758d6705ba351c6a582f985f20a2a1b7c2eb1ace0ba46a58173038206cc1be8379176a2e5c34c830d149a357c599823502910c66667826705d2))) (q (q (ReplayFast.packedGroup 6 0x46943f287df0f0e46ac8bb85e305764cea063c0c701921d72557ca1f0e4e149439a8aaf0a1e11ec2438abb1cb21ac49764aaf95462a5c32d8aae952f253429284d5152e3962557c7270a4a1cd473c8dbb0d66135472c869b15412a5e55084b715392a4e54984b7152d29de2918aaf129a1c9c39a8e590d6229da55ac5250a4600d42b691870fca1f843c9885f0202192406b80dd0c36118c7254aa7884a287a552c3d51c4129f62918a7c950f1494291918e94ef12dc5594a6fa486192250fce650e5e1c9c39a85231b7629dc3598aa50e221c541b4835d2586287c55984fb1455287e7328dbb0e4e1cd453b86b3154a1cbc388871506d20d7496183551cf231f40e185230e961a6c3498e59240e287c46a8a8706160c3c5378ab51479287e2ed851909f6287c50d86c7154e28a2961c72f03861c9c39a88d715722a24185830f153a29c451f8ab58cc617bc556c303060a0b3c102855e954f18049824aa59cca148c51287270e6a29dc3598e791b76070c2928aa5154e2aec46b8ab90de22a746ee811d06b64c2c54491bb06160c0c5384aa78a4628940da81bd09f22a8c08e819f034202e41ad8a5d132e0adc5474aa59cca148c51287270e6a29dc3598e791b76070c29288d5156a2acc3788a9b1bba04741ad930b150e46ec185830314dd29de732852314ee2a94512ca25154e2abc27f8ab4954f13ec27e8aba954b148c3338a7d95362a7427d8a2094ef36ec732872f03861c9c0da81bd0e6a148c53b8ddd071e068c0d0811d05ce4794181832b1c96288c38b841d1c76136454d4a238a46288c5438a7d066e2ad253bc1c30e6a148c1b482e106b60c0c5118a6f150e0c2c55986611535288e2918a23151229c41858a9d0cc22ae2511c4f9151e29dc551830b0cc24b8a4a6c5250a4625349618aa5154e4d1c73284fb09f2288c55686670e5e1c9c1b48714a68f253420f8dff268e11ec23284791a764d367258e79269703749a4c56d07594d1e4a6841f1bfe14949618dbb0e4e1cd472c86b915561a6c73c9345890e11b469d93439c964d0601a933f81ba33a63ec8b1f99d21f9258ecb1f0156178458e52c3929a046c0e181b525854cf62058dfea6730f9c6ff53378226145a4a6d337129a37fc20f93378a4614946228c470e5e1c9c0da81bd1cca4ce427d933716224cf471d84d91c96480c8f28631033e10a4388533d9cca14942918c45188e13ec5889339266e1cbc39381b5037a1044207819f182f0bbc388494d929a103471d494d8a4a253439381b5189210942138e731a060eac01987e50f0e4cec1618857182d4cee1388d1aa673149429184f918894cde2928c4ca397472c07e53318976205640a87dca5ef1e043ba522d885239ca8b7c28703f1396e8b782ef22de396c67c8d031a1a1a5c91652f58a4a148c30d862119ea49fe0768462a45b159c1718cdb19ae08a43118e370c8e479e42f884aa2df340c72d8ccd006a159c8d287dd22ba479c8b78e36a3cf33e434f8cdaa3cb1494291919e9cb7340c72d8ce10e5e070c39381b5037a1cd48f2802f006a320c666814705de0b8c66d838f1a1a1acc19583030d32481c43f92eb03ca2be28f2cd0322de159c66d91a50fba457471b86991a1a0bbc1728ccd2492335a8efc6312405467e076845ca31f0e8c8dd4e5b9cb645be1148cda9cb7396c2b391a50fba457471b8cdb0d320bac686514d8fba45743f2877b0b0601242d482bb00d539be676923f19a1396e01a82e9199938de2b38525264233b491f914d19a1387658d8e0d89f22c4a703c6d902da0cb253cc343067a29e2700c56d10d621cc3d987e322de46926fdc5bf1beb15ac57746278c4e1b041644a2786aa47da512ca2525ea289a6f4c3a71bc74a942d44ddb8ace1a7c11185aa9b7b08ac8ce4db7862a096a6d2c04f03f1202e29f84468f7732e440587ba9aff11146b9c00d078135b60bc91849a8f1b342764d378d2e169268dc087014d34160438d049a1f160c02483be9a0b16fc1ff4cff8b8209ac8ef4cef8b0616aa674c7930201338e332871299b31a2c97b4cd3849205a41934cbf867a192265cc0e50c52111a652c0110591303e2e085ea95f7303c60884fb15f5327e29b91a48f7b0b243de879e991f1534642c5590cd11b9e373885b0bd531fe3c787e1230d2f662e085e695df4694394d1ad0bcd1b9e3f1918680cf011c033437b8d32191a17bc61b0c8d07062e0888c8377021c26c8400836713f48bb417381aa029a014cda502e606cc01481bb19fe4cdc0158cb8837705cc99b81b3005206ec0b98bd9038200ac674858319b208b46bf884923562bbc2e085bf0e5107060b981b30052321463f8bd9194a0e940dd8ddb0c2a36dc42491ab15de17042df81c10dcd00a60dd81b31b4a05cc1bd82f7005e15ac65c8d470052097c13b8c8f1bb618542e08d6c805300a40b942f785ee10440b98bd9197e327c2118de2997f108c6f44c9f837616fc2c1837b0366108c2138c9f1bea00b468d8563045618542d488492356178c37682ef1c0d0dee99b8172837706cc0b9933703760dec2108c85990a00bc0158ce2990b327c0198c7e86f734140158cbe8377108c0b993371b4a06ec1bd802f197232fc140802886f710a470041b39b4a05cc5ec8d3706f608640d993370846327c6f18dfb190a4ce44264ca985420adc5ef42f79b4a) (ReplayFast.packedGroup 6 0x13646818d3f0ac616fc0dd916d10a6469a681cd0302fe09fc68c4d038a462c4a58fc09b019206d40de82ef1a6a349c0cf8b1f1a06200c33081c3036a0bac1728d191a2a345c0bf8a6b1a56119c697814d0d3e28aa681c661010e148c3be82eb1a32345c0bf80ab0066347c238847d1a5634bc26c869f16412c7e17782eb04da3462535c4d9197125368ae85a4900f1a8443c8840883b1174901801f0aaa470220bca6b0d49102623491e4833311ec90340c9881238ec20b85bf083a37fc0cc8e650192392c26c8807129a39e43108447002200142008aaf8fe247124a6c0c91c96066473284091c76136420e8dff082e201c65c8d9b129a0b9c69d48078b7e201c8b087f50fc2100400191c4929b10746ff93430193105c20e8dff0a4a148c1d191bb1b36032469d803501b62c7c8e240c99b7603223cec54d04b506660cc80c9038606d45578d3b1a06392c3ce84791cb225340a5479d883a2abc69d81991a061e740644d03883a37fc01a8d030fca1e4c2928523074646ec3c18d9a929b253424b83d91c412abe557819880af015c8e04d03882e10746ff8ab58ad60e9a53bc0d7075906662918ab50a2e05c420e8dff084e340c01984091c76021c20b8525238a1f943c98787015609cc6ee81991a7629dc07e8e4b01ae117255ac41d1bfe109c6818033081238ec20b856b0b7e1b748e287df235609c42f54a9790b61f8c8e2441d883e2a5c20e8e4b156a39e420b85db081238ec39787270a46399438884d91adb1bb462a4a979ada10747258ab51cf2105c2ed84091c76253439787270e6a148c72c86b1152e1214732871109b21bb463484b718c935b626780c8952f107472580c9129a070c0da8a96883b11cc20e4ab5956a392c63fc47123bd2ad655a83df1cb12ad6064894d038606d425a84971c420f4c0a84aa7a3321f823c1c0db0201105e20b922d1a05105e73984091c76105c3c18e65084237fc0198aa723be392c26c88771a76477c72583a90fb6200c1738cb91b352a9e2108dff00661e0c73285250a462ad472583a3237611d46cd8d3b01b62a9a55ac0c90f06108408d843b0192133c2464a979cb22ad40a54877813606d40de852301f205ec0cf84d916251e0e3c188771a7600c43858a9708da4cfc7254a978062148c28b8171152e041243bc70b0192148c2439336882f39cc73c84171cca21dc63f91e51c9618840648523085637fc019856d234a1f8442f86490dba4cda63fc877155f046c06448779cf214942918d3b006221dc55783a3237611ac6cd8dff01b60ed2557ce791a7600c472580dd155d21de69d803118fe392c6b6878f0fc221da6b6c0dd0062148c07e8d6d02e23774387851698ff1494291845d01ae2abe215810118fe37fa43bd1870f0710ac6ff4417881238ec0438e731b0221dc5578d3b02f602ac3c1878f082d2abe6c08877081238ec73c8087084237fc2b691a50fca1e1c055817f155d360601984211bfd21de73c80c910ee10846c08e4b1b77046c8f24d8189ee032421d8d81099e122a6c0c4091c7613642918c51143f0aec4ff447388e6479243bcd3b10ee10746ff487782f621dc8c38d9b0fca2a1c3c991851c95107606481c3036a05341f39212882f00c40bd8104881314942918abb1b02287c72584171a76479423980ed08de11d46ff84631cca39e42ac856d081202446818033234a1f7c8d581c1081e39ca0e0c26b0381105e20b8d030a4a148c1d08a1f1c9646ec6cd841d1ce6173c20a8419081237fc732802310ee118c3188e78883b105c68180311576360404285250a460e8450f8e4b2376366c06d826b083a37fc2098e6502f64cbc055441d872a105c68180310a4a148c1d08a1f1c9646ec6cd80db163e0eaa20bc5250a460e8450f8e4b2376366c06d841d1ce6105c6ff856b0759287e50f84111a052c6e2918b1b18aa13ec62d4a1f8192287c69d81131b752fa61568be89b77032450f8d3b081e39cc2068e651b76046c55786f302fe2c6a6ddca1f1a76103c206872f0e4e305a65ec56b112131f68d691629577148c04b85d708112ad624b83d31c412abe1748ddc943f03740188a1f1ce6105420c8dff1cca2a9e0bd8aa581fa2a5e3c787e10751287e50f933d14ef00c406e839b23960eaa50fc0f90192070c0da852302e205ec0bc8e651bba287c73c870d0a2e11e40a64a1f82f639940b8843b143e05ec7328413156a37fa50fc63d01f2032429186dd0a2e104c3cec4cf091d032650f8a771cb2032423d847708ca11e469d934d1bfd0ed658f918681f7007405d40c994ee396407d8e3b01922a9207dc40d143d03264a680c91c9603ec6ff8a971a06287c1da84251ce50ed60438033073615ac2df91a50fb61f8c8b68d0508020ed421e88cf0f3903ee20f8a1e8193032454b8d028193148c90185590a4a117401184091c760e642aa801f238238848f28d3b0c6239e422f8d9b03c6035c50f80c90dba145c0b88a771cb200c404380fb0f121e3c3ae87e10092461c99c8cbc952f109c50f4a778e6a12d43938a770d722a5a53bc3b1096a253439387351bfe2a9c73c8a770d6215b455784b711b60e9c3f0885f0c8e1494291843d0c46392c8dd8d9a955f2a9c73c8735096a1c9c3588ab90d3636ea553cdff268a287a064ca1f155e34ec5538e73081a109c20f8e3b1a0637fc2df80310ad6)) (q (ReplayFast.packedGroup 6 0x149e2c28047044a07e226dc5250092011c24ece27247e3592237c673107d10fe2e8825a82ef11bc8f241258026349c20f8d1f006603242b391a50fbe46ac2128d3f0b7e3712070c1e3107218a43118d2b08da3502052c2dd05d634546a081e32519004e04d80c90a4a06d40de8b1f002634d4693819f1a8215940528d1f006646943f2877b05ee0384691923f07b634446448047044a01b2070cd411a6a347c2b28033234a1f6c8b68087013606d40de819f096a10fc20085c50b86150c29f83fd060e1f9c1cc8435024a03841e0804907da3222070c565006646943ed83b701c21d72092cd35013606d40de819f0a4610ec2488b131a76340a070c1250aca00cc8d287e1104e217c63885250a32148c69583a32376345407081770ce2191a0bbc49f102220343cd884102ee149c281443f860e159401991a50fc2217c3ed87e7073231c429285190a46136426d8d2b074646ec68a81e30c464c7434886951072170c1fb8843101e10fc24e849f009a0efa21fc525187213ec58543078a4a16142c18d11247e348a17bcd411a6a032439387350a4634bc35884930d2e0bdc62940a59a820324393873507be34bc3588697014a0ec417bcc5909f62c62052c52305ed004e58f879f002602941ef87270e6a1ac41d8872f0e4e148c6298c5909f2317c210871085ef0ec462940a58f3e2c7c00980a508e60f7c1d885250a460bdc5878e6085ef032439787270a461a5c72284d908421c446b68e5e81c738ec61d8e60814b032472180e3014a1a646d640e38e4e1cd41ef86b0814b02941ef8e30814b11cc7168525079a384424b83b11895004e3cf8b1f01920bdc2048307072a159c0198013014a38b47218621234a1f6c06f883903c60b8c6c840df8a4a16142c18d57247e3842052c0330192159c1ca84090a4a037c05288850fca1dec1158d4f1c2648fc9878d5881bf00cc0dd80d38fe24692052c409019d004e3cf8b1f05ee0c1c0648409002638b404380a5019f0fb465740a5881203540198567234a1f943c380a502fe0ba46e840138a7e1e7c58f82f7060e00cc06485670a3246943ed87e50fce200c3c38bfd18f239e46568013088e004400680df01c610fc30280d3086e033c662822d1b5910de960843681a700cc0bb80d3014910fe6879198802700cc2b391a50fb61f9c29280131a1e384491f8d57044a4c3a009c6c50066159c8d287db10061f9c3f28543072a470421f8013018e02142e451c19afe46661ea8e108027149421f8e7300263844023923f1aad172604d85c89cf30fb417b45c98c0a10c42ed85c89aff14fc29d8d7e9ce710fc1db875c97fb1e7c58f82f7060e00cc0648567234a1f6c4018a6b17fa39961718da09883005c12d4bfd963e1e7c17b83070a7e00cc0648567234a1f6c401924f01921a645358ab385c6361a183c0c91bda382c18386991b512a4e29285850b0625ae6a9923f1bcd0c1e70584091bde03242b2830705c63632183c62123fe29aa17bc79f163e032439387350d620bdc6f68e0b1be61a5c6208ab31aa62a4c6a981c30a4a1cd42918c5312d6122c8dd8d8d060e2ff417a8da8952716140ef86970aca0e6426c8def23ca301c549861b1cb12ace7058df30d2e15941cc85250a4648fc6f38583156613646f783a3237647946038d8d1526186c0f18e599072497a559c1c30a4a1cd42918c5312d6122c8dd8c071566155403f8303240931060648525194600ac6208d531c9748fc1f94c419be6382c34b85650b0a089402391f085ef1cd458f87270d621e7c0648c4105ee38ee34c86971b650bde0198567234a1f748ae8a0b05ed37762928d5b247e385a620c0c9188216142c1864a9883032473080330ace46943ee915d0e6a1c9c35882f718771a7c6e14b0f9c9e136462784b71889282e2b3853d0b0a160c3258033249d192e2928d69247e38aa17bc0330ace0e54292852305ee390c73091e9234a16943ed916d0c9637741d191bb23ca36840f1883915260b045054a938a4a0fdc6208c3b09f62c3c08a8a929bbb148c2458e4f09b2314a603c5250a4649fa325c5250a4614fc30d81bb24fe393a17bc0330ace148c8d287e110be0bdc2458c5318b213e432542f78ace149429180ed05ee118a3cfcb1f019214942918e6b0aca1e7c60383b11bf2377472383a3237610246cb8e530c46388634b924e9bbb2c7c3cf83b10876122c1f68b1f0f3e03241d8843b091632dc11583d501922c7c73585651bf232dc70d80491b0303546624c079bfe00040028033005637e465b847308fe0f4c7238e531c36188424b8c068f3f1e7c019802b1bf225661f18cb68f3f39ac8f28e470c4203246ff85651c6a021c1cc809b0e4e149439a85231bba10c473485bf07be1ac472986971896314c4ac843f092e1e7c6c080129bbb37742108df89bbb38ec8f28e470c4237fc2b28e35010e0e648d287db100620e46ee8cb91c4137768f28e47073214946ee83f7186538ee0f18e2185c6365a6ffc5250b0a160c6ddcd5d247e386a6c0cdbb1c352c7e58f80c905de36026eec43f0eba36ec70d84970092394c1f68cb69b77149491f8d5d07b2011c65b4d9b806602ac3c392a88fff17442fd45c9886e1ffc2e44d81a3be026c0da81bd0a4634d4693819f1a5613646818b131a4e34d48ef8d2b09b2148c69dc0a113fd340e26c8523177a) (ReplayFast.packedGroup 6 0x3243978727036a06f417b8125002633f4734827d04ee18541c78dd91afa0cb46178c1307060c5c55941258e72071439381b50a46319c30a8d0904fa09dc1c7871b17d2309a009c25f0a4a148c00986151a12049413e82770822377c6c18e3f038207841cc83a3237611cc6038d9d1c0a186c18b85670f61004e009811d18b90bde39380c90e6a0bbc35981b50e4e215c17b86151cfa370434c8bd7057230c217bc541036a1c9c42b8739038a148c5ea8c6718de30bc00980e3053e3174204847f17de0bdc55d871a8a8339a47358db50c2a1a64637401380262ca217bc727036a10c40e081950c2a0e3c5ea8a13056e30ba0e0ce3f09b2393206fcd35033234fc06f8d410dda1cbc3938711038234fc0648727036a18545ea8a13056e215c61740df8192066469f85631a6a0c1c3978727036a06f429181c105ca0bac68a832b0342346438b8d17071e078c37980df15f634ac18b839b0c52344c55d8d270b7e09bc3b241c19a6a066469f8007199a032439c872f038a1c9c0da827d04ee346438b871b071e1bcc30a8c2f17de0aac5094199800e10a472d842119cd038641d85a681bf477c23386611a5e1a7c57c400981ca18a43de4007800e103c00440a582fe02aa004c007157603240cc856300120c1c68981e10b82038469780a501be119423c84771a56350468f839b0c1d029600480071576344c0cc8d35014a35040e0840b1a3d03860048199000e026c064872f0e4e06d40de8735096a15046a086b10d2e038469a819f0e221bb417b83b118bd03866a08697096a2aec68985c103c20c1c2b183a101be03842358d2b0736188472c40e18a4a148c68f848f072a0eac8dd87db01c2345206fcabb1a26158c2098d1f0066037a2a0c007081a02921d7c46d23bd02960048199000e2aec68985c101920c1c2b183a10a4a148c2a08d2b2376477c68a84711a3e0e541d583af0fb60c5c0524541801234d41cd81990012001c55d8d130b8209ac06483070ac6102c68f8033075622443ed86f3014b029468c40098332001c206800883531e6443440dfa34a170413580850066170a061d2a523d1002620580c91576030c0048d71006635f42b191a50fc2217c06f81a905de36120d4c6ed0c85037e30d8c071af20bbc31085408013102c0648abb0012186c60381a90d21002600480c3081603242b1872f0e4e1cd417787110d62037c50585a081bf170413581e10ac62a4c6fc8e0b0dda25ec3b2400984d6078420580c90ac62aec20481a90b921a546f7839b01be214c00446958192102c20481a90b92158c2d082ef1c9e18a473245c98b9203222d0c3950b8207842d041a98b8207842b181a9072a07046ff8e470c1f18842d0d1cd075506a62e0826b03c2158c6f78a93035237e2061c40b0192158c55d869508120bbc0618d711bde2a4c6fc8e0b03c209ac2e081a987361bb4310876481872aec1fa80c31b0a1a646b540c38f3e1ca42e0826b010a00cc2b185190a4622442d091a50dd61b8c33687db0fca1f7c8b38787235633fc11f932b1a96179c1b984fd09fe030c3078c3d03524a3a3cfc26b006610240e08e470c42168234acabb01921a5434b8d7b1be6394c0e0c395038246b41d5472985de39aa34ac0c915761a4617785408b4317040f08563072a46943ed87df107246ac2d085e68a83158c7058d850066469413585c10fbe46ac8d34199819234fc0cc85650a8106660038abb1a7e026c0cc80330d21066606480071a7e2aec04d8199234a1a4670284131cd2360c3978727036a06f429182ef1cfa1c4417482e3065a377c0d18d9d062e136e3788afa833334fc0cc8e4d0fc2217c1778e7d1b8218841bd419988e647942048c071c0a11d472f861b0ace00cc7108e7c824b14942c285830939037e2e088390c5218846c682e71c15004e27d8c6a801338146b885c1234d001e009812501be1094064803302ee1e7c003841f1bdd001e20f85630066002400180070a4a37b454985bf0c2a09c48d3885322da20e42008621087a382c2438c4881bf004c09281770192037c348863d0d2a393431087290332397c26d879f883e381226dc6970aca493a0ccce3f010e032423d819907da330c11580d51365066610c81991986035426d8c7483331c9c39a81470d660662394c26d0d8b0ba46ef4695884a004a348c013024a037c21285408b8b0ba46f0454185de39f206fc1250026032406f8541090a121c7218e0b0c2a09c46fd454182ee150434886150b891a461778e4e8b8b16fc04383990ac614942918271234e1714429885b22da1e1420080ab02e2145c36e91a512aa312421e8765083e2a4a2e4c5850b060bbc325454185de390a06fc0c90ac6004c09281770a8209c42e48e2d01be0e6c3108615083e37b45e091a512aa1f6c3ef8839235617042f48d770dde09d46e745c98192158c0bb85c5083e16fc1cc80c90ac646946f78a930c4218548d3885312aa20e22e2c5bf010e170e29187e50fbe1e1c2e145418192004c092848508f6150413885c48a83158c29d85410b7e37b4718861507561a5c4a687dc8b8b004c09284850192158c0bb85c51c5a37b41cd86150e520eaa2e2c7350c7a1c9c009812508f61ac424280c902ee0e642e285631bde2a4c6f986210d2e469c30a885312ea20e22e2c6151bf5170e8d580ab0bd605c42a1c6dd0a2d)))) (q (q (q (ReplayFast.packedGroup 6 0x12c009417589b2202c0dd404b8096356c0ba83df1aa505d60ba81ab8ace0eb20bac5250a46037406d8d59231e3522025c523009614941d191bb1a9210b46a985670b3e4924009404b885a354c2b38057060e356424b804b100a45843f487e10782013600091a48097015c6ac8497063210b46a985670b3e12d42158d5718e60c1c2928519085e33440038031010e469407c80dd0fb61f943ee848d088a110c3f3878722ba189436184e107820eec026804b0866143c28884251aca2c740ba81ab10861a7430985a4885f015c21684971aa6159c2158d57060e0e9c3ed87e722da0f046bf800b080213642e44319885a354c2b3842b1aae015c2928523085e33442138d5d074e1f8442f83191ab2125c26c8c44863314942918318885f10b46a9856700ae167c2158d5718e60c1c29285190a46001c01891a50fb61f843f3880310be10bc6ac8319874646ec8ef8d49063235a2217c0dd092e311c6228c330782111427084df086a10cc026862513fa31240e9874f235d10b6216842319a110b625a81c3036a06f42cf809b000e03e420f8d5d033e0f8c0bd814b07622882215c40d0b3e104466880071aba2aec6a2840b1aa6159c01a91a508221f94668878702f6098c995441d8afa10ec39c81c3037a1cd401d8055045e0b940f7830301ee486c95b820e882b06d40de8523085a067428b40df805a353a063c7270a4a1cd490986b309a9015e06385670c1e15943258563093a167c0098057085e0f342158473082a386c70891df10ee171202bc0c70aca192c2b3860f0b3e004c07c8057038614940da847d0906052c6dd848301f20fda063c0df0762031a1fbc1b5037a148c175866703422892063c0c70b3e015c06f83df002603e40e181b5037a052c20f8423033e29f470d40df8c1e167c00980df0759031e2cf8013083a17141cd80570b8603e418383cd0c1e22143ed87e50fba1e4c8ae80c707ee484c90343f780ae170c183868f23d208b424240c78736037c2e1802d01f2190c0e18525036a14642918ddd02962a6454e8a911536233c07e843d0932031c41c8159039e0fdc3028436883b1494291841c893b149424e460f8a4a25aa2e4c4271ab90dbe23391de81bf037406d860f0b8a18e42e4405787b2355402a80df00ae152c0e18727036a1cd4117803b05ca0bac0f78485071e0c0c6e6873b038a08a41c1829704f20dbc713460f8a4a148c06b80dd08c6171206fc0570aae14942cf864b0aca037c91f83db07a637746a986970c96183c44c80128c1f149429186210c46183a06fcd5500aa015c2a5822f007607bc242859f002603e46aa864b0aca1c9c39a86990d661a541788a870b8a0e6c310864710d621bc8d580de8d2b1cec0e281c30e6a0b7413a8303052d037e34c859f002603e418381b5037a37343758d750d2a037c0ce921d1c4d1bae12f8abb04f2384471385bf22c51a566e681b50e4e0e3c39781bd065a08a491140578b3e015c6aa80550d2a172454385c5090a004c117803b240a49b414282e50c961a6431082cd059e1bac2b286471bce21ac1ce857f0086459c013855f04be020c12285bd047e35d2375c6210ace2262362c0dd02011a5602b8d5500aa070c39a82c5060608bc10a46918f66078c41c82c90b7a36da2e4c5250b91190e2928c77247e31ca1e7c5470f150c1e2cf80130b0a160c24283071bba1a7c39a859f0e4e1ae40e18525036a148c07c814d11b60f3c06e80db0c1f17148dd85c99b1e48fc6a443cf838606d418380f9029a160c2c28ddd090a1cd42cf87270d721a7c5508533075a0ec45494307879e0b9418345c58a4a356491f8e128b43167c00943078b3e004c2c28583090a192c34c87270e6a167c35983070b8608b429280f9005a484c26a85c9001a1dac03643078b0a160c24285330a7a168418385c50c1e192c34c83e7249e2a4a307c2e5079d171601a83e715250f3e2c285830b02070c39a83030b420c1c1e78d550b8a00b43078ca68b8b16142c185a1060e0f3c6aa81c30e6a0c0c2c085c50c1f08bc90245c58b420c1c2c18585090a0f3c6c780db0b8a17262c185850a6614f41d681011526473c23e887306f6192a2e2c5850b0612142d083070b8608b42e283cf0e5e1c9c0de87350b3e481c3598a3905d6196c0f2832b1b9a2a8c528833b14f50f3e2c285330a4a48fc6a483cf01b60eb454945c583861cd418185830b0a160490983db1aaa01fc90245c38a4a329c91f8c8c8b43167c2a0c0f9002512162928dab247e3532239c5251cdd10263f38d72833311d48f241258c8e479c2d34013824a109c00941258026001c66680c9024a34242b1817719ea0e6c0e187270e6a336c0cc830519a2077c2c2822305de1acc686869925ea10242428ce71c6e211441c80df0b7e335455d8cf288132fec17a82e319ad0bde3f386ba8333149491f8ced19b6049468480c90e4e06d439a8857045218540cc822f05de1acc68686991705066630a85830ac605dc67a839b190601246de88450fce0f0424b819919f2037c23d8cd5183a280c55d8383056e33cc67085bf04ea247c41c419982ee33d429186211a1a10f42438c50824b396c2158ce681bf07842b18cce80271cbc393819901be305c06f819900260bbc0928e7d1cd61bcc2e24125824a1bb437886c4824b39a437782e91bb1004e06f8199000e) (ReplayFast.packedGroup 6 0x288c4d492fd10ae2cf40e48531105a2cd443892d307ea10c427b833106920d7459893151685282e2ba857d0e661c9435986930c2e07a404d8a2306920d741ad885716622d0c5618b3d039249c2469c02301751b8637082af055a2712370cb8b058626fa349c2c10b462742244c8d30d261b84132826f04e21c941c5854d0e5a1ccc2be85750e261acc8448f332032137c0478259051e3f8410d8b1f166607a4505830b16b20b2c2444b3383d22db258fc38b05720aec2f089f88dc3234c3708692882f105c2984975827607f418248cf83fa49ba370c72507161cb4399857d0aea1c4c35986e117662f545e988cf07061bbc86048cf8aea42241878b0e8dc3233c392857d0aea25d41c586ef21820e0c0f486e092eb0e2c4ba88cf83d2233a4bac57d0aea15fc58f81e912e92c7e87c86ed21e2109c799840d21ba433c0198d1b0f0e2ace3f283aa8d4b0b044cd40ad8ce61a92054c0ad000602a254dc2b705662db2511c975138a0afc4d4497585820b0c59948cf96860b044e946e981b64d22370cab317651a4e4698a9b0afa15d40f490bf07061c941c5872d0e261a4c130903d12ea3fdc10d88cf14451a4e85f83830e661c94359913d1cda39c42fe8bb3176e2ed437486e10d264c12431c6190d4a21e44314a9395262eca58ec83110ca1862559cb330582271254dc57521ed234e2be88d3156615fc0f4859f0e661c94359826504de18541c58a9b04522db45c1830b0d322d64520901d025e25d41824a9b84ca09bc13886150a9a15848408f172006023c4ba82591f9a0a1410f8a9a96270aac5c84ab38c2a1c941c58bb30c2a2acc587c1e9167d2ace30a8a93857a273a469c57d11a607a455982610e5a1c94389838b161e2a4c1148af912ea403a587c72507162c2e15c82bb056a26c2559c59f0e661c94359838b21f6422c34c822903d2282e5c182b916dd234e0f488d292f70b0c4e948d38b3e1ccc392857d0d661cb4389838b1566234c4bd8a0b15f3087c1148fd892f715f42cf87330e4a1acc559872d0e2615444ba832d02d205944bd822904563b1401d929c91a7234c57c85a3057e2ed257ccb3316860cdc5984ab3a1f6422c34c822916812a8e311917a92f72d0c5518b31035a05841c7897a95470cdc19e8b33248e2b0a54dc5850b522114426914f0fc645ac8d24a93970a0d045b64a91806629ee6f191a492eb15342a5897494472dc41a28ac894173d7459949fd81b60dba4bdcb4315860d0c59948d397aa2e8c4698337248e2eca4bac28f0426007412c496b9336270c19e89d292ab1a443ed494d8e5a1c9467148d395d24c245ea48cf9eba491c44ccb6d13620aec59940098736002244ac567254d2246135889485af157416b437b8aca0dea442c22100cd1bee3a186fa90ef073c9834867a632482a2e4c1cf0b9121062b39258907716146ed482180664692408c56b22ed203e27d92fe9017076c0a446638a1e198a3afc26b0ebd190e09b8642863b0cf418e47f1839e4a1a1d5c39507551ef60f088668f631d4c410469d80761a721c6c75707191e7e2b3887a8ecb185459f475f810a170411f473b8ada4692394c68b259d1bae27f91e28d87023c045871a887314bc96884388d3b08d48d94695a23244b426c91248c9706dc0d7819e8c87080c18246138b0a07e2302c39f0b361b222e4c4fb0a591686469855e89c30314300843889bf023c12d449d8eb246c224cc6cf05960d54244c32b036e0bfa239c4cd087b198435b4437839e060a21ac1d3261910be0e78184885b0ae416189cc86df188c16340cf819e0dbc63f842d085e33e4722841f0b3e0ec40038e5310ee102c718442f86de31fc2178435083e391a21ac42f085a0dbc2cf843501f2001c20f8cfc886b015c1b78497083e167c009836f085a10bc29281b5037a33f40cf843702f20bac6ec442f80ae10b41b7859f086a125c27b8525036a06f421e8437033e03e42448007085e13642058cf2887b0ec424b8525085e13ec623443787622c4221ac4f7085a0dbc63f80cf036a06f42cf8cf5000e03e40cf83e301f2070c0da814b076229f2217c5250a46125c622442d88460dbe2cf836f00250fde24b931e86df0fdc1b78567019e10b49248d94885b0dbc0678567150e494c72243f786de015c2b38035234a1f6c3f3830707ee0f0400683ac87ef0fdc1d7836f00ae159c01a91a50fba45741838497085a16a430a84251c9910b61148dae87ef033c07c81c3036a05341fb441596e612dc5bb43f7819e015c07c81b5037a105421683f705d60682216c5250a461076318846287ef14941fb441586de159c53b43f7891a2a6453e84971c8d0dbe06780570766167c1f985a101f2033c0e181b506de37bc1d791df1bf205341fb436f8b4203e420e804a819f0f7c2cf801301f21054067836f0096015c6f780dd083a328c0168d4f0eee1e3c0804415819e0dbc02582ef082a37bc20e822b19451056177859f00261cbc0e187270a4a06d40de873507ce11f417282eb071e484c181832b09aa196c20a81a1085a08b464e8a23196d10b62918da31b6a05f418cce1d1629033e18c80cf06de33d42cf80070062159c8d287e50f2600c417582e51ba2364c215c1790ebd033e18c85a1006a0dbc0678567234a1f748ae83071b7a10a472643198ace167c929801283771d2c928404b8b3e)) (q (ReplayFast.packedGroup 6 0x1a963528d1899eb344c67a42b385660ad415d89bc9aab01fc58f4d498236053a589c10902911efe0e9853082ab35243df81550e4a46c45894d498f7e29626a2c44d095d2fee0d6838e975f0f542594bad8cc21ad258fc11b256529561d8849294a7172c2fd4a0b8a220692441d3170d820cf444186f6938f16342dd4975863a0cf40ab92ba8f7f055439286e12362198a3a9c2af133510e642b81af1ad10bf65c481d1855e270a0aac15508de248c8f087bf0e4a1ccc21c8a592362233c5d98b9910022f1c3a98bd3179a273c0e882fc8ea71c94399864f09a21ad217ec753061612dc29882fd105d20062628d568d470b4c195443982aa2f02216c7fd0abd0e167d986151f610bf643c82fd0c7a4bca167c1fd059d05560aa8439085905563df846f02aa0e1439287330d450e16305860d070a35b2351c5b91a890e162dc883282ab10e44ba8154859f0b3c18041558f7e182c306846f0e662c7c4e38bfb1002233c1c28155096e138e5d682c313950556339874f02aa0b0c0ea830b1396333c417887905fa18f4351415586ea1d3c28d872d0bfa27145d681d3018a4b4c0948ccf07ea20bc415880d107e1db424f815509c610ec27a8bae92eb10e4305860d08de1ccc5fd88010992355c50548338e4a1ccc32886b29003355416189130abd1ff61d1839f09551c7e1d186390abd10e621c87bf0b721c941c582eb19e5138626686b888731c948d88a570e4a46c452d874f08721efc26e87252362146c39685fd149e29244c08a5306ea04a433981d3018a12dc29892d3105e20ac1fa880d107e1db424f84e302aa10ec27a8a5489bb4abc0fe883488731efc21c87250e66131c2dc86b8887310e4399872508de35cc5e1844d098612bc0d7885688731c948d88a571a9211bc3df8d730e6625d428d87490e4a46c42fe873314a2113426184af024606dc5278a4913020dd433981d3018a138421c88010ffa13dc3cd871f1066137452a4d7586ba0e2a6a4c3b308de35cc3998d490e4a46c45284d738e4a46c4305860d1adb23142af4d6b924a157a48ec91d0abd35a616783029ab30c2c05647bf9ab2288a17ec67902521cb4399880d0f7e0bf26b2c2cf24e9357609c84b085fb127c17e843b058a18ea6accc310e4a46c26abc44d23a93556453855e9a93130c22684aa986330c452c4b0f961e2f4a6a2c4d30d71340e09892be8a57340c2954cd78962335c2554d4181260962445c6bf02b21bdc445818286371b0418d4d3fa5424c52637c465086130c66378c309a7704a424f4d2797fa49f268ccd1915a50ace5c282b31425346657482b31345344e58782b518e934268bf852c9a0745fc2174cf597060acc5084cf38e4a1ccc3594ce385460aec4f04ce199c20aec1578b8e99c3277415189cc99b7264c15b8a8a8dc3275c37048638e92218a66bc13508c133560e783392465334627984ed02ce47d2237c57908dd333e3a78530999b1d3c2944cc393ae1b84589c9cf16262eca035c06b1b1104f68b8813c995b1d3c58e853099531bcc37790bc8787162c1e14ba9a35645745d44ca7908a453c6464ba98b5214ec2f3413b82760c124e3cba90586271a646c58b1b4910b62168bb0870b2e5c16189c0839b07341a18384990714449344c7f82b24af496a4c79893a2baa0d4c51b035221da37dc4ff0fe2476c37d418789fe1fc48bf818695f31b0427f926a8d4b2be415a86a495f3266415d8ac295270a7457c8b3f139e0a9c5c84a238562288c549405ba47e016c1494c7785720aec4f84c6b85720aec4fb4bf7861a2fda5accb6d06162d62237c46f03d231aa639cbed05422842635cc7318d531d64dd82bb170531ce392885703b631c6637899305662902637c2bb056a25fa635c1e905612a6e79282712185275e54d82b905760a8c4eb4c6798ce3b0c10f8e9898cf08ac10e8fd696172fbc1508a12831b02340c6429d853a0aec15182b513550ac658582b098971b743244c4980c2084a622d1b700e130ee0238cc497fb032c5fe432183720c84149429d987626e414e89de98770a841598b4c9867264c60bc2a114c92a6e65489f5053e277a158ca9b056226e25f4c5070896122a549ca93167d03ee00a80fa96e7295c25b8a52965b0b044e44af995f20aa416089be95f326a41578b2c8fa700bc65e466393020abc52346178f0e388a2b0c30b14910c86190809524f91226190825a88df305c237872516e511be60b8af90c2e12245d985750afa15fc19887250e6607a417482dd167e1acc5e98be9218236e484c8f85208e11bc3d88bcc88df00d45e080db0c461d341b885610e5a1c942fe87d3234a198c3ed8bd50f661b7c23782c6982f305c392885703b607a4618c981058228ba60bc1e914452ff6047829297f729345c5c2c313012c3e96689d095f3185c30a81e9167e273c39282bd1715185e2ba857d09121c9439986170d6642fc57c8bd3161e2fa61878b8b97662dce8d88a5895f315d42be913d22a215840f487251446215c0ed90bf05d20b747dd907b006a4cd45174a0b93920b0c5d546178912185c50581e90e5a1ce43928733167e2be416e886724ea485a505cb0f045208ac7624773a46a1dcc3d8406ba3de01aa30bc4890aea15f42bf8a0b03d2185a59ac04919892cce34c9136963f2ed4349c2c313a1185e39987250d661a4c30b85fd1682) (ReplayFast.packedGroup 6 0x36ea967c49726494b369258e3a9c8f037406d8e46a587188c3108e479b2e2a1c72352c18c42111a95fc4ff039e4b22327c65d0c9e157a95ec2ed029905ae31884710cd1059e0b58166a5770bac172832aa56f1f9c1dd52b382da1b6419552af9c060f9c66052a1874215dc950416782ce009a66ac7550d69100e2018cd4a4ef05b493b52a98a1613b2368c6d10daa157a6a2c0171a894a9e01f80ba8007148428e80028a074a040bd87f7104e140a950c5cf0abd034e01980d325014a76290851d0a3630f2411d28d10461402947c01f024130e6290851f0a3630e2001c7eb0fce1fd43ed83fd00064692940c5210a3a4a02280c51d0a361bb4280528d8a4214742df83fa94bf148428f8a5ea50f0fa473b5285903212ea940c08707f949fe28e851f01ba110a411d16d104549c60768026a4d301241de525f8c520b1a927c69f0b5d46be28a91aea4871d5c1c5523384f24b72916c5bf0801326e0238c9a8997132c03844a1999e4a14250522386d21c628a0d141042d484634384b0a4170e8c227923c86470c8c96b51efa3de0a528ffc157257649928f8c2950e36033410a46358c6e18d439e51ef8196096a8f4c591042918be317862d0e7936ce0e58345014206126bcc3431af136c66d98db1038d19f633e867b0abd45f668d917d1a09479e2d891e68f7f1d3c3df51e78b6e1b228eec5e9252602a2038c67f096101be038800100dd476e1a992e4969b0ab45a689b905562db24d5c5970e790ab68ed82c3055a26aa8edcb47055e26c28eac027247a015414c51cd96de26ec1618b82a3970e841ce8430883b124c20e848ca257448489d84d9225547262fd8430a38304bc0a44c858aee32142fd4c77a38231dc16182b7178147068e089f097a7284415b8bd2a383280c15c89c898ef2eac63b8c1ca3772ed46358c2ca36f152c2a985faa35f0dac2fc8718a34f17342fd51998cce45ae2878718820b02e40d240cf819e032207fc105000a03fa035c0490c2a158c115806aa2a32b1456982ad15912b1e19b8ac698072b245b8833d16b92ca619b8b2895eb2bd46015145843608a47f04885805a22126bac7571ae90b3e34282cea17b00bc39d4d658d0a359209dc68b027531262cd8c489ce70e5c739501b964a47725b9cb7314b5403e10d82291fe1401e01d8bfe9fd343ac10f8fdc9ebb306c57e84fb1831396602a8e589dff46942808ead904a1f7a17bc2f70fb5396e2b680351cb52ffe2bc81ee90c719cc2d1886297eb2fd4184830f17fd39e68598e6f843e3f5251dca43096e28ea58ec74f163a14ba736c5bf0b82401a614c575138d2fd6614830d17e92d5e5b58b5706162e02645c08919153996019917a973f2eac5708335173d396e90891a49cb316541094e4d805e45ea234c4691b39390e06d80dd1d5938fe42f8e3b8c42192271bcb591705311643d802f188938b601a917a9b7b18e46de452b839e14aa713c1e7004d15862b08a5a9c474bbc22e4d7982b213ec21b4c118cb61aca54ecd7915392c961cf839d07e52bd6592833706862bd2592cc11066a2c92400c0f5091d17d630688010ca617d24a6c0ed0c7520061b3872d0e4a1c4c4a6865323c110b640084c5085938864cf89f89c3b01fc11b4e13a4ca1f2c3b387f09c23181c3f8400f801e0f026ffc04f03f5378e95a882a941704740d249eb823a282a4cfc99f13420cf44f5499f866e0d0c4cf4ddb86a20cb2580c4f9160137361b08dcc8beb172c2fa855e9b9b17e48e44dc586c217e428791c89b83130c8c144178e9619c425b84169b7b03d42304db986b20e2a36fc83f0dbe1a826bbc2cb1aee0caa4a6c36712990f0e02783c297c32f844ca4db78a0e118c2474da581da122a295c1570a5534fe27f8d3e98570d441658cd298072c0c601833d185536760768120984f2af46d28ab6951336746138a891b4b12dc5544d9d984e2a2425b8a85055a29826c8d0b50c2a42ca6c2ca7306162a2a6c1c56b1669190e3219302985f3fcc1439038984f309c55e4c05985e2c1419e8c04984f2a341568a6695132adc6c18a8896132c2427d8c269b070ab45314d5d8ffa35726bfc5851fd135a63198d68830f073c0c34d7b8ad6331258fc08d0116071a21ccb1f0872055439291b105612c7e0aa84391af60adc15c807f163e280a6bdc43902aa1c948d88d7b00fe2c7c63b4d7b88721c948d8807f163e3072589d1491626009a03cc1d70226483c0d0807900e64a6a68cc4b7025234626bcc4b7153135de0db83029ae70e8c1ce848a9ad31c7c2474d458046048266ac50709d910e621c815505420a8c4c9479789fe4a046a287cb04e21e5c66a4439887205544c18d57857629926a2c3452502451498a4d1989f605644494d0989fe342443b4d1384ca3c2257cc01d019a49f221cc439156e10e40aa82bb13212ac601f9178952b2a541378261201d2a568018265211529b680d8efe8bfb12dc536443995f22af457c8d1302aa1cb439285fd0e661d2c21c899314e62a5415b86731516215c1c581ad035e07641988a29014234643df92d3037620bc1fa8ab1101a13d421d84571a762aa268cc4b5096e2a7c6a28aa895f3055415d82b90e4a262442b838b039207644be833106920d744c389970bc22be221cc1551a261ccc21c82cf056110e668987250e6610e2689c15508de478444f82bb11b1))) (q (q (ReplayFast.packedGroup 6 0x1d2c4b7489d84b60a5213dc8af004a006c44e809b01764a0c46f81e504f623d4961890a92db25b44b9490b92160b044bc5385899a472e1ce83a30cc2122a47ac8e911e909ee9c2827b270d23d60e591cb18fe23d41608940a3971e5441687f112020b044b748df804a006c44e88df017547263ac8db891bf4d44460489da392227446f82c111d922766ba91cb0bb6472444e890b27164a0c47a8907067a1b043758900a71715442ad85faa7131af4276489d9aea472c2a8855b0bf64a0c44e538787420e8c96284ed03721cb438d489d84be0b041c98979113a2504944896ea70b0e841d192c509da4e0e0d68721071d25b627d896c9a8f0e841d18d46a3930e741d091c908624e0c2fc8359262223729c1c5510ab6472c6ba85faa39315442ad839d07421b740f291c891d323a427e84ff12cd23a647584f911d14dfe47284ff12a525161218282922704c4256467f8cfe1ff247dc11d092122be457937f128a0aec48981e511f54e061cf83a302621324256537f928a0b044574d73867a4c5232cc6591ae54aa61d083a30d9a4aa29bec16325894de64729379034a044c468537b8c02251a9bcc8b30172255c15d8916a6ef03144a3537383ae044c0d0494392864dcc4595375855624b29b9c2c312ad4dc649d8cd9129d4dbe05c8916a6db1a0418181af072105760ae810d03414dae0ec835b03411c1e28784908e031c1c380873ca6d315dc8dd4b4b96962dfa9b3d35103dd4d9627f81cf24d52d2e4db82af169517362e585cd0e7928c651882af12fd39a673482c1057e262267ac5f70be2157a587ccf5161d4ba697481db26c71c8c42b5361857e27c28ddd1e10abe174438d4c1386ca0692602d1bb14812ca6390863a95ef30145948af70686304a594c33516514d7e0d887250e354d765ec91550f7946ee4c982bd151539a64bf8a3705862902230c63108c1195e39987250d71193632686570abd30b63918db896672ccc8994c1d8eb239a25e9d1cd17a60b0415f89f697a7284415e8c2c8d2746ec5e98c6b0d25280e5018b79057a30729adc2c105862d9a51dca3b147d2d3e5a782af13754d66163905aa6ab0bd40fd4ba9806646943ee915d0b5216bc2c2935504e22ea29aad3551fe5184e1328612a6af159c1d353558d3e3f62309c2870b82184c005823ea6a70bbc35b52ab875600cc955504785ba411a8acc26f22b14bfe2378a5284af174412b4bdf8ab24bfa152c153054a2f7a4fac0cb0f390a9615382a513e92f7e4ef82bd17bd4d461ac9310a69f0d6c785534d8076079404051a1a3423f529a3c22f03dd4d162b68567218136de6db8492a68702bc6a249ad93620c2c4d64ba98fba2ea43ef533da67a3ed417490eea67b0bbc1758f92a6770a146245339806a036c6745337a26a0bac8754ca585d243aa120c317194a090212bc43f04ae024c14c53338fca1f62997d147232e48fa995c03524ad4ba60ed92e926214c6689991350dde43aa40fc159103d4c360e784fb0a5d4c261ba867310854c1e09785ec858f188c1635255a4aa03fa061c0c30f3d4c160ed91c0a5ff091c44752f585ca465a977c04725dd4bce1748282a5df088403652ed8afa07ba972c02b00d54a1694287eca3db08548f680590e354a462698d34a48b09a42f5915523a531fe0ab833d03092ae627e8c7e95031d64922481f839e13ec8e3881f09c921de43b89bd05862dc243bc2bf058227e2052c08701490dbe143875e83e71ecc0ef862301b620e43ae81f306dd10be55e92e5085d19de2929290885f10bc546899505862af2217c99515822ae43a2867725062a0443b882b105a1f243ca887106be28ac27f833d02ae499498a842f0472176c04d8359050521de33b8ab910ee28ac1afc35f1e1521de3f88ac08cef296c15d8abc8ceb1f2427f86c102ae499419e9317262a225c43b86750cee2242972c995058635d454652718c42037499944a989520f2a01cc03924e14b8e32085df0de94b760db832aa5af1d641c552d593164b5452882bb153d34663a58d18a5ab2a7c0f28a390582262a351c6d30d454b0e1b09242a4bf46dc8df4f5786920e22735c515244539a634086b89cb3039492f4e539ea61a647ab4e478e663964182413d827a071a2b0c561149938d62b585670ada44f270dc5670ada44d26fcc5530a9a16ea6ecc5570aa216ea09dc729189204ea6ddc681060536d616682fe9b2f1cb41954d7da536067269ac07f029d33f601881790155335632d8cd4996f0e9c925837a858f161417a82230b5621148a787b303f600341634c7d808246ca4acc27917fd0ed61da80131c8e03244ac81ab1bf10ed64ac8df91c3631f471a8abb082235f467e8085081e39a42b583ab04d617041da87df1a6a46ac17782e90bd639ac3778dd898fb25646fc8e1b18fa33f404383b51a6a0bbc7358db50ada4b0c41087e110be191c34d83eb1ca50ed61ca8e47196e0ed47354cb79c8e0b941758d971bb2078c0bc81030f121e343ae87811b7602ac65b92d384be1a7263ecdb518fa34d47238e1b07de32dc6dd822702020f3c0364c7d9c3625646fc82ef05d239ac6ec856d085239a42df826f18fa469270dc9591bf200bc969495992b20f84064495992b24b541e68e1aa5ab108c67e859f002600c42108e6900d7035403552d387de32da968d2ab10f536ee29280470092) (ReplayFast.packedGroup 6 0x1f943c380a5010e33f405380ab03961f8442f87db0f6e22b41b0839f074622c4855909f216e22ec8dc48b1804222fc9a688b08f6f0bac31e88ad0476021c019809b06c20e4c1cf83a305ca0bbc3db933d21c2435482880dd24b2078c3ed87e50f661d743c98e59009e040c1798e95045e486a3dbc2ef003622b411d80870f6e079447787870fca2082477c23b06c233f47c088e9917e48323dbc5510ab617ec33389168593039418b82c90f6e474a456c23b0066021c45685670a7214d41c9839f0746386c892911305ca0edc838401b8476021c0198393073e0e8c00d85350a7215b42b59137222a449c17283b720e5006e474823b010e00cc1b08551003646943ed87e50fbe453c3c391ab014e1ea4477920d05864d9c45748ef86c20e7c10c8235045e18541579113191a3fc2474c23b010e00cc1b0839f222a46943ed87e50fba453c3c3915d014e23a410c8235045e44cc7f98ba9055e3232474c36107de44cc1cf91150b060d84906855100364d9c45782bd058616a211dc36107de08ea451c11b091d1a862b68569220508ee11d88e92476228c13e921d0d420e741d083a32202446489291332632386c89a88111c7e216211dc55111d2228c8c986a107420e8c31e82ef05ca22b488c9125266e40dc7d8907101ba0c5c8e98629047522b61f7836091471a844748f49115a0bac78e8f2f11463762456c6a11e9223a4456868f1bb122b61ce8f391e9a15b41d18f45115a23b690a86468d4323a41d1859f11da1a847a28f1d11de1adc7a6869904522422477c56705de494c77748ad8c4218a47a682e51e211a86476855111d248ec90e919304fa1a8447789070c2a30bc456819511e523be1148e6e8d4348ec13e8551232648741d09239050a065435088ad11de40241c19014915b22b485a48ef8ace18549ae48ed91d248ec1ce8f39243a09f488190cb0c2a23b491c819507064252476c39d1fca087c48348e983ca22e2224c51f0a3a112245fc33107060ffe98888ae876f03941d487db22da200c3ae83ff076e4c7a45dc6210c92200c8b687b303c6039465c82c9263e39cc65f8c8b23fd22e645388b192460b0c1578195121922ae3a28d08915345343cf48a386620e0c96b88ae90cb08c410a483185960c0417f872b25b9201e2b3879f254a362236fc56b10f50d8636f8361100e065445d82a91151201e1b086df057e22ea36fc361057a0b04153819512651a86853838321b518663b191a486c30d8446c8d4912ad179e2f391ad10f50d86451839f073a0fcc2dc88df0b3e201c494836111720abc49843618a360d8415787bf0576074c49a892b105e20ac486860110f232b430c866b0ce21ff449746198d424b0c49b86df0dde0d646e943618a3622c445e88a90c020ddc15188a7115618646668361117d1866417882b106221e443286190dbe22fe96188be915719ac33887fd1169201e0ca82c3117a22e40ea8ccf105e21e46ac88ab100e227a451c8a3120e0abc47988b785860652456c38321d9228639587210d69218626c87c6906b162c6ff4807825e07f4743883505c605221b0c4f709fe13e447a42b591d225b4477427b91fa255c2d1895a832b22bc0ca82b504f64d3c46088ed26a20aec47042b5915e06541b082b4886b16e459242b5856a09ec21a80c526a2233221ac52f056a4a0c13d81cb09ee10d49a888dd1192232c360833d02ae0d641c588d711b21c8c6f192608d2b076c0978675a6c60c0a21ac52f250610d40ab9351119514be28d8521129510d621a883726a223743f888d6886b0dd40e5879b024604a42ae85510ab6155c1cf83a326a2168461684b2856b09ec0e5855d0aa2156c2ab839f074610d448a89270a42031415a84dd121e0dd448e87f1105614bc3b688c5024604a48d889190e4612ca297c3a1074605640ab891b24ee244215ac435056a09ea21ac27b09ee0aec05083a1074625e41a2843512d249dc4a0896f0d824d941328e12886b072c0ac81850f2a20b421a896e86c335d445742b592460b04478427b917222ec9a788a1039e13dc3a7852f105a21c413d88bd0eb2472445382b5115a0d84198838a86c30e8c1d09277116e4b841b042b58e9e13dc19c82b506c322fc28788b2856b178498a427b8e9e13dc9a788a1039e22c429787670c0214841cf83a304f622b41b982b5114e0d8442186730ce222ac66c88b486c30e841d186bd0d821b1c45f88b70eae0d845fd84f4856b09ec45683730e9e13dc9a788a1039e22c4297882d10e21e543b3882b0c0214841428393056a228c26e88ab0cea19cc45f88430a161b1c45b427b8e9e13dc9a788a1039e22c429787670c02148494188a704f60ad445184dd261222aa13dc3a3074249dc72a4195915e09ec0ca93851165065645888bb0c0214841ce83a1117a1d2434a859f1bb21374455938712160dd4339883f1056218445c88070c32227c2ed9381262246c40a78431116a47443ab8195096e4b1445f88e90a511a5645e88bb0d2a168c45193891217242c4595389900e2c929c3c3a107461af42768e55916e1afc6ba88be900f01fc44f4695917a22cc45d874911621804290839d074622e4485848b0c7a1a5445a9381113d1a561d083a3096e19c434a8e55100e4e2445b490b899e227a47ac8a126fa22da13dc8af269e09ea46fc8df12e21d3c4bb48df8e92)) (q (ReplayFast.packedGroup 6 0x8ec1d1839d096a10d4245863d091a03e43a384fb02b210dc3ca882d0d22073c8e389788e8f13ec0e78745111510d613d84b5086a23f44ab82c111651a462d0827b047612d41cf83a30cb210d447e8cd5071a1a04457893b061242b424b90a08cb308ec25a86588cff19fc11d84b5073a0e841d1848b12a22284276467f8b4209ec11d84b50fa2254496281ad036e4af43d145a184f608ec25a839d0746253c1ffc11b0919045613d823b022a05c49bc8369022a08ec4a9817126f20cc49be895112ba13e435f895707fe478c45943ff873a0e842ed85e126de10c2164c94f102a254a08ac23b096a0e741d18115091909ee46b823b096a234416491cb04f50b262ae85510ab6155c2d0427b896e236a11dc427047508f631482c8847712d42ae85510ab6155c3488747047a09ec33f84b70b4222c4473823b0dba229c1a183fe91631a4433f84b704f608f43a388b08cff08f433f88a391b6355448488a3117922b60eb88ac91470b044bb467f847a12d43e886610d6e16e446188d9057e065415488c684f70e7c25a83a3095a02943a381af036e08f4975827b118108f634884b50cfe205411e894e902b12dc4ad467f8cfe234221ac07f086919fe3a38a81115e12d440a82ef0d6e16e43d184b50cfe22ea40ad2910e8e2a0445788fd057a22ca3a3c691096a0bac17491fb11a202940a7894f096e256c1f786b68d2312d44a986911146235a348c9530a2223ac2838967119a22fc4b084f7096a23bc348874712e21f4446b47b5902a0ea23a3c747006605644b987410f6a235a477c953119a25cc28888eb0aba15442ad8557068a0d0c48e81951262079448082a912dd23362878952917f12d405288d691470e741d182eb11451ff61988343150222ba3dcc2c3055e065445788c7093a24d2145c74f0c021ee213dc39f096a1ff41d083a3095a06dc39584f505160dd433580a50cfe09ec45f47b98f72210a45fc8d711b62354466852f11ba1d2c35f88be91d3180458e48bfa61a236497c882a8f6f0b0c15787b69177258c15f88fe914f141c4b084f7114e257a458c4b50aba15442ad85570b42075c08a88ad833a22260db814c8f471e8c25b89528fa30e741d1866111451ed61d487e50f26046c35f84b523f61ed431e86f7111204043e880dd09c9229e3a5839d0746228c4b286bf0c7a1bdc44487b98ece4c323dbc195125d1ed61cf83a31f1a125c7c847a392b6234454089428e8f0e741cf83a32192125c8624691873e0e8c7948361892e3cb213dc50f04f50a2e25a839f0746029466c88c884f712d411ec0a511a108ee287896483f71afc3a386f6814b0e7c1d1891280431a04180401b8036097c1b0869d04f61adc34887a3014a07ec34c802105d208f4145823a83f702943d1869104f60d8400d825f247608bc1d1912905163fd2052c7a30d2202941b0801b04be1a7413d8e1b247608bc1cf83a3224a444c7f8858b03f51e8e34883610036097c34e827b0d6e1e8c17482dd004241d434c90708f471e8c34883610036097c34e827b0d6e43ac87790510d320b8c01047a38d22006c12f8551004a156c1378261070606544578259248617ec81c469180361a4482282dd210a09bc13690b508523c72348c3610036097c91d827b0d22421417491fb00fe2342350c19512591a461b0801b04be48ec1d190ab01ca09ec85b8621045e3f5434e90b30b0a0e7c84f80a51c360864012839304de098485a900924661a440ca88450572362213dc0a50036097c1b0923b045e1a74012839307460b9417782eb04f642cc85590851f0241147ea85670b0a098442080dd0c522554804427b8036097c175923b04320d8434e839f047a09ec11d82f50516396488987b522a620d211dc3610036097c91d822f004a3f74137826107063fcc11d8fc2851702942b3858503f509ee00d82eb05ca0094828826f04c20e0c839823b1ff907ee17a81fa847b006c01283a321c209bc1308383224e40c411dc195246507ee0ef801b04be48ec10c80250ab60e4c1cf86291cb21ed43dc91530a9220d40fb823d050a096481640a58036097c1b0923b045e086434e839d073e0e8c87e90ff220242547f28583009e0294172905b05ea39643d181fa814b0d8400d825f247608bc1ce8fe5212a1a7488091050d6e159434c802105c64d62010d1fb12b5006e1b0839d003608ec11a9101212a008488286b70d320794492402185d60e7400d8361212a008405290ca84770e7400d836104760bac13d423b873a006c1b0823b04f7432c474909484770e7400d9105247608ec13f82e905ba0d6435090951f3a416c45780a780620a2a00dc23b074200cc00d80a721b609ec91d827f05d60ba416e911b223a429c8fd8fa720ce15a499a88fc84f7006c1d080a721b60d842ae85510ab6155c11a9119214e09ec13f82eb223a1adc34c8d6a84f70e8400d8361046a44642b3822f043208ec88d86151751029e00d836100420e8485380a5917e4d3445888a6803722b411d8033234a029400d8361014e1a7413c827f046a1edc456823b07260e7c1d190ef21c2435480a862103c2171c41087db22ce20e43de858b050a48e47ee40a78f6e22b400d823b074620843f0885f014e1adc13d80f905d2329499e90e1210a18841bd427ba3f6245c0f2827f04f643aa053c23b115a2084052c23b0066) (q (ReplayFast.packedGroup 6 0x9a254c0090abd12666718c72886f18dc275846287ff1bb42f4439f839e0e7a1cec54f07390ee60e788aa855b00cc1d4415382a60ab21d1c597095104ce0998db48743002491e439f8e8a34fa1cec5551ad10e4e3a2879686af0d1437d42d78d0a0b5a1a7c56b0bc506a63a281a8869b06bc1c7431f83b24a5a170c13109950b2614987250362215a15acead074d0976395872306922fec19540ad8e9602b2119c5910466481211dc6231c02191a0fdc6a90d5a1cf20cac03501ba495a0c2c2a51699060e501815ba6b64d844d941159cd23012004c00902b6134c08a415b80121a3c44f87b911b1056609082f0824f1d5460841058eb20e2c16e936c814b1cb438a401b869a491a004c0a5020a14540b880a50036002449e835726f1041605292a902b200240c1810502b6254445988e511a2254c9bb8d191276049c45782bd11fa12640fe9374824f076c3ab834f071d04160829381024d060e00d80091279041600488d0814b00244a3800912a602940ac895d07460e8400d893d24ee254427c81050a3a1d0441586bf0306056c41f860112ad056e1b883770d4104163a58528814f1cac38a401b8036029c00488e4803700244a9815b26fa006c0538159001202949bc895109f2041449d818506b622ba0adc4f702b2006c3a086c106e60024052850d020a060c4a9893b0a36056a0c2c33706161dca0adc94703f61f544218609125a065419b8184820b056400d87410d820dcc00480a5073e0e8c66c81050306254c4a8815b128e07ec3e587d5108618244968195066e1ec4187831f11fa08e495641fb8ece14a200dc01b001225720c2c30b0f61029e004801b12ba05c4004937f0012029c0e78952814f14bc0048947030605643a081fb125a065405386010012255a053c33d0e821b040ab837310d2220c3cc87d70f9a19040c28025039a029c18e41fb8d820dcc052860910861d9c296895283ab0ba4988401ba552006a0c1c15900120e7c1d181d4803700244ab800912a200244a988df0036060a0eac6710ce64dc20c1c0091165006e0ad86c70a3a0dcc0ac8009014a1efc415801b0ce2060a00dc01b02b1060e9bd883e803714743db80a50f7e20dc41581d3073e0e8c0c181d5107e19ac25981230f36031400d41d58c02006a0c1c0a50f7e20ac339883f0c02180c45b892a830345a4677415992ee10dc0ca82c31179002600488a2824f258c3db88b48013049c2678009073a0e8c28783fe824f00240c188d7014a075446a88c1047620b43ca81cf09f60564333839d0746227c09381fb0301049e2ae85510ab60e742ab83a1013602846b6850f024d08ee3a585c883f703e438341d58a12351a0c1c0090a260e741d1866711f5049e2fc8430801304542678008820b147c28e895e8013002446b4025867a489a00dc39f074624e466c89488013029446e801b09fe1d140e7852d105a1e5400488db020a2354012889e820b0e741d083a324ee141c4658491067a055c07c8182804b029427f8745039e14b441687951056207435f815909ce36cc2728105013e02740938d790049049e44d80a509fe1d140e7852d105a21c40b8839301ba05e408082c90df2225c3c4878d0c7e16fc40188390eba46ac222866f024e0ee425087a8820b02943a29251068600960ca88c7055e236200dc009073a0e8c460811d0a221242004c8dd0c7a002400d8025032a23041d083a306860412012c0090036075431e80a507420e8c11d84ed056a00944579235105a21c4460834303f62352012c3a3074213b43a2863d0a3602941708331004a1c8c46d88d51182231c46c86bf0b920cf41bb8603105620fc338867304ba232221bc93512ee0abc45e425d873e0e8c66c8d77127d00960ea80251b722382012c1d50c7a0b8419880250ab60cf46dc838f04b224440d6832c847718f435e87210592230446283431b7222ba0eac63d004a156c12f825d03aa065445782eb05ca0964170823b086b0c9c9c1832885c30e841d18105820a0b220eac0a507420e8c0ea83412592041635e86bf09da2352004c0090c7a14449be843701f21d14052810511720b8429681d3113d0b863a2882d10e24df446a86bf05c21bda082c0f90b0d002600d8009023a041421a45878172304a21ad37d086a10de27c88d4886b0bac7ca4105820a0b8619d8341115e4dac0b088ca820b15742a8855b0aae35b419881048037029423c801a801318f41d181150902002419882e1086a0ad47d68f7301ca0b2435f87bb0c4d0b2605282c8886b02941d083a309da1af4164d2bf118100260048f9504bb13fc460400985920ad412e831511820e7c7d183a11f520e747cf83a31f5a1d1431e851b014a073c296882b105a21c400486f50d7e2352004cd310dca16fc2b582e51ee6078c00485870b1220fa12ec8cb056a00942ad8337032a09747b4831705ca3dca164c3a1074649dc96284ed035a1c8421a8337059110d6471834305930e3c457423b868a0cec4714115803602961ce83a3096a08ec08a80a511a209ee24582ef0919045625a827b05921f4408a8952859309ec164823b096a0e741d183fe822b168413d823b096a0e741d184b7022a0ffc4ad4115822a09ec25a84350fa2239221ac27b047610d419887fd150222bc19a84370eaa196449e865b0d9e1c5221bc27b096a1f444ae44358cfe) (ReplayFast.packedGroup 6 0x2a1c35685711a291ab60cc852500360ec427b8523023a107400f80d7036a070c0a6873504f62a1c18183a90ae21c4468882f50bfb149453886ad0bfa29d2388c59110c915c601a8ce88333149400d83b109ee148c08e841d01ae29546f98d2f0e0e05f41758dd6823b09ec00d83b10332301c30d811d1be639842b683a70fc2217c32486f105d2375a08ec3ef0e22047413d8c070c36155439a872703321ad41d48571085216ec10c8773199239f4017915b23891c4608e827b180e186c2aa87350e4e066435a83a90ae21e341f782ad006616ec3f282190ef6353c664869b22f5047613d87350e4e066435a83a900360ec4705869b02360474388879919cd1c4627b872f0e4e148c214871114491e6600d83b107de265406a8ca28f1b34343b9c69b0ada23b23a5c80307ed09ee00d83b109ee09ea1d4c1c5038606d40de8db10f1a1e646c383a91a9a1dcc3a58dae8ee7006c1d88da90ee606646e1856d074e1f6c8a78c070aaa1cd439386b50f1a0ea46a6804f037a07140e181b51b6215c429283ef0b76054464c8219184e32341578cc487531e646c381c30e6a0c0c3c6877300360ec46d481bd038a06d46d885710e4e08cc64c802f07521f6c40183f71b5e066435a879b846248a23ccc77300360ec427b85250a461e5e8c782e709151e361eb8daa8b1f163c1e5477380360ec46d48d170fb21f943c984f70a4a148c20e80d7006a04023a5c4970df62fe498f46ad80361c9c39a8bac8ae70e0c6eb45718ae2006c27b854f0ae61ab23a3c3071a6d1d1627c8ace8e8300d492a4707806a2a9237dc4970d751be6916801125811bde08780268deb37b455d8d708dcb006c27b930a8da3192429f916288bb159c6c0414b84de458a063c3b1003502de649879f1b19006e0a58541018e052c067801b019202dc111845d00fe484a05bc14b019202dc6d48567018e477c6d78013032a05f41758da28bc716d4254433b861e358a0a5c3ef018e0bbc909801a816f070c19d81b5016e0f8c0a5801b803629f222ec01b0a46117220ac52505db10545bd40b7818e02dc27b872f0e4e0bb4210871686770f942a0833a88bb2b2c5bb84fb16e90cee1f381b503860cec0a492068677031c32d80b6838303240678c9b0f3d031e393872f09ee02dc0638710816f006c05b8b1a818f006c27b872f0e4e148c05b8b1b0e2a17e40638b1715c20ae41ae8f5c818f006c05b8b1b0bf2148c06384fb177a31442918a1e818f1cbc39384f7003602dc58d87150bf2315c5df835d0572306a05bc01b0a4602dc7068b14816f148c27f84fd189d006e00d82eb018e004c1f580b6818f02dc0e0833b006a00b406386d119450cee19d80b7038205c42f1845d018f0f9c1f280c68bc715b492a445d82e2149429185e30f1e040c8c280d708ba37ba2f1c33b016e006c1ad836909ee06f40da81c1033e2164208842907d637b470280c90b7e158c3768a0718420b0c2f146d187da02da19dc0b70da21e3c3f086e506760ea470546e5806a00b470583e719911b463688171020600d419d8e0a8da3149429180d701ba117472746c980ea009a19dc4f7037a06d40e08423033d068e30d86210c46480c6c940b780360d4c1ad836909ee06f40da81c1033e02dc0d181c503861c9c29287350a46053435a867f1b620b741818be1067603240718c5918a613e462f433b84be07148d982311a4e0adc1508bdc83830ba400d41a38036148c0d183651779068e00d81a303820d945e241c186d2006a0d1c01b09f20d945df401b89ee06d40de8523034602e4368801b03822f1427c8bbc838306f427b81b50346068405c86d10036070419d84f9140e1c9c92382b718410cee393852318aa0d040298c18838347942918dd1082210a46e78ddf09b231545de85e118a1006e0de84f7036a068c05c852303822efc00d84110d92373a00dc6d10382316c397834106761b9426c801b18122aec8ed46e58e4e148c37241c18da213dc0da81bd034247940d180b91ba21bd4208842903821bcc62d46f58e4e148c5e48c6506821b960298c24803706f427b81b5034602e45df87271b9e0cec1a08c090036306a368c4f7036a06f40d1872f0e4e10a438b46c989b2313a363c04700ad1abe0e181b50d5e053235ec727036a215a356c493180e122a33cc6210c4637bc5438d8c866f29e450d833714390b3e0fe82cf03ce07a4099852d0c850d3633c8d3a84bb09746bb83030e420d32355c5ef0be6162232fc65f0ca212a2120c6230ad21bbc2e0864910d6459c3d9824083034c9411681808d53037422246a78ada1bb455391c48d43303c8ab87c68d2315bc2fd467f953a2a8212cc5b70b6212a204bc0970bae09622eac1d724320672223c0dd088d16be2c885710d561a9c31785d5095116b62d785330b5919f6016806c8b27164c4d54009801246ea32cc00926d11936004864c8c9f002467a464380124b1a2fac0090be918de0048bde8073002401c46278012193a304c0090da1059e00481668c0300246be45c9801247522d0c0092535165e00491e68b13002433e4587801249e22afc009155915760048e268ab70024321455780122c4a03cc00900f115460049302820f0024083452f80124b6a296c00923c114a6004888e89d700248e144e780121b22272c0092295132e00491488273002409c40278012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e2a785ba80971ce40e281c30e4e14940da81bd0e6a012c0cc80e3018e36bc0d181250d6a36c40e080130462215c14c8a888383038c0638daf0346086464c802d01ba04043c585471a9e19f40238484818f012c06380e31b86006c1da8177150e11ac68b8d870dd236a20d1c7350e4e012c0718daf024a1ad42928199037a07140e181b51b6228ec0638c99034636ac1d881bd038a070c0da8db11b5e370c6d4848f005e1cec17187db0e96361a0d1c3b3043a1212092c04b01c6370c063801b076a11dc23d8da92696345a071c1c1024a006c1da80c7038211dc0d180e30332012c1a080c9002608b42938a430ef61a643f2879f1c150d061f581c183821cd4393804b0d6a068c071819903861c9c0da873510ae21fc1138303146e0b742b941c18096066407181a30e6a1c9c35a8525044e28ea0d1c04b1992070406485410d32068c0258cc9018e006c1da847708ca0ea465786210dc907061f581a38e6a1c9c02586b5199232cc34d80e30a4a066451d81c3036a215c43f821b0606170c16282dd0d8e327424b83831845049626680c681c7038c11881c50e720a6435e871081c7031c025801b076a0324009812501c61a6423b846503450496009804b0e6a1c9c35980c90d7a079410c8199018e006c1da81c3024a00b45468a5b03820d046f082dd0606368453a80db05ea04041e7805686830cfc1a08a2b0a262b020e0c013024a00b406482190aca47cc94c8056824b0324183804b0e6a1c9c35986bd03ca08640cc81c3199215940e08303192615843118c6b02490706064804b199215941838219058a1b1c310837b22be21b20d1ce0b1c9e03740d54199818e006c1da81c3036a070490940c7838606d406381a30332012c0e187270a4a06d439a854105c60ba4181838f07ca054433f887f1b2a375c1188d5b05ea0e0c5f943e580360ed40bb87350e5e0b8c31d85410aea0ba402087270a46481c08985170e2617bc2fc84a90b6a46ca0d1c04b0e6a1c9c35983eb0d69066602587270a4a1cd42918c991b8606641fb84d50d1e1acc1f28da9005e068c68b8e2d0c36188422d8dae83470b8c0d1917a87ef06640258dc31932006c1da85232426044c0bb854107ca145c6d78da90dba15b401792cd2349066602581c503861c9c29281b5037a1cd435a81510cfe36c2025c1c3036a012c17780c782924b52025c01b076a0ebc2438483009632246519341195d012e00d83b50906121c1d483af009636bc6d4933f1a2d012e00d83b50906121c1d483af009634ac6f780c725de171411380de818f1dec999404b80360ed424184870752031c0cc801b076a121c23c84830752031c29283f700964d043b8877b1a221f9c3f2923f234a348c299849726450fde1cd801b076a34bc6ee80dd075a012408085390a6e14cc2b587891cbe1f9c401875d08320efc22383f91c61012e0da81c300360ed42438479029a031c29293411a2248fc6918d4f092e012c3308aaa80971c9c29281b5061e012c54240c780360ed424184871a3e17f436287890f16200c2a392ef0c1e0fdc06347738d4612a2388c1e519851b96651917b19911b1e29285231926463c65746ad8036107c1da45fd80360ed423c84831be5163e4c8898d096e26520e0c47b02a1068634f8894816f151410a404b85d60e3a00dc0b70036070402583b11945047617a80c785ca3632025c01b0762047402580cf03e2004c2a081c1019213dc39c81c50e4e06d40de8da904460bac1c781a11b920a640be9151070601fc50e404b823a004c2a081c10192006c27b81c30e6a031c6d484911c162a1c1818d8d0c460bc41bd886b10e61ecc8e789fd01fe0bd40bd804b19ce09f491741c1838200d408e8012838304740648567234a1f748ae83a50a82004c0e0858f0bfa1ab441d86e50d8e4952372c01b09ee12345438d948d8f05c400d8523099e199c51246ad85ca361a2fec11d002617f4064458f823a03242b380b7003613dc9858a55150e163c1ed86ad2492361a356c7dd22ba1f6c8a78307044616ac34c8da11c560bd441a458f823a032464c8cc91926089634c82c6838304740098541003613dc067930b14aa133c2c740b7823a004c07c822503822a1c08e80c900360ec405b8da91b0e17f62b39248816f006c1d880f9044a0704543802d00ca047406485270eee1dec3c787e50f0602da293c22d005a01b406f86c68383047400d86e51b5e07041d88dee844b047406480f908761b94067822500360ec4293930f1b51149e08e80c901f2019421d86e5019e011c016822500da1dc48a7852700360ec42fe84d90d5a2aec0e082871ae11ab608e801b1b5a07041d88dec8bfb070c08e80cf03e206d407c81490a4608dc51e4175a2da200c0ba458f950e14942918ce901ae036c2318da10c3615b48c392550fc205c442f8c4b14490ea61d48035005e32221d4cd1f005a328a08ec3eb07ae04720ccc221261d04760cc801b076213dc29285230f2e047400d83b11bce385c0cc83a91b1e0bbc715869b0ada188c476427b8ada0bd411d4199823a006c1d884f70a4a148c20e80d7003e06646f385711a450666292858e823b0ea400d83b109ee070c29281b50e6a148c13d8a87060604740a6841d003e06643568d8d0bfa0bd43888d52879f0f3c06f46ad8a4a006c1d884f70a46047420e80d704f6) (ReplayFast.packedGroup 6 0x156429285fd0d26192c2358d5518ed126e24d8f328c97192c78b8eb52112423406a85650d2e421421083d521022cd4841464b84da3c847928e830aca1a5c78e842107aa3c6478d8635805e22a2307c25f0402149c0ff81fd03ce08bc0fb855d08de1c6c0d885c30aae18ba2fec5230bf5170e2e1826104da3bf2237c43f02ca093a0fbc25f007e07dc8c8846f1e16288a237c46f01761b0c54941f78bfa097c0fb8f0b198507de0f485fd085208bc10c803f04be02ec8bc801d011a024454a8423084e275c1c5924326220e2439187210e4a1d640d785d909e612642af8b9d042e160430781f701be0994512901683ef2a5412f82ef03ee099480c8699203907de76a81f721ed183e130826f0b9640a4753903d005e144a2fec25f007e16ec3618427084607fc01380d701763c2c2d0817103fa10a408693730c1e18bc31a42b98bfa0ae466d4635a1021c1c7bb460f84be09bc307862f88d611cc63b460fa1361c1c7c345fd93120aec545446b88d60aec5f045cd85760a8c4ce89e31572276a2e5c2bb054626741a289e28b8b3c5c138908a8b873c5c131900281bf037c87b41f583ea43b21f2ced521ee422c868856707c916ee23785af887220cc296424f849e16ae0f487728b2732346a187a68ae71cac39086b28a832dbc25b8b688a73097c14c8725087216e41c582b08a4f1ccc392846f0872172c529864d0d6514961bf85770cb214642fd45238b12049228cc7050379144e2b38a7a89d7159c548449b8d323cda242c4cb108d120e30484ec88ef16fc73a446b9b0a2af222dc4231ea1111e40c84b88833189c02b44158de617a2204c5c12489100e08d82f082eb182427940dd81ba05ec01881750f12040a1fcc5690b7e0e6426c8621107a15243fa91610df105a60b483f782ca009a1f2c227188905ce015817287b706c493d43d386fa04bc06743cf9c0e36f2188c109022e0e8212ec2cb0692097215bc44b08050a7e5ac830f17ed07de84582ef21f61a6417190570c4607dc72690d083ef422c87d86990b3e010c1ef90ed0d6e07d452d8d551785017602e8059019d037e7cc8ed521b2037c3bd87e503ee43cc14f841f21a10a7e3cf8ed483ef3b5406f877b0fca07dc79a8423108243420fbc4f71daa037c3bd87e50ee21f9c116802d01f2026c0bd879f034a43441ef90ed029e4b3c5f18a2121ca11c487d40df845a037a0fac25f008608640fb90f70d3a08c476a908b1fc6011c0fa87a70f4a1de43e1867d056e3e6434d82ef21f507d612f8043043207dc87b869d1daa08c47f18047211615fc0fa82f305ea415c17282e321f63e6434d802d0cfa1ddc3c787c310321b1418984bd21ca0a7c24a826703f2117c8c78e070b0211ac93385d70e3d07d602381f505420a7c03783db062107de12f83cf008607dc422884d109e453c3bc876f21160adc76a822f1fc60c4c14f8c8d07a64362163c565058d0ade03782b7062507de12f804321160f3c2d681f721f615942d585851fc608bc76a82bb057201bc18983db8f861dda0fbc3cf05ca415c1ed87c10f8a453c3bc83e51daa08bc7f1858505ea0a8c0fb43e5857601ba1edc2b906250f3e34f908a876b00ec97643af8caa19621d4c095019d0e6e34086b2871f1b0419e92be86830f641f684b0800f001c9514307800e16ba182c0070b2507ee00381fa8517001c2e641c7800e1c0209ec007027907160038e228387001c58f41c1800e18d20dec0070c5d06d600391408347001c8c44051800e01420ccc007240105de0038866824b001c275411d800e45c2071c0070e79033e00381c68193075c325814c80af162435a404b800e1bf438285ef240212a200dcef7045e3a12009c2f30465001e00980e3009604741f780c90ace015c722925300360ed4003842719f1015e009811d00360ed40bb8d2f01c6006c1da83af150e39843748d948027012c1f780c900ae066424d849701c6006c1da801310821f748ae8125075e033c41d8dae824b038c00985410192159c25a87270e6a1ac40928e4f150e49246d0412581c60e9401a8567096a146429186971c5a1d1c30f861b024a123c63d8c3718b2314c1459254824b038c292852314ee118a02bc01b076a015c092842719d904961ec804a80af049402583d90192015c0718567006646943ee915d107636aa0ccc1250192004c0718567060e21041d684090fb5038e35680e31be604761f6804a81c7038c25a804b0e4e1cd408e83ef0d61047602583ef01c6382c33c80c9060e159434b864710da45743a385ab023a038c70580c90d2e0b044ca411d823a12d40e181b52635047607184b51c1619e402587270a4a1cd409280c90d62159434b867f0c8e21b403f915d140a1054160874681c7006c1da86ad01c6109c67340e381c6198402583ef01c617f40cc86ad03861cd406480cf03e236a4182869f023a29d20ccc01b076a038c2438479038606d40a640e381c6001c092c3ef0095038e35680e31be6006c1da83af1bde012c29280f9024a0f746f3849703321abc54c412581f21ab46f981c30a4a06d409287270e6a1ae20ccc6ad01c637cc07c81c30a4a06d4092c14d0cfd038e356819901c6001c01881248333021c04286f4824b006c1da83af0d5a37bc06e804b07b6379c07180cf009e36a4064822303be0e6c3b487a7023a20d2071c3f10095)) (q (ReplayFast.packedGroup 6 0x94425440ef83fe097c00d836d069247ac0f3917905d607a416e82e903ee03bc1c88759035a06bc359858904a2157407b8c6f25a901ae75b908f2136426478c802d00d5096e15d80a1164d03be0f4820101de094425481ff045e097c00d836d0692079c8bc82eb06ba0b7417481f70432192c12f91eb22f2135421885170c12115c97d40ef851a07fc100822f04be006c1b6834923d6079c8bc82eb03d216bc1ae82dd05d213740fb821906fe0c8c2ae825b0ab203bc21892fb0a2e192e26186588357095433c82710c963efc0d5913c8cf33bcc79f81ab1ea919661e580f3085e173612a838704e2192c77391170b9a44f21c3cf3f1d163d542e68f4284ab1a6412a838704e2192c374907a870f3cec3748f1284ab3bc41388fba81e7172c54d860f04e24124374909a81df03bc07980cf01ee0e1c12a80e28c9b12d41f9464ba2221a648864261885e2a6c317827104c118be78e86971e41183e78c8f211d063c6c2e6ce350c69172e77482711f0d0db612f8c771aaa0ae2130d2fd216907de12f842903ee098400d82e90af2086416e81e7269e0d742d782eb046e09b438d81ff03620e4421081bf03720e8407b80d707b6097c8db862f2416114c02d901b08ca0db406185c5144a44ec0d5910a8b8b10bc51293490d32441a061c5c50b96030c3078f6e8b973dac1318ef08b8b3bb41318f668187159434c8cb70a7a188c0618e8e86db0db42e285cd0c964d142e5464b9e32098c802462f87b64b52307c2631de5173680682631e41172e01a91a50e0e05ec78d914d1d05171680582631e3d170e1ed8a9f0576262a1b6cee904c63d8a0fbc25f03ee098601d822f04c107de0f3801b05ba08dc100825f03ee10a417485790b861c6c0dc81b1037e0e8407b85c506ae0db22e2c32f06aa469a2e1c25f00360bac11b820103ee0ba4136870f06ae4c2c63b45ab8d121a14254455b984e0aec2c745398c12149e0b384f28a4b025409e4513884e1242252c697085d095e12b829488df1744254436d86da10940cf446b87da295222ec0f707410f9650a8a0f26ca26921abc37f0e1217bc2f981c109510d161158512829306c40df831102910cb61a2832d21f21a6c875432d8d321a7c877419d83ae06720aeca6f0205037e06f908a826705040a280ce8037006c12f81331525006e00d815d04a70e241c581b125150576158813382663c2c00d825f03ce057419685b90872094c661432d82ba079c0f481331e16006c12f89d70b5e094e129810d0c85057612f832d0b7210e40f381331e16006c661853902ba190a1a2d08d21121a5c842432d82663c2c4eb81e70266006c11b825f17fa16ec14c85c902bb06c4213815c858f1a641634255894a1a32129c2990c8606c49784133868a16e4099801b04be10e41c481b10532490c1c58721035a4c4419681332622097c1a29243071206b41c58721003616e421c81b1053206bc2da825304aa007422e42538b7210e414c85b50d3a094c1ab83d700c50d160999311003635d41c5823707121c8c390872500ee06b40d8829907b2167422e832d865a0d141f2445d84be08e41ab825307ca0a8415d8bef15e22f6c7098bea87cb07d41c9c2a31305094e12985aa86af15749808254868b0a846ab415982b207d415185cd0bc2278a137c157077107d64d189ed141a284c1c989de82b3172c0ac82a117de0d14578415993460d1450941338036097c0fa869d0b6a16e4661826f04be10e414c80cd052a024c0d881e70aae15740ac813308d61492159c32d0dae16aa137c03f146507d64eb826f04be006c11b81f50a4a0b3c03f862e811b023405d426f83ce006c12f89d704c307dc14c864303720a54136825705a2289a0fbc60d0a4d07d65fe92d88037006c2ba823105624b5c914401b83ea006c78582b083eb006c12f8f0b03ea330a00dc01b053a006c0fb826104be1a94921931107120e2c1599217035a06c439087250eb20d1438d8b0f04da1494137834504e2028476a90f7044e1a644dc8357136d09be7998f3509361854114869f0d324aec5bf838f16c109b62bc87fe84c3006c15841fda522134c9a9415988de157200dc1f704be07d44eb8389071606b40d787230e421d6424c801b14da14940ac81fd093609c487b869921f507f6137826d1ca5056617292bb060629a200dc1f513ae0e2c3ac84990e421c8c39f8389036206b40e493112486079c0f4822f043207dc0f8825f0bb61ffc2fd91b70b860cb42ac85cf0132156c5ce8217008a007c16d81fd02b20ec421284f30036098c751901908ba404200dc2191e66006c79485cd100e3c9a0accc8502b107f612f826104da3c2434c869f1e1a3c14642847909e6289478341f583d208bc10c81f703e2097c0fe838124864c441c4838b035e06c439187250eb21c6c3ff85250b8a0f941e683df076207d425882710cfe3cba2e2c26f04da3a247a985c51e7a0f341ef83b1096219fc7a541fd83fa07dc292822f043207c412f864b0c1e0f96292864d04e23b5406a83e48c9b08647998f3500363c9c2b186150dbe00bc28987dd0b064574794924f07aa3cba325c25f04de09b41c18e891ea6171479e860f876231da2e2c567005e1e7c3f2876f06261a7c8a68f4b07aa3d02292c5c504de09b479141fd83fa08040f4822f043207dc0f8802904be149c30780cb0012) (ReplayFast.packedGroup 6 0x128e844822b1d6912467e6821f21110d0e1a1849089332d745a9830b16c50d0e6018343066a2d92248cad7158e2b22244c139095d09c6138849280c704e4251806282230444071439f867a0e7a158c63101ed084610882b1041d116e396871688af325c8cd4439978610e45df4117822e042401341998052066221cc4b717750ce6600833915f910de0b384ee885f06dc04c84e487cb1b641cd4387837a19a209ac135070d0e6e27984f508ca47d2197c54b0aaa19a2190c3c7004d04762658027023a0532158c54b1aa10a865ad8b7106162e1a138c437091d098e19b8a2c84b7484410b41f583ce155a0e0c5ab060503c62d5927480d70254244401b83ea096c0e0825f003601ac07887592366215c1a48105002e06c4915927c84b7097c21c81f501e20704035801b0aea46cc1a480171bf248a444e41f584be288c0e0c06b0b7207020e2c69d0735070612f801b01e201ac34e8231038210e414c81b110ae1d5c065829504720ba41ed80cd037e0c841ad82dd0692157407b801b0662071415d82b114522adc55f8a7f014209ba0e2c99712fa26447098986838301ac12f869d00360ba407884390462071414c40f180d64b4c12f8cc304b6006c174814f096a0d6c12f8cc300360d241ae81c104e203c412f8cc300360cc41ad83490382098c2f081f505420cbc0ab8af087370ba40a740ef837a03ba1c9d19717390e1e22784ac86db15d48c8432f97d62fbc1dc8af08573123c96a42b1953e113c61342a38e661c9435a429d8da60cba061c72b0185099627f8b00818717642d5406b8186097c549806b018601fc12d426384c627b41508bda84c70aec15189d481e32c2c15d82a313c501ae078801b06b601aa0ddc4c3092501ae078801b06ba01aa0accf490d323d32035c0c3053a08640ac80f100360d240f481e705ba0ba411b82eb0376041434a91970406081424c855b0382176c13883cb00d6107c20583df1e8e14e4512406b8b9a01aa0ddc0c3053a03c411b801b05d20d240ac825f173a29a413181bb04ca0f7c0a7825a84cb006c07880c3053a0d2410c815907e612d40e0827104ca158c7808f030c6a3a02131c0c3053a03c411b8b9d00360d242ed84210c9a070600d8331038207d41508beb17de2bc41cf8bda8383006c19882bb054626744f189d5073e27720ddc1bb1a263d4a0ddc26304e240f20acc0f100360d6c07881bb0036030c14e82eb0562108c213825f254e02440118439007e08dc101820501360de41ae834905ba0ba40f48695232e14e480d84d50922118c0e0873f02b2305c0fa42b18eb20e6a0ddc42301e20ac412f801b018603c414e8411084e0bac04d833106920d6c9538237003a2e7410b83f30aaa12d415c849904b646c46aa92310e7e1c84668815903ea0a845f58af103762f9a0acc2bb054627740ac81cf13390ae63ac924084b730cc15d839284ab089c10d8e9c81e3275c061c25f0186095412d80f10871096e12f80c304b6095400d8295245e485c16e869485630d7400d428d8b56038a12dc25f04b6030c12a849d0872052438d4261a36e4bfc8f8405980b20852078c39103620a4c38d85950c16197c67940c384be0954130825b093a076c21c80c30d2a215c391926f051a0f4c04a80f100f61722061c26104be095412d849d0872030c00d807b245e07bc1a489f50531098612a801b04b6098434a82df2609098612a825b093a030c12f843900360ba40a4834910160a6409682150a96154c62081ee84b7030c638425581860ac2112c07f0291044633b8687095101ae2e5860f153601ac138856d022107de4ff84f9140d03be0e084908187097c07781f70186006c17481e9269e16bc11241f7845e16ec14a40c381de07dc10c801b04be0ba416e81e903ce16bc17582950e3608040d8822506ba0e441ed825f019602ec12a83df01850956130825504e209947828f0d094a3c22061c1b9037e0e8407b80d704be032c05d83db0b86482c229805b07e61194061826304e240a48208fff0dd23db2061c60f070e171406141818d320602112c71b038b0f6c15c40ef80360db41ad80ee8223429484d8ec50c6a42fa079c4cd0d6d03be0778e1d06da03bc8d887210e46076c24e825f00360d248f581e722f20bac0f482dd05d20e040fb8219045e08040ff828d029e155c12884a90c760f7c0888271029e0f5407985cd06261f143e18779109606ac7728ed926423b6a0d5c0d500dd04461bf92190222053c25a801b0662133c1ea81c509e613dc30785cd1632302c2958c5881df097c00d836d03ce45e417581e90b5e0b7417481f701de08dc14c81b10722215c39183ed07c606fc0d582710682156c7d9913720e61ba488141ab837e06ac1a0855a83573ce478e8ef91e9a3c447a48e35044903be12f801b03ce45e417582dd05d207dc07786b704c2096c12a8271076206aa12ac6b708b210ba0d5c6b704c210bc12a81ab1e2a036c779425b83ee006c1b682eb01de097c0f391790d6e09840ff8201069247ac1ae81e906620f9420f853908ae09c412d8459a5fa2cca22bc6b704c2116421743e586da006c077825f069247ac0f3917906ba07dc21881ff040208bc0f381e90a2e182497d84572035096e12d8a15181a0f9222cc4590d32289422d4459944a3d3a077c3df01dd115e0ff820103d2116422b855d0647))) (q (q (ReplayFast.packedGroup 6 0x225c0bf817d1dd1081614c8257037247da0b6c16d03ca31da101cb9905862e5a0b6c1e70af2079420783eb07da1094261875303ba08dc0f8802902da043c10180a5198607fc16783a10e36149401342038af2153c1368877198505b626182f1261603d48c7863902da0b6c10182050a711d4e9a78753113a31da44fd1b70a9e002244ed34f03ca060c3a9c42913d51d1656c875315d113ee3a284ff09f631a244dc01b15b20abc57448979eee421c0bd8f1681cf039c259442f885e0c0a44acadf15d2223e161899a911727245d582c31781220e4e68bcd05862ec2148c2911a8121de1d0886b8a5a1c6a364c07b0d9113d639184f490d348a406385288abf16ac2af486787b21ca2432c30f061a2792431ce21133e27bc19a89a68f3b11a409080e70f39213e0af8098909b0b0c564477395a22b5425b8acc841b14ac3b9820d0951172612285c8853b14a414981b90539212e9a881768f3b1d6c26a879d096520e61228838900320042c782af184d1ac63588b51170a0abc4de42d98a520b6441c481d93260aa44c1480194c620745334417882e2002423c45508b9210e6d28492907705ec0bf8f9688ab14a422a883987420a4a3a2c74518d914c60e78530902b16bc73f822b102920ce5c38b8109fe2b522f6d147065e19a426a82f90bda18b4259481d896e2982400c9dd141a180c40e47d98016192a291c201051e148a33cc6970c89033e06787d880b719e402d459d95ee0d0c43b82c1133d016e294855500b50f161e2844d0c9d117614981b9037e1172075c2950a520a4c399872d074203ac4a641f790023d740fb859d05862c5a39bc3a10e3518d6043864a8b3b13fc27e8c61184a0b0c50444178f6614c420b86351551029639280a483231c942ce40a78e46029a0c5c7371331033e0c8818b019d20764f389b710c6283a09cc099027120567db880782f23d3a400cc2118ba0b0c50347fd9dbe3abc7688ea5047a3b723fcc7230f390a6e29583270a5a0a6a31ac5a30c691f6600a928e8f3b1cac39981108e6f26f419e89ae89eb1cac399873702210f3e1e7826680330064011879d03dd0f9630484f482db05b495982d107c91f5634d869f1ea91f464fc84ff13411f2e2e085bf20250e6e1cd85168f8b03548be43a99d6a035478b40af815e0d941d447c3844e086c74d40af822602ba3e0c5ab24dd0ea608985d4816b2a5c2f440af816a02bc26591fc8127024c1d447bb8032234a0a0c1410387070c95c46ffa31a3c720fdc6ff03f51bc665490c30de242ea1a7c34f23891ee64db8999137a0e7c4d747b7806637d2217c1bf085d07de0fb8a008f67074c0e7897c869f46b41a7474589fa318a19bc4ff0e89098e19b8263151e0cd4541470180822ffa00fc01f00390aee15d89ba8d9704c43949211042905464d689ba825b288c38081db02a204b4365814f0f66010c02081ef0a96406a3d9c70118fa053a3d8c2291dc51e9630383a28f4716448f6479f891e124c283918e8f2f1e5c1f947998f32451c1f9401d803a05bc02e4799a32e392a3cbc59b20351e361868a728f1716ac18044bd8f6a12f2034c02f00d11e0e2b3856b217d1d7601780351d2101c63ae8070853706e414d46f78fc21a5c223462f8396264208fc11f0ded12b63178f2480e3451c2f680708957460c8a384ab095a16642f6477988423b123bbcec10dda3b12194c329065609341fb44e9891e13a4249477398560fdc193454f8ab2153a3b4c17d1de11d561b387548ebb131c39447558bf246623a5c16709e9030e39980c28e8f1bc489c428b8aee0a2c37e85fa8e7b1854881473984ea094a39ac7550d651cbe2fc8155038d1c9e075880086fb1d5438a428d86fa0a3238fccd70cfd1c767a381791f5d1c1e8c7848e8d13384c5ae4209848e08222a8c6810aa1195e344926c82ef0fb40bb45c58de605fc8ee4177822a0fbc2e286570eb20e448e48c1d23b205dc0d886bd85322a4a2e2c1150d7a00ec1f785c50cfa485c363870706b2094c38bca3114811c1e0aa85c915251af608a83d90e020d641c5803b242e1c8c39285c50cfa357432186bc8e03006c61846f98cbe0a8a369c2c10da51bd632d87188dcb1f3c42e46d996e604d452846d795260d640c246d5965a2f02063c555018d114622884828da70afc4f9424981ea099c12480268a9f153c2fd46b58d6a2b0a363d00f1cf11af63438a3a8d5b1ab434246b5967a2d0c1cf8b308b973fa435a86f10b951ac635882a90582278a35ad135043e3fd2358ca13054e2fba235c42508d51abe5698b8516fe0e7c5b046ad8d5a0aa416089e08d5b2fb41538a108d0f1a1c15482c113051a1e4c982a714c91a165a78b828abb19a417c855c8d0714b414c4209841212a22c3c5ab0b0d19f600c92088cf331242cd805a8c6f1ef43fc87c6809717cc025454d8a9a18da1cec559073919de00d932c8a571b4c295465984ee2ac21d1c1cf1ee90ade36a82b684db09e4136405f80be0e8a0ccc1f1033119362b68cb68c9700bc96846358e921c72319c03b26cd183e3a492e28bb308b492745cd88ce0be20aac01b02a9172e7f7821f2259171600b918086770cec5f9830d183d0ac631982b08b87139418145bb9dc208ac89645af9da208ac878455d8d0612aa2adcfd5043a3afa295c2d3065113be68d92930f511296760822b2171) (ReplayFast.packedGroup 6 0x19c4352863315b62bb44cd81d3199e20ac3a7851b0bf2097426e85f315b918ce3168aeb1432266c0e98ccf105e21e4325830d0c6517ce2f993168c97286405685a30c672b846aa8ac28c5b286424e85f882bb188c06d815c8c2705dc09645f9911e2b7a2fbc463025917ce3018ad88bdb0a8c4e3413d83ba04f222dc72508b517ae37985ea8ba714540d244f589ea35fc88945af95921a245b84599975e13522cad06f206a44c4120912e8a57145438c45278e462ca2292c52517961c72292cf931e5e05ec87442558e121c0c12a42d180460b4421f44f983c60fe62c183f889eb160c2c58ff089b3136435044ed8e4a1cb438944e185fe195c93a44c58ad6192a163c087245907c684390531fbe43d416390f0836b196c2f984a4805307c401491c1243206d2257d1550ebd1296273837c892313d425944899c6a12248878569221912262b185652221117639e9100885b45cc21644518ad21b9a227c4c502620532226c27f17fd0a2e3958721051510be2b28678885b14ac254441795ca11321fbc7b3147d0f265b08b45055e26ba1d4cb3b167a13e45a1426584ca2c221a1cae717a20cf45d04337a19e443c82f902704824432176c023089e122212ac5ef022108f639b8cc283ef009c21680ba83230a64066832904ad04e65838b03096e2bfa05bcb9515b22e241cf8b8e80b709fc2fc80b72392079402d8182818f47240c240b788420794063805b065e46fc2bb82f90cd20bbc0f582e504f204e40c8818508ba4cbc05b88a107e635949a641918272031c2bb805b0cd218b40f2832f237e0be4177828106be4c441c482b3035e1094257840f0cfe08f209cc3ed027209e4063857700b619a429581e5065e0be417781eb05020b942f8818508ba10942078c13085e17b4264859d237e176c0fb85af05d904e6063857700b619a431682f926220e2426a81af175d016e0f28425081e10a41d88191018e1954330857704f20bbc0f5848d02720954434852d0e361cdc02d84830cfa0fca12ac40f085206440f582790762109406382ef091a04e42f8857705ca10bc32a864f04aa098e159818484ab07ac06382ef05ca09e450581910cc2176c131859f227e06140a7838b0712114439f8721035a13cc40086b104aa1ee419b8b4a84ab1ab412a86af082d098e0a783f30792166c1a183a910fe098a1d4c14f07161c8429388010d8e2d2c35887b9066f0cdc27041918852079406383d507d619542bb83a90c9e06441c5818504da14a20c8c72303210ea60638479099e19841f683eb0902119c25a865503e200a42f8864f081e16542cc83a90eb6038c0c2820b04f20b940f58343086e1b6a1d4ca0b047b176c1c4838b0e4213b40d6825f04f20b9495d875307ee08f41d484a3112e26621fbca250ffa0b6e1138716847b1d4c11e83f705b61d1450b43f7894a3c7c06a87b886870c9c66983f685db0bb41a14263892228ec13184a28923421437f886286871ee41a1849089c33b8406a8f468923138476840c78922031c2f885f70a4a0ec4267840302361e7c91883b68b97035c9a4452583ca124406393110305138606a8f308923124426684e10b724b5c151827907621094249884300821cdc0c244e181e612460f292d70305120e0d881bf0622053211ecea91d423af411e8eba8833162426684e10b6210620fbc40f090607da231c5b90d6d10b62d080f6879f087c30943b789ea10b2120c26904810ace31981768523174c1484063872e0eda00ac01500c5093e12782b2847715b411d43c7a28a12421e2cbf516ad0d16017834485730f1c00e8177025a031e214827908424b541e382b9003a103c2928389035a0e2c390842509e606c404c81af0ea617e42458843078a047c23188a1018e200435885cb0e2d0ae6292801d078e1d4c2128a5505e20f3c15c4525803a0f1c0bb85f7084a149402082e3030a21a43cc80ea8a4b07ac29248a1a27e1512226cbd1179213f457343cf88be04ec1e7413982720f121e3c421089a07941e3801b248609b43a989c917820abc5c643c78af210940f2801d089a2954421848b1aea0e2c1c4854f04da17ec8d38723035a06bc0d885cf09e6118c25883c7023e10a404c444d83ca113463b489d8ac21bfc4c0444d884a00740f28843089a122a41dce4b046d11360f38579198620ec1d08231242e08040ff8009089a406a2f1c56f0bc513ee27d8b23165613e4590483b82aa330c14c82950c86095c0dc92df04d920565db897b17a91d4e1c5935f07111d16357897c88a30e2c1c48721035a376a00ec01d0ea610941f683eb085211443a282190e021a943b4c8151cfe08ac41d87691e651d1625a8745152635d400d85db04da1ad43cec25d04c11d1600d85790bb635d41c4826d236e06b40d882b3113e0a5c3a289810d0e2e3c1578bcc8d0f006c1cf8a4a88a309e41c583890e421c940d681b11bb61c6c34384508d5f0a9c2d5c2c114c911460f285f9096a176c3dc86af055e1ac45a58ac5073e2d1214bc01b172a274c1578bd482db266c1608ae8803b0f540b6801d144504e60db81bf027100760f582790be217e40b6921d0af21d4c0ee8425081e1494171842f030a0dfc075879d06fe043c43b83a10aaa1144295801d052d10be2d5842e8a4b0bc40c280f52616060a07ac0f50c7221da199c33315e502960528a5285b7)) (q (ReplayFast.packedGroup 6 0xb6e16d8ed685af0aac08a42b3805e0ca2155c27d031b4c440c64125a52a116c09242238186170a109c02f0d4d08261bf83790e2206120fbc6f1211a421c376908a83eb036c0be932a83bf134c0a781d7029a01ec26581df093a4a4451141df86ca48820b0c16103ae0d4c9b9841b25cd071e2b68648833717048da8bd8832f002c022823f050a084a0c9d29f1101063608d81828317128c0a2c229044e3b4a0a0c6210c8d02960d881bf0299025e29d867680a305140a04029812e00a483080a51d66014478a904b01aa089c1d889b28053062c0288f15014a3acc014907f209603541138d7a831702947598097008a012402390631f96451c2cd9197079502ae0f681eb048a0b5c10440a5812e05dc055907d00a23c54014907f014a0ba482c8273012e412c2018147027e41d435b869f03162d0411184391f96465c90f418b815641f482580a5028e41d434f86b7012e07b41598bd28157014478a802920fe0294174905904e600ec04b869d0aea0fa4830856b00660fc42f683ab0fbe02ac80082d1056604242e48184814b025c0288f15005241fc82582f1014a41f434e857507ba09d41ac817720c60614800828510d21d7c91b87ab0466454c7e5821b191902961788097005241fc0288f152096158c052827506b24004114861516da466c4dc82ab095d0296014907f012e0984825409780a23c540f2818b0d3a3acc06a802b04623f2c0aa801b005241fc825818d05d220a444280a50ee21dd41ed91670f020a641b78d1b012d063600d904b20b20e0c4e293111301062e0288f15005241fc83e81e50c2a006c4e780d51d6601fc035c01b14b1014601f802920fe412c02881e503da09dc13e900120b20bc41c180f900d63f2c075821b050e2d1c1af93511aea10d435883c9158a0fdc379897480d700a483f805104ee40042e0827d20b2412c1c182f103ca097c0c68eb3044e01ac0c582af084641842b585e6831b485c02a80b3022d01ae800825f082241a43de87af0fc6108c36f906080a300fc014907f1b3e01ac176819705e206341ad819319860144118822f00ba41f400d81550c2a1b0c0fa8a5880a301ac0cb82f106b6330c0288155052901460cb805100d60bc40c9835b06a60bb4993808f15f2006c0fa80e18be62932028cfcb03be01ac0cb82f1033641e40c9835b06d20d4c01f818d06620bb410c802920fe412c6cf869d00a241f400d81551986158c30a85851a4e2ff4167829512422f545d98ba3173206fc0fb8239038e1b8c18d82fb061610ec2de87cd0c5603820cbc06b005241fc174819720b241e438c86f3269e006c40a406b80d60bb6825802920fe00fc8d9907d04c308a4130406b8cb2400401f808d017600a483f806b10524164193826902da05543618cc31aea0d0c14b842709fe41e2035c0f905e200a483f8659007e02ec0489069073240040f0801b02aa05b43618cc306920d7414b806b0c2a41f411884271f9641e414384fd0c6d01ae00d89cf17464a245e64029805210a478a402980360d1402d806b209600a482c838306aa0354759822f002a0bb46614355938a10d46ba934f12d500a602d8155068a01ac80082e906aa3acc06a80a507b61c6c66189bf06ba076c14391b700523f2a1aac5db045e3f2c00a8287198626fc1a4835d06b6226c5c4829705b22e3a1a2c05b0e020bc4511835d0011062e4d8835f1aea10d40c540a581aa2602035c01b04f215e43ff806b10520da4387816d02f641e2035c42505e2416413c85790ffe412c00d806b0ba2026c6cf9079014a029c0bf816d0226450c1b1855f0ac217f42d9812680d709e42e8857912b21c0400b82f1087e01ac51385fa865318542b1801b068a14ec5774097a0d2025c80043258a76359a055c0850f5a1e048d58cff01560cf4607431f8bb61bcc38c8ba684c3006c3b242578eae288a004d1b702aa2a4c511800926220d2412b93070e0215e4159880a80132a4c511831f064a497c00d934f02da109421491b70a9e05dc380857904da1da4004826105ba06c40df8674864b0e440d88579113d0c861f5812c863f006c5a18a2306422cc436089a90bb62cf419281d302da076418f926b06620e2218fc42508520ea41ad831e864b006c5a182d916790c86190879d15250c862a791b708de15dc1a482eda6224b5c15c42d98d820cf49b242d3806a00cc77942d183ca05da14ecd5d05da0c8214dc36b017246bc17785d28523051c0bb41c789be071a126c1e510fd071e035819e82cb3ab48d240cf810e366a039c1a50a4a05b200ac01502aa095a00ec3eb046d00562bc801505ba0d54136829c802b00540208579003a0a6c17887ff0ca614b4102401d802a079c01d80410af204b403980cf05ca0b4c29487ff064a0df400e40cf86fe033c169852d0a5217443ff81c70a1e1aac3fc84d4819f0a6c178870b0ffd01ce1ed92190d461a0a00ac57906fe2ffc16c824d02ca1ccc392872d0a5a294c148865305a60d5438a863b144e0ca4959850f036e0bc48cf80cf00e600548e841658af20b64321816505a2289c13645f38036296400d8b8a876b0ed4096416d95c2225450c8c790bf228640b68ae70be64ac4571416d82da2b0a2fcc4cf143117ce25b8ae909bb28644cd84dd05860e3456f44dd8c662b6c50c899b09ba2b8c34586a5119e226a26ec62d15d6) (ReplayFast.packedGroup 6 0x1f943c380471dd603540b9800b1af6089c7bb4047866e3e642b5887b0fca1dec017801b0fb6459c3ef91ab00d2065c7ad821d008e01b20cbc3371f320cc4118859104ee3d942e08bd9032e0b040364069866e3e642b5887b0fca1dec3ed916700360d0c7b285c105123d6c1188591032e01a2144c04705110d0e19b8f990ad621ec3f2877b04ee0cc47bb81fd1eb50cde2108f8b1eee006c02d84291dd600cc19b8e93044e03540458f9707d6053c4c043378d3a0f641f690071f2e3e347c982190b060682193cca70425064e12183270372064a198c23106d90ca626b8542863f2c1415e89a2863706ac97b8172862f16f411f430b84720a0a12dc25b0c890c0600d827e85f7107c86742ed84e616fc0439163252633f216dd1ab0ced0b5e30a80d509dd0b4e169817d02f63cca169c80721e10a2610e8d7a84ff1bbc2b486d084d309a429f845084df1a5c5e942698ad2192492583aa84c70c5c204416184ee175c26f81610cb106d60da86f484c3120c14c425b8a7a169a11ec05b200d088e2b587a88427159c6c441fd805e4bba0fbc5b903f907c60e7862e83bb08542aa854b10d6083a0e1c4b50e3d063e1bf8522830f12d436c4071898e01c209ec2730b8904de52681e5146d03f60ab874306ee224c1448e1281f708dc09640b382da2f1427f8bbe812319742db80f280c715dc02d85fa80bb00c467e8179002203f202cc05d00b23efc0488fbd00c602ca048c3ef1d2e02441138f8881230fbc74b801b00c63e8402c8fbf0ad6024477980d501f502462ba801b0122018c7d080591f7e15ac8d287e50fbe1dec8d581372322465413e8f6f1f3617042f584271f7104de1f78e97012208c47b092ef1f1102460318fa1005e017602e8e9680b3016c02e8e9708523bcc06a8f89044e006c4d480591f7a017474b8f89044e006c0318fa108523bcc06a808b8ace03ea031c3e10122018c2118ef280c73ef404586150ac60354015801b09de018a07dc7d9198903ae2b5845681670acc7d0409187c63a5a02ec03b07de3ef402e809117fe3efc1308f88812301740aa801b045e3d840488f6f052a0a1c5c8801b07de3ef430a8fbf08d62e32048c3ef1f7a017400d807f011a3efc30a8a58811b08bc13680151aea330a045c4211f7d017602e83e31f41018e2058faa80bf15fc131405d80360fbc7de856700ba3efc30a805f05a609f413b8f9b1ede2f644299167229e45941e782851ec208bc90b93510309017e1f78fbd00ba3efc30a85670036469457787df0b8216fc8d58f6f1f5617a413a8f9b0de610347dc405d87de3ef42b3801b04f209fc1408f6f1f363bcc0428d9b02fe10947dc405987d60fbc74b8fb500ca12d40a785b904320f841eb8fa11f4a00bc6a787710fce08c47b0801b0d7612545b94051834a05b201ec1bf06060162014c209007a02cc02e87bb00be014409084cd011602cc02e92b9012203ec01e820900be014423487bb024211ec21b847f01060b8c174808d0cb20c9c17782b922d60fac1ea802901d6433c87b90d720323b4c86e905521c61f2c0f0802f00c503ae0758e35074e1f6c8b68187027a04dc8274187a03a439c86f886121e903ae86990c52192434482690c709f24332014c02901d6063c0f181870386407c811902520420fe481441c3862e090426d9108830f40ac8859111062e1bcc57d40eb9c6a0e9c0c387db026e459c40180eb206640ec535902e81d70c5c0759123223e09a418f40eb8036474a014c3371c6a0e9c01487db0fc245b442f80eb207e448489587c681d7188c0e386ef0e8d00a60758028831f00a4821905d0d3213ea09bc3a70fc2217c31181370c91061e1d387df235600a409e906d1ff6419413486ef22ed04f61d387e110be188471d81378c9a07da075d06b1d6241dc83d86210425022e1f6805f8166017495c8091007a023432c82e305d20bbc0758403031e017c34e822f087a2ff42138327057245ac6618389071606bc3918721068213cc0f8801b10020d0c572859480bf02cc02e82e905de0b8c0758403031e118c075813701660bbc213848b00ba0ba41718403031e07a495c808b007a023432c80fb0412061c3a981dd0386017c1f9823108a9017e02f84a7027a48fc18041878166017417482ef05c603ac2018659013603e4213842904460f5c12d801b198605b41c4838b035e1c8c52b823d0962061c400859484b71c6414b422385c604dc059805d05d20bbc0758403031e088c11b423d82da13fc52b41f1865a13ec0f8422384620fcc1c9883a831f468c0964137876203ae21180b300ba4ae46a28137035e022c01e808d0412068c09682e30cb203ec07582310f2e03ec3dd91970312055439b4189973a096a075c0b300ba4ae46a2813703b6022c01e808d0412068c09681e90cb20bbc0758cc2826f0ba41c480b300ba00f432c87bb02aa08f2086c13705fd0176059805d01634d3c661405d8166063c1048189021a0b8c174803d00ba02c4013405d80ba2be46cb8642816707940f682e304de09dc140803d082202cc11142aba45237e43c5420da2e60834418426f85c60aac1778277050209f416b934f239235d421a875307161c9404d86b104de109c0fb426f8d5a09bc16d881d061a0b0453942db942e0cf41e4426f8d5a05dc16d869b04de062c3d187c284df285c1e4826f1695)))) (q (q (q (ReplayFast.packedGroup 6 0xf7c1f183cb03561a5c25c8813102e1f9c8b6882514be3414280836a8357148428f8e1f197601241de87ed0fd6209c3fa8d050a0206aa1e5ce1507ce395a1b5ce0f082638620d5c41f081638ca069c0d307d60daa069c3550ad20f6c12f85210a3e06ac6fe8033079247140698e1f0fb61f7c71c87e723560eec29d888d079506ae1c983550a3e146c0d58ca107b20fb46f28df114be1a5c1fc41ab83564b946f241ab86aa08ac28f851b07aa37c434b84bf10361dec0d543db86de0f6c1fb83df07d60f541f68e031bca37f49728ca087ef0f6c1b7835507ee397470183cd07c238947388a5f0aca1a5c3f3884519de086402143f787b6148428f83f70806106c1f083e31c3e32ec02483bd0fd61fd4682840b1c71106e20185210a3e37946fe83ef194200ac02483bd0fde1dec650812d0432353a201c3cd07ae37f21fbc3f7079a0daa1fbc35507b60fdc34b85210a3e146c2018de50972204c8b68d050816383a201c3f70d2e147c28d8a5f07f3111c3f643f79be20f341f18e1507cf4b9465843db87b60e4e1e4835500660dbc1f383931c490f9e2b680d3006647143ed87e10fce209c52f8e0f081a140470c43db879200cc1b783db07d60fb470f8e71197647143b1836c87b70e941b543cf86da33021b5c5210a3a146c61e836b18710f261aa856d01a600cc1b783d707aa1cec1e487e11ce238e441385010797103473143c986aa15b4069803306de1cec1bf87e11cba38bc4138501081a39421e3c04d07790dfe28f851b06fd0ea628e851b1956140c65a43998ada1cec8bd87dd0a7a457a1a3c383068d0e4e39d83878ec6297a1bfc6f70e750d561aa8e7b06df148428d801b00b62ee21b5cbe918690d561aa836b07b2331a1b5c35506d639042058e0905660dba1b5c5bf00360dac70484231a164a3404387fb22da1e1c42981730cee4a1c663436b80360d54946836b22da18543ed8e770dbe0f74663437980361f121b5d28d22ae088a1aac3551c510d762b1805d23390d561aa8cc706ba1f9c3ed83e31c120dac1d58d0a86d70d54663802900b20dac3ed87e706bb297c1ae436b806a47121aac5210a3e01241de87e70fb61b7c1b583551a150dae290851f00920ef43f387db0fd61fd40158d051c8247141b5436f87ae39da1b6c5210a3e49a21b5c40b1c110d761f78e7686ab108c704410780f601d4083848486a71aac09343458ad61f646bd433f97ca006c5c689d9058207945a4433387022e7c19f8332850f0d444a2420984020a1a092c2090249024e104809284ab082412a41fb841207ea00fc209003d0a2e104828a8687082439741118412044219bc209070d0476104811c81df08240774133841204ca183c2090a31001e1048006860b082418241bd841206f20d1c2090345038e10480e2851f0824147830686330c644078c5509fe313a165c4ff039e1fc48bf8c7e850f47bc341404b8412012a137c22f0029087e08988ac8427182c37c420d84ee09f40f581ed059608320cdc22704363a3200bc0170335078632986650951066e0118838828f19bc448405f81b64caa02ec21307c6084c02f821902ee017410d81471ebe0636174818c828f017c10c8213047a066c02e821b1fce15ac0a38efb006646943f287930fb6459c01d817724a63fb40f0935103da01d41528213007608640bb82850a9a1d7c3e08fc5049209d47e4842b078d07860aa92ed1526190c2e58ff880bb017c10c8213047a066c0a3803b02ee4264790805d02aa4bb45498643218204240f08f8480bb017c7eb81471e420864109823d033642643c18033234a1f6c8b3836f201a1f943c387930fce0f64851801b02ee4d4413a83c700ea087c36386fb030a0174857824500723e1210fc3ed0425078602f801b269209a406d9047078d066e85f821b1fed051e02f8219003648740148147043642fc0cd900d050e3e1484c803506861044854419b8cb209dc0b0d34f1445051e02f82131fae051c1f6900e828f00a47af8fe7006a086490e8ff71fae006c25a84111fd64ce46fd8fc905820aa417283431ff21adc7e2869b04ee274202fc2190426006c114821f028e058425a8ef503c200a47ec8f590c2a017c7e780351bf610447e9405f82ee15fc02f919309060a4a0b0c219042605dc0f08147043e08a400d8ef51fb23f5401486151eb20f9c7e780351bea17042df8fc102c23f4a0a3c19b043e08a40a383371f9a05e47ac41478336087c1148219042605dc0a393111faa0bbc7ed86b704dd0cde19b81e10336026c10f82290432084c0bb93111fb2185403a831f03ae180219bc03b0425078610c823d0425066e1098219033600ec226419b843e08a410c821307b2006c1758fdb1fb23f4430a819b1f8209d402182e905ba3f3c7ac86e91f8d066e2c1839705d63f6c2b281e105d63f6c16e8fc70c46066a134c6ef04d1084e10983371d3e086c63343378452319a109c22718cd01a61399162808f011c7c5806907c23e5a034c0471f1601a42118eea80d301a474983371f32158c00d80471f1600ac20582d71f1d01a602383e31f15011e0348f9726ae01a47cb83371f3218540238e9307b23e342c183ed1f2615ac3ee915d04261694114869722e90d0e2b58c910f79065e8b3914f079d01a602383ef1d25011e19b8f99008e0acc7cb404780360cdc7cc856b10f6) (ReplayFast.packedGroup 6 0x9c20afc11b1b6d052e0d68888827b1a74096412787d60fbc0a782b880ab0fb402a80ed26a248ba02ac13f00aa049c09e84e1041d04f602a8117024e04fc02a81db0126032c34a81dc824f0b7c98840ed83b604bc0a640e5840e1542069c6ff1e3a42d4858813d2109011606a8d82800b001414d8363144500160028667008900060009316814f000495a408f80021db203cc00110a10136000883e808b006c14d8a5106d2145403c40058a2a488c002836900f2029c15c81270b2e0df2005c01b1139001600283690016044c0eb819d0baa4bc40af86c88017002c1b48e6b06a60ae2005c3690a5600141b4800b0226174a005c3690ade0ae42d88515094900161b4921d0a55000e00d81728003000c1eb80d30002058c2118de506de389417583c31b96348407680048007034c1758003001601341bf8dc71b4e01140728df702fa023c15a87fb00360dbc1c187cf1abe4aba047c16301a60bac1bf8dc7008a03946fb817d1b4e0f0c032801b0706023c13b82811ade380c2e085630c2a1bcc2f286e5068d023e0b68f0b241e2932001c16301a60bac001808f1cae37541e18d2d02960de2047c0e50002023c0b2414b8ace052a047c08f0ace034c175800107860f546908dcb029705f43a0408f811e058a076c6f30791023e1e184111a7238e401a836f072639c2026c00302c6108c6f84045808a058a005c163084637f2001c003001600d428f851b0295002e000816300160dfc20182b50a3e146c3fb8819097e1a7c6d3400382c6000c022c3c30099002e2118de4800b109c70c4003a53a0dac00083c31a420f641e183cb1a52147c28d84bb0a3a147c409881910061f8464f844080030004002800307b500160008305000a0ecc0b180d30a42147c01b800b033e392469c863108ea47e40768729000606ac1de83bb1ac201142c08027042a085c047807f0e6e4d0c0aa419f94be000e1d480028017000c000830500160d5472b400b8006148428f851b09760f3c1e3400380020dfc6fe83f114bd00061bf8001056a1fcc3f4819e8003058c208836f00021f9c3ed800b0fd61fd4290851d000614d41fd400b956a38f2000c1630822148428e851f06da0ef41dd800b000214cc8d287db22da0ff41f78caa860b0dfc18283e719420db41f8c7eb0fea0ad60b1842908220ad470143e7860a0dfc0b184290822380c6f5928d0fe61fa452f83f11bf90c1618283a98fd61f9c3fa87db07520dbc1fb928d07cd0fde06982ef1a790f9e06983e705de34921f3c41102c50ea6290851d24b214d42b583fb06de058c2088e3c86ff108c0b140e5884e058a002c0e5100a1fa400281630846067e52f83e71bf90396002927f01ca058c069819f05ce108c6c5419f82c601362118d1c800b148428e851f009a110c2208005033d0136290851f100a45843f487e107760ef4299804c86f3109c728430587da0fac1ed419f801a14dc30c83bc82c7147428d8521187a148428d81630a0e30d20c0c5770e0a17bc18284a882c730e41e18163074a148428d836b186a130c246416386fe0f0c1bc81810a42147428d8c3d02c627ec286819f187e07641618c1483033474290851b161a034c0bc817b0a42146c6fb8dc70e1a310c2128e03187e27ec0c082c317720d6460a43798786107c1bc80d305d606921bcc37f0a421084205841f075200ac1fb83f902f6399c1bc8e3287f3148428d8b0c87ef0ea42058d2525021fcc3f4836d079a34821d4c3a907c6321a1d4c41f08160f8c1d443e786da0fbc65043db94be0db465d437f86fe0f0c66543cf8a664adc40943c385de034a072c62901ca11221c3c56723490dfe1bf83c3070d0f2628e851b006a15ac77f43c3878633ac1e4835519c90f2629083e3190210842058d0f1a0e33c43f587f525190f0e1ea837f8a3e146c67b83c319ca00d41bf8d010ace4cc48d2437f99ee0fbc1eb8c8106fe33aa1e1c3e319020dfc1e68cea870f0fac6804355870e21020a5c7b50975034e0a580d306de0f0c6838355083e102c67d882319e10f0e211814a86ff147c28d928506d90ad69468dea82cb0f5470c414b82960dfc15a802f079e00a40a5837f056a00bc1e7835507ce0f0c1ed816508220f541e4416586de0d5470c81651c490f9e1b783551a66059469e437f8296034c1b7837f06a90ad60a580d306de0d5415a837f99ca380c6fb8823082237aa15ac3f702960ad41bf80291a650dfe1b7814b1cce00d41c983e6856b0dbc1aa82b5006a059466083f906aa00d40b2836f06fe106a15ac2b507ed106e1f68e5c856b0dbc15a80291a790fe61f78e70856b0d542b682b487ef0d542b6814b01a60dbc6838cfb056b0ad428043e7882238ca0b2c56d02c90f6e1b68763230d0f3e1aa856d01a60dbc6838cfb02cb059428043cb805e00d464343c78a42147c28d84bb102620643f387e1078d0f261b78e5d1a5a38bc01a83928787147c28d933121790e4e557928c8297034c1b78355084e10346838ce519e216fc946916d0fb6214c8c38ccb05d2052c66f436b8a42146c61c844b186906ae290851f078506062f080a11419034e1b780d30302380c01983c91c4a06ac72e83eb072639c20d5c36f06aa0dfc39d8e710fb60fbc3f383ce83030dbc1aa851f079a0f841f18e251ce233042b281811b7d034e1aa85210a3e146c06983cd07c2)) (q (ReplayFast.packedGroup 6 0xac403340058092001475f8505005e023601d9346809300bc0028ebf0a0a00ec0f78049011a01248d08429000a3afc0248421212a00bc34e805d21663f5478e80a3064e46f2051c02f0092005400d86e1269e2e3c26e8425023242c2024c0051d7e00bc34e8fd52166161485a80491b224254051805d09d63c72051c01b0052104400490a7006a37ea017c0051d7e0fbc02d90b51b2200bc78e842304fa10442138277005242548428e6d216200243798035069d00be02d90b5000a3afc0178808809300141f18ebe805f00cc12f91c50fbe46ac0248223005e429c20690b081170bbc00440498bb6001475f83ef1b2100be019825f238a37d43ef85c1235640242f482750de64212002c005005e10a485a402f80924254017801b000a022c85980650ad646943ef91ab014604b48ca827d201242142e085eb084e42c2051c049212a00bc2b591a50fbe46ac00d8005011642cc10c82311faa30ec1eb8411213e429c23b85928093022c1f090b2800b006c02490b500b6022c8598049216a3c7401580650dfe04442828425081e42c48538119010e05b405180050efa1ffc34891672012468418b4049811642cc03280490dfe0f8484a808b216604441448fd48093022c859804907ae427a024c0650bb6049c80482750092034c20f80650dfe3c74056808723510126093900904ea012403286ff0bb63c7404590b30a0a0f8484a80ad0ad635ec43d80870ab60afc3f290a70f3616443c3840d25ae049405490b10da605c43e8412780ca1bfc78e808b216602141f080ad9e3a131484a408b811642d405683cd05664252056c08b216a167c032909f07e64b948c5408b80ca108484a808b04be0a0478e86ff0159022e032812d00360864210909508523c7437f808a823305ec0bf800905d24212088c231027904163318a588017016c09684210af217443ff810507e6178c183800b024e1e6c17182048017016c2bc810508420fcc09685b509ce17bc21282550e120d5c146848b001646c463b400b885219fc6ba800a820b016c0aa85ef00b60f6409683d7084215e408280fb1076166c302811104aa1d5c15c83b718ed042e1998338820b0a2c38281bd03010396018802d1d0902f603f91d0814f052414c404382a22194021409781ca1e8a033c2d505e101661ba837106e62fc2029cdb723e9010e4dd89f7061227a2004c0090086107c7bc40438012010c2128f868087002402184271dd1010e0298f850012006c2068f7d0b7e010a029c03300120fbc748805307d604b412f91c50fca1e1c06a840d1a363df2029c3ef1d2208c47ac80d50511010e01986151be900260298ee90012010c1f0840b1efa3e1c00d8f8507c6158c748802b05ad010e210800980a63ba47bc8009014e3a4406a80bd1f0a010c118806a8087014c774801b0012029c7488f79081e3df404381730efe151c06a80331eb2010c03340099ef23e1c04b82190ad6014c7748033003646943f287df0f0e46ac02c83ef0aea0fac74880430f3603540048d4b054a060c7b1828f14a901667c1801b1f0a18541ff85e900b21bcc1758f76812f3de47c3856b00a63ba401991a50fba1f7c8ae91ab020a3e1430a80970b5104161f783d71d2201147bd406b80b60062029cf8308463de42148f87020a006c00c84111efa16fc0358e910eba014c3e986f31eed01ae34e822f00d504162b5825f082202e47be85bf0cb209f47b18f770de6102413186a1197a136418a8f7109ae1d747bf8267231e0fb443340bd803602b6115808a814f029c2108f78814f016c00c805b0d3a3e141178f590b0a016c10c856707b23dec2148ee90066029c0468f62814f013c8b793290f4d01ae7c283d91ef6160c1f18f791f0e01ac774801b0c2a0d7442491ab044610447be406b9f0a160c1d587dd22ba0d72029c2eb00b20b747b886230d4e109c7c140198036288c00c8009093a28ba00cc01b003226a459e81d300a62c3c3a48a931446055403587bf10561f240568d7504ba4d3c5a18b310d6a05b41b986c1067a02f43088157014e19ac02640ad803600645878b2f0ce628bc029801b003226a459e806b0f7e20ac587874914460e34988934f16860d2459886b50c220002035c01b00322cf45878a931446055425a84b7167228bc0568b368033014c5498285161e288c0aa801b0582273403584b5096e272c4c08019015b04c4974811b026a202a035c5a30582006c03589c1061a2604056838d10fa4d3c4e98767074605b2035c01b114a1d246ba825d269e274c4e1896b02da055c1d1838f073e0ee4415863f0c82184400081471c25014e00d8b3f003f288c00f834914464c44035401f8036007c0b0816c803f05c4511800900362a4c5878ba314b22f340828a2303b6055400d84b5096e2f045e383b100a604d498981190216190c255925d0896007a09ac13107b2487c03d81350c85014e0d383d900a5041651181db0036248448f8bcd10ae095c3d28bd480a71a2c681404383363a4410e8f588033006c36a40098012086424e81770eb2014c1c891c9020a06b40d8838b1aea0554096834905d6133426386bd0086055491582110d6615cc38d867b0cb200648f5839b0861002610c849d02ee002402d83208013086424e81770eb2016c096815500120e2c35581fb0e6905f62be833682cb12dc3df41638236) (ReplayFast.packedGroup 6 0x22c27b8425081a3b1475d856b010e16fc1eb83ab1b3632f46fa8eb90fb61f940b886dd0e8645b440187871a0a48b421984d70d7e145c243846d00123af467e84970d52475c31280788117018c045805b1d89022e1f081270bb603fa031c0631d8a00641f5800501160bbc0a782311d32006c2dc83e107ae3adc75c8b730ad6496424a82f681ff03fc218406380c60062093c4291d8a3adc2b584271d820bac17782e51d6a00240fa8ea881ff102c75b856b1d061034760801b01fe366c00882ef2656002207fce8302f6022a07dd1c9003101f654f807d01f6097c0b940fba6a22f0205bc38d030501f60c1801b03ca2f02030c12b01ed015e030838905d2015a039cba517ae0b645e7405780b6015c69a9007029d015e030838905d601cc02d861300ae01f403b8d7500c2215c2a791b70eb21c8c1c485db0af209bc2fd85cf084a14e41ec81c3016d01ce2128a5480c3076c02d861300ae018402d8613046a0ba4029c2ef00a5018602d81db0c26015c03e81d9035e06b46ba80610762109452a848d0aee18c48db92a102ea0bac96b838b0e4603ec01187bb0036049c03940fb87620d0420e406180b6076c05440579aea016c2108579084a1ffc09b80ff00ae2954246806307e603ec41d806105d64bd425387530311015e09b805705d20bbc15c413783aa053a07fc05b0151015e2bc92d700ae17c417585f680af03fc031805681ff1d6409b40578eb2015a065c19303ca1672056c79301fd018e21482eb0b6a16e41f580ad1aaa0bbc02d84250b6a16e42ed80ad0cce018c065801b00e5032e0d285b90b3e006c09f816d16e607c415b8a57082e23a452740ad80b632142f781e0806f044c0eb9221006d001e0dc81b1014a001a050cb7903362dfc06580d9014229040ed84b7015a2df2050c19b1482076c5bf817d170a065c1d1882d0f2a26e40e98905120602847ab8b6083372dfc0cb817d170a006402d87f1030a006400d8b6d032e032c0be8b8516fe241448188370c0e1f5c5b081cd050e083471b4197832e0062065c0cb16da47240b940cb82e6032c0cbcad300cf144405c80668193044c06440cb870205cc12f817d170a2dfc4828903030a032c7088b60819705cc52084d1032e49cc06680a5019614ba0cbc60b0546183431341918226077a0bec755003102de00d813f198635d49a78349052e05b405b8ce105b207420a6c72d0e4205f201cc07b00ea132c01c814c831f07944254181a4b21f943c3817919fa0044995417f8c2a05ce00d813e82c31adc06c41518cfe00120a3c5b908e5050e0fb8018827f2f0452c8d55003104de2c486b8814313fc3d280a118fd04d69a887168263170433b819710a5049e5b9829d14a1049603f801882331c1c178407990e201e2088d2fd08b20012009cf3700263cba028c09b00a103ae01980ea821f13446a4410b8aea1e6a00fc219003d04262b38de881d709ac07540e1825e1382048c091083103665c080e101b22b540848b871066042c5b191cd170626ec3608157067a498c375809b0bb6384c1ac830a82171a1494191cc82132e0c08482bb168104269618bd281c331d45a040d9970626ec965835f17a5019e1b28a0a809746dc3ff842c8017002c13680d88017330c0aa804100160b9c32986fd00960642005c00b0032019c15c400b998600640aa804102120c4439b86430ba207fc08b80950266068c2bc818f001503660aa801b0082330c39b810f1115034e5648ad305862662051c9af16ba0b0c5b0409383ba0a4a046c621092e1112038c01b04062702037c01b01c101b600d888280ab1d343a48bb280a303e427b817b00a1014e35b82b8805b0b4403a8143027e024c08b402180a612f2009cf331e2e18f424d8013008e0084793803504520e62010c01300420f8c7424021808e3c5c31e8f330aca126c016822d014647cc79383cd1e51004e78b82e300263c3c74286231e6608b42b2863d09360dec3b5887510da01bc3b7915d06260b0c2ec401380260f8c79340139e2e0bbc79b869b05c63c3c009802104f63bda010c69b045e489408d823b16f60bcc02a833a802712d478b868f00420b8c17780d31e1e3cdc35b8f270c4615b432388730fc642f4742827b0476004c77b4021896a3c5c036807105ca15f433083b51e1e0364742808d1dee008417a801b1a6a292206cc4b500ca053c054c01b14a101c603684b51e2e3cdc35b80710d3a04447938e8501523bda036cf17008e042c74280e501b20b9479b80711e4e15b485e83ad0fca00343bd822700d9036606c82f10cc24b52085c2d101b3011c34784b519ba053c08582e51e6e1adc03883dd1e4e3ca4170856d006a49c48d28e2d0e820eb472d8f2d0fb61f8429e861f0c3a003406c918f08be1f9c40c84e9077e130479584330351042e25a814f1e2e011c787923701b60f8c793803502021e243c7914f0fc20e1c79983dd04663ca477b82f5043620d2069c4b505de0f8435b40719e2e12d435b83e9029e01c408892d70f86006c52c8b8b026d01c625a86b707d2053c1788f1703ca034c77b859107a201c479483b108be0d8454c40d387d23a1411083b1147102a605490bc815b046c2274037829e22b401b848480a7125402940ab82162e7a054c7e50ef607f2051c6990731019e355834306a616cc0da4049840e02aa017c1b90742))) (q (q (ReplayFast.packedGroup 6 0xae40d883ae80af014c0358d550036016c9a7816d00ae12d42ed80730d0e295a039c01b14b9017e035814700a7016c00d813f003231dc4e482af067e4b5403f838d0af2052444f405185de34d2025c05100a60a9c025405380a61b5c02f89b126221c5a02fc0510dae0aa415293111325014e1c0818480a3014402985ab1306014e0c293510031014600c81350309012e15780a0805f006401780c6808b2da416189b4805f00bc330804a807b000c0c5818901bd00be01780fb01e6060a017c02f0b22006401e8049240a4724022404b803247240c1402f803200f41238259003200f413a824503d647243288053053206fc066802f023e060a01ec01903da012c17582dd007a014c14a403d8b62014433d803d0e36014e1f582a280a314b443587a30d0200f2025c01903da016c02581eb05060144029852d0d86025a029c01903d6012c8e485590ca20bc416a87370e4a02440c14051852614a40df802e80970ba4014802b80b60a0a010c84d1331004623e857b02d6323c03c400b80163b2400884211da9004601080030c2a006c2b1800b1d92014c742841f08163b447658eb503161ea442d885910aa1e1442f915d00563b5c17780108057158c34c86ed04b500460238e7f01ca1cc2005c0530042000c2b38eb5002200ac00586991dae120423c8467008e39fc0ca8ecc8017006c0298e850066008400185670316012c0058ed5075637d419287dc8017016c005404b8016006c0298e850066008400185670c2a3b5413c840f1d463b2c04285c710421f6c3f291670c2d00ae0058eb500a63a14019802100063b3c34f83870fba457402585ad0042000c30a802a809700840c5401180a2006c01080030ace014c742805f05c6011c0258e7f265600446cd404b8042000c2068ecb0096210202fceab00a2006c75a80531d0a00cc02f8ed705de011c06d809b0fca1e4c0818e7f00961034765404b80a63a1404380730095026e01080030ace014c4108e8480bf014c74280210006159c34c925b2639014675a8051008e0bbc01080031dae1a6402380531d0a00cc1718aa31d5501460b8801b0042000c2b380531d0a03e40d2840d019e3b2a005c01b00a6002c023805f00a2175452840519392014c74280511da20084001816d013a109420688411daa3b2c039c5bf0fb61f7c8b691ab08020ca4408405f80a63a1400d800b008e014476880210006159c02f846d05ca390c1d6405f80a63a1400d800b008e01447688eb50066008400185671dae1a642128ed507561f8442f8647028214f476684651d9e04b410c81a08097109476a400b80163b54010817f0005002e75a802100060bbc76b8699003615e417185db001635d49a792d7009601cc0b6405380a6017c75185c10042000c014804708463b2442082db0fbd017e75a8029008e008400184230cb2109c2148ec902e23b4476a856700be3aac1728ed70d321bb472d405388523b52010c3eb013604f40f580531d6a15d4056815301aa164408583e11d92084c0108559048e21dc38d87a3037e05d2010c68f0952197c30d8ed71c5a3994010804681ab04f405681eb0aea005c2a6858701aa04042c686f88203098408a40d5827a30a4130824c815b15d41c492d7036248a461482990f8604d204dc0530462079409381550dc2029c03740539d6a006c09f81e501421f0c08592d7008b060c08781148057016c76a402180523a1200ac01b027e00543704003a112026c0158047000643ac02290cf006a014c8e287e50f261b14871810101b6415431c80d7065a008204dc02b008e014c02290cf006a47143f287930202036c17290548007011486780530056011c01a809b1e66000c87891c5015a1f92001c045219e026c799805315661e1c04d8f33081a4374043800307da3b4a04dc42721e2014c02290cf0056011c01a91c50fbe46ac3ed916d0822437404d856b033643e40ce819f203221843e390e309ae119c6de846120aa1eec02f825f0365014e01590f7084a10a402382d31e66103c02290cf266600ac0238045219e437401a878700361cc2022c3df07c600ac0a783b10846011c20f82d3034a2882015c053008a051487b8ed300523ccc0158219003603540b090f1034643742058345219d068e0148f330b7e346c3c3885d05de223487c416180523ccc17d8ed301aa006c2b5840d0c6a43720a2c0531da600a47998421219e103c86e808700061e1c3f281a2808b069c87b80531da600a41778f33028a05841ef83d5219e011486b414580a605120d3c05b0e01014e029829107c6433c11e90f70ad600a41778f3321f200cc0d34053835243dc1f6807f00a506a61178fe100523ccc10c83e3219e0f641d590d705c61f6c027858b20aa453c9aa40ad82f602b20d3c1a705c641520d3c63d065a493498e41a3874e15b417790f882c30cb40b0419f8cb206760b882e500be41520cdcf330052011c2b691870fbe46ac0cd40bb8022020c3d080ba8337006c2138411085243c486e8d9921ed065e2ff889083270eac43d8e828243089c3d840558ea201545da40e78242367407384d483131854050417d860607046dd9295191d05d61668dba826f145c206874a82570b4c7db4127a5ae042c129931101ff006c082408b85920a5203cc49109a9018e031825f192a18f41f08eb7024e3a0c01983eb000a) (ReplayFast.packedGroup 6 0xd4130800d00860a7c1e282c100460d9c2fa84ec801b01940048571001900d603a807b0096120c0098017023a072436480d7022e4d4408380510126090c1ec8065002a085436591e90b0200d4004800d0f060eb201ac05900be00540178043053e0f1416082c3008a150405188f711f22d54338816502520e1425081571056023c1f180c5017e030422e83bf006a1d8200bc017048a077201ec66102bd00e601e8755007100f60f28039076200f413e805504ee012c01e8039007e00a40f680f50a25015601482f0807b00e413b80290afa195401e8177099e0294435804a807b02e401c803f0cc20b942be827704fa0a04014804b00aa211c434932f0079018e27282fe80ab012c3a980ca8073079413b827d00710146069831f05820afc4d0403980fa012c3a9815a801f4c4400740338c1213c420983e480470a847098498803f0434040400fa5ae0e2c39180e6801b002c00f83ef2132005484d800d001e09dc0bf400f8036005484d90050b820fbc84c8411026219dc8488fcf10a60224117916700960a1411f400d8016003c03f8019001e0034005801f07da046c3aa814b190601fc1f68015000a0fbc84c93510096017c14386970b3a42741759080801f002c00f817707de426400a800f21350036005801f002a426c1f7909900c600340bb800f80ee4d340bf400d80a20fb400a83d9211e0fbc01d807f00ea015400686c901ae003c01c81db0305003e0029093092e003c848840d212e00cc58884ff1899003e84990992136158c1cb800507ea16fc218800f026e42748ec814c801b3c6484c909b0ac6160c1cb8005004601a484884310b7e145c26b82c70fee1fcc3fa91610fd201bc849874b092e47640a683c1213a0034046406f88be47d4821861b03c620f2034c40d080a0c6484b405580ea01fc1f6801521360fbc84c83d9211e160c24a86cb1f9e1aec3f3884500a9018e005801f00c601fc05b405187da014420680c900c501461f6801507de42641ec803b08621454028806300fe01d4089821f020e075c0c880d90b42001c42783d300ba09d49174063802a426c1f790990c2a2a7a028c0050d1e1a5c84e857d05d6157410f81508067125c623401f87c6002e00f8eb70ef2007c75b807300d2002400f8eb700a23aec0058ebd01ba00ca005c01f1d6e002c76380631d8611c4038400b80a23aec03480090062176c00f8eb70ad20bb4005841f1d821ddc0bd815d0121003e3108583092e023440291610fd2003c2a44069803e3adc037806905c63aa2034c01f1d6e0bbc763862300d20f847614069803e3adc20f83df000a0bbc76385db0eee16fc0148e83085e21bc8d582e900d2002a039c4231d05014600f840b1d6d00ce20f8ec0803f007c00a8ec4803f0144019801e80a300a400f403385d2002c2b581930fbe46ac00f803300f245641778ec6806715ac0c987df23563a0c0418ec704e61f8442f827e803f0e9402880851d0600cc039800b04ea006c03c8019003e1edc118853b02123b0a042c3a5010901ce02880091d6e15ac74183ab02f209cc3ef8d9b2356021c03c8ebb082a01ca028c0511d8e020e031808280a3002475b805100161ba4048c2dd1d5101460048eb700a23a0c042ceb70eba00240428e990106018c763918700361f6c3f287e10fbe1e4c42f91ab012209fc005409180c63b1c01f856b072a09f40b982dd1d5202ec31181f30bba071a042c0091d6e021476391870fc21f7c42f91ab0602002c13e833102fe3b0a042ceb70eba109c1758ec10016006c03c86f30169020e761805d046e0622019ceb71d063a842b580330ebe1ebc3f181928067020c76380631d863a0c7508eb70066185407540339d423a0c1358eb70b8200cc1578df481073a840428083001102167418ea1010a17041358eb7230e1edc95587db22ce0abc3af408385c60ba47548241001501e630a8ec3046200bc0854073881a3b02038c61500f901be2058eba80db15ec0b5406b802601ba02fc02f17a5015e10484a880ab167c1ae405184e609a2009c01900ae055402a826103fe0804035807f1aaa34d405e805102260ba401481172622093c04180ab0032086400d80130636002a02ac0570032055402a82250e35015602b801900fe05240358e1d03fe01e42648d55096a01549a78c7680ab006403f8d5500aa10ec63b801900d601fc0f380571c3a07fc10081e92622076c8d882eb05ba155c293832280ab006c0b6813f0286015c00c82cf00aa0e3440580b30246017c6668bbe80bf20bc4068bbb069a127c3388b9a80ab006c038805500da14c4417880d069a138a02bccc30036006409f8ce1071a0a5c8d8873f2622025402f84b500fe02c40b68057074613fc41687951eae0ba4039880b18fe048c048409583b6330a02fc125029e0ba402f406b80d64c441f581c48123055c1b984ff003603f444980d1137d01ce00d82fc80d701cc03540798082044c099809501d2059c0b4816e80e7330c092814880d70064661815504620a6202fc01b19864c440824057839e072c4e64053895a1f540ac401580a60ec402980570cce016c029806b1aaa015c02f82b902aa1c24387870305d2038c07781bb1aea00546618199059e1a3202bc05300d6355402d806f00ae006c02d805300d63554082405780a601ac6aa805b236e017c02b83491eae)) (q (ReplayFast.packedGroup 6 0x409f400f80020062005c00102d900260008a4a800f000452e40058002295a001c06b0003000400e800306b2042c0f280228007000c1f78000800700dc000801d03ca042c614804b00590006001800123920794004802500ba0024025802500020d64003804d001e0e241c58049035e1c8c8a384b1002a0b042c78121000900269a88000800f00041af800303ca00041ac8389035e4d4400f805b000e4724961800903da002c00884d5004e451c00b803505e1009e000935100b60d64003801f0096012200bc00126a2472402d8359000e007c00884d500720e2c3918389035e451c25982670096013a008c54507e6497499d8048801700049a8802503da0d641c58723071206bc0d6801f23924b0c004800b05ca0cbc17c83030066451c28b8319002200d433f85ba801700049a8802506b20e2c3918389035e007c02d800723920bc4025802b0092451c13384b309aa00c2004c1e5009611cc00083592586011c0268389007600f40d681af000607940f681eb0092451c00482e50caa12a4020802701ee01b42e683f2801300041ac804d26a207940128047009200e4239805b04be002401480168013002c00483b104561224021909880630054014c2c10041005600a8c270009007e00f8030800300dc0f28003015e000426781828003000c0a782ef000200e402d82e900be0144025832d066a013c01480a2805f0a14017404b850a012a016c0a70059013e143802c80930124016404d8ea600b2023c25300590116127802c8083082c016403f840200b201ec247005900ee122802c805300040288029057e0cd44f64035991e0be4248403180ba0092015d2830059009651f80a1022a00c450b801b145e00bc9418a35005600946ba8a44806304541af801b145d00be017803b01fd00be01d8012805b012c388801b005a00ec523402da6a2004a015c1d30041008e129804a803b16e40174017814200563c68abc801f003c00981e50319003e001800f002a007400c401583ca012c0158114801f005417182e905de010400b81e503da008c0258245048e01248a38115269e0e2c00784690a4e047c10584a880530af401a401780d600640f4815500360b8c17482ef00824d3c1c592d7071211a439187210a4e06b40d7832b020a015c0ff875304a2047c2cc4001802e27c401482c10001005e00b8114805301f45458017899e000c6a4400196d62264000806716cd000644c8001002a001c00b82390b5e22643aa8b66802f2264121804a80030d4405089b103a600a447c8b5d06ce0d945b88ac905b21fc4415882d0f2a21c415784ff0bbe00047098017059500a601780d88043008400d8037130100864c5801b130200c401089971322264c00d898100624a0c4c1860306ee0d2c014898f0d7e00b44c9874f12fa4c3440f882b0876013401e92d7132900f63398671130a37044c64031805a25f40f889870062265c00d802d12fa26044c98025132100c600d8755130100a601480310077079402540258fe220b4438879510561f2427f86c1067a0c7401291d7058a03e431e835905e100c601889970d9a142c6e6898913260afc0f2897e8063264401b802d12fa1fc4416879510561f2427f87b3050a4a0c4c382cb05b2384c012831d0ebe1ebc01880db0f2100de0f28114805b006c4c08365017227ac4c5402980362602010c6cf1b89007e0018236802f19bc3368890801b498441688710f2a20ac3e481d30e9e31fc6b980251c260c7404f80db0ebe1e443d740018f921d3c63f86c1063a35cc000833d1c26183c8eb8623032d002e001800a800f00e4141400387da00a400181e5002d000e00382e5000e00a401c857d0076000c90b803e8007001c00180290afa005403f80e11d0e49d407882ef0092030c006840701ae1b22001c0290072001c2be83e307da0054016868f008a079417582ef009e0aac8cb801f006e052c07680e11d0e04bc93a80f1110e012406184070d920184206817d252a114c0108af50006011c34f803c80431a3c010830f04ca014c34f812b0271014e292912d0b462c12010c0a100a6149401040538d1e1a7c25b85410ee6000c19a8b5e803f00ec90b801e809f00a40f283ed002f005c0bb403f85fe1e2c03181b7037e154c2ac824b007e0262022c2e5000d00b6014818f005900fe20384a8805b00b402f403da0a24ce4865402d83ca00a2015c739011500a600383ed076a01fc175803f00d5001e1f68015000e00b4015807f07b21a7411786b707c600ec0548045022205fc01e8053084e00a4249404582aa006c0c38643020900f600d813f043213d422e91131fe20ab402787db229e07e41428104805b001c00c83ed000e1a7435b822f003604fc4e8802d179e35d45eb934f02da1fc4157882b17261f24045825304720d249328ba4805b0fb4003869d0d6e1a4a015c019000f001c0f2818f0305001e003802d000e09d417882d107c60fb41ce8727091e124c0038275007601fc03a86c90492092c12280ed025e04ec72381ed02c600f408c828d0a121d6a003c02b05ba0054011803b03ca0fb40bb8007009601d438d80930e6649d2015c0390055010e7908181000500fe00d822f04a60412007cf0b001d00d616180a0804700e4979401780264d4402f804b090600540178075002e024c08386c9022e08e4121805101ae) (q (ReplayFast.packedGroup 1 0x440268047047200fc022801b000a384c0044011855e0042006c01b000600441ad800b06920014004802f09fe0032008c01b0021000600080128023) (ReplayFast.packedGroup 0 0x80210002003c001801b1aea001c001801b269e002c0068389035a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31376 : (runProg 6 (evenMask 217) (s31376,get4 s31376 0) p31376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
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
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h24 h42 h82 h88 h90 h92 h100 h102 h104
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,Z7422,(R u1 Z3 1)⟩,⟨Z950,(R (R (R Z4885 u42 42) u72 72) u112 112),Z950,Z950⟩,⟨(R Z1896 u38 38),(R Z5656 u42 42),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z6562,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z188 u72 72),Z3868,(R Z7633 u92 92),(R Z188 u72 72)⟩,⟨(R u82 Z1121 82),(R Z5000 u12 12),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2178,Z5955,Z2178,Z2178⟩,⟨(R u127 Z3051 127),Z6716,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R Z4240 u112 112),Z7760,(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R Z1389 u92 92),Z5143,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6091,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3211,Z6936,Z3211,Z3211⟩⟩,⟨⟨Z693,(R (R Z4735 u12 12) u72 72),Z693,Z693⟩,⟨Z1606,(R Z5308 u112 112),Z1606,Z1606⟩,⟨Z2594,Z6340,Z2594,Z2594⟩,⟨Z3375,(R Z7113 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z7445,(R u65 Z27 65)⟩,⟨Z978,(R (R Z4914 u12 12) u42 42),Z978,Z978⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5737 u42 42),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2920 49),Z6592,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z261,(R Z3980 u72 72),(R Z7656 u92 92),Z261⟩,⟨(R u24 Z1185 24),(R (R Z5040 u12 12) u42 42),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2214,Z5991,Z2214,Z2214⟩,⟨Z3092,(R Z6781 u92 92),Z3092,Z3092⟩⟩,⟨⟨Z507,(R Z4303 u120 120),Z7816,Z507⟩,⟨Z1481,Z5185,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6135,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6979 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z720,(R Z4757 u72 72),Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5359 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,Z6448,Z2652,Z2652⟩,⟨Z3498,Z7136,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3773,Z7488,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1048,(R (R Z4934 u12 12) u120 120),Z1048,Z1048⟩,⟨(R Z2104 u42 42),(R (R Z5833 u103 103) u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2976,Z6627,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z305 15),(R Z4052 u12 12),(R Z7686 u92 92),(R u15 Z305 15)⟩,⟨(R u24 Z1201 24),(R Z5056 u12 12),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6023,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u63 Z3128 63),(R Z6825 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z595,(R Z4504 u120 120),Z595,Z595⟩,⟨Z1515,Z5206,Z1515,Z1515⟩,⟨(R u49 Z2519 49),Z6168,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3265 63),Z7007,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4786 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),(R (R Z5400 u42 42) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),(R Z6488 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3581,(R Z7295 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,Z7596,(R u65 Z130 65)⟩,⟨(R u24 Z1078 24),(R Z4960 u12 12),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2134,(R (R Z5863 u112 112) u120 120),Z2134,Z2134⟩,⟨(R u90 Z3007 90),Z6688,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4128,Z7718,(R u1 Z423 1)⟩,⟨(R u90 Z1321 90),(R Z5081 u42 42),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2313,Z6060,Z2313,Z2313⟩,⟨Z3184,Z6874,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z647 79),(R Z4680 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1541,(R Z5255 u120 120),Z1541,Z1541⟩,⟨Z2541,Z6283,Z2541,Z2541⟩,⟨Z3319,Z7067,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4811 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5462,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2768,Z6532,Z2768,Z2768⟩,⟨Z3637,Z7350,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3703,(R Z7429 u92 92),(R u1 Z7 1)⟩,⟨Z961,(R (R Z4894 u72 72) u112 112),Z961,Z961⟩,⟨(R Z1923 u103 103),(R (R Z5689 u42 42) u112 112),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z2826 63),Z6567,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,(R Z7640 u92 92),(R u1 Z213 1)⟩,⟨(R u24 Z1132 24),(R (R Z5008 u12 12) u112 112),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2182,Z5960,Z2182,Z2182⟩,⟨(R u127 Z3062 127),Z6729,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4248,Z7764,(R u90 Z488 90)⟩,⟨Z1399,Z5147,Z1399,Z1399⟩,⟨Z2380,Z6096,Z2380,Z2380⟩,⟨Z3218,Z6943,Z3218,Z3218⟩⟩,⟨⟨Z702,(R (R Z4740 u12 12) u72 72),Z702,Z702⟩,⟨(R (R Z1653 u88 88) u92 92),Z5315,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2608 49),Z6410,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3412,(R Z7117 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7451,Z35⟩,⟨(R u24 Z988 24),(R (R Z4918 u12 12) u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5748 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2932 49),Z6599,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3992 u72 72),(R Z7664 u92 92),(R Z271 u38 38)⟩,⟨(R u24 Z1189 24),(R (R Z5044 u12 12) u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2235,Z5998,Z2235,Z2235⟩,⟨Z3100,(R Z6806 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z531 15),Z4328,Z7836,(R u15 Z531 15)⟩,⟨Z1495,(R Z5191 u120 120),Z1495,Z1495⟩,⟨(R Z2475 u40 40),Z6147,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3252 127),Z6983,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4768 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5365 u103 103),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2670 u36 36),(R Z6456 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3517,Z7148,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,(R Z7576 u92 92),(R u1 Z92 1)⟩,⟨Z1057,(R Z4939 u12 12),Z1057,Z1057⟩,⟨Z2109,(R (R Z5840 u42 42) u120 120),Z2109,Z2109⟩,⟨(R (R Z2990 u26 26) u42 42),Z6663,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4072 u12 12),Z7691,(R u15 Z318 15)⟩,⟨(R Z1260 u26 26),Z5062,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u100 Z2277 100),Z6028,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3151 127),Z6829,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4628 u103 103),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u90 Z1527 90),(R Z5215 u42 42),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2524 49),Z6244,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7028,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z758,(R (R Z4792 u42 42) u72 72),Z758,Z758⟩,⟨(R u100 Z1801 100),(R Z5408 u112 112),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2724,Z6496,Z2724,Z2724⟩,⟨Z3589,Z7329,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3841,Z7611,(R (R Z163 u12 12) u36 36)⟩,⟨Z1085,(R Z4979 u12 12),Z1085,Z1085⟩,⟨Z2166,Z5868,Z2166,Z2166⟩,⟨Z3012,Z6696,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z437 65),Z4172,Z7723,(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5085 u120 120),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2326,Z6066,Z2326,Z2326⟩,⟨Z3190,(R Z6889 u92 92),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z658 79),(R Z4700 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1545 90),Z5262,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2546 49),Z6292,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,Z7078,Z3325,Z3325⟩⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R Z4836 u72 72),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u100 Z1860 100),Z5502,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2777 u38 38),Z6538,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3644,Z7365,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3724,Z7434,(R u1 Z12 1)⟩,⟨(R Z965 u81 81),(R (R Z4901 u72 72) u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5704 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u24 Z2863 24),Z6572,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R Z7644 u92 92),(R u65 Z227 65)⟩,⟨Z1171,(R (R (R Z5029 u12 12) u42 42) u103 103),Z1171,Z1171⟩,⟨Z2187,Z5978,Z2187,Z2187⟩,⟨Z3073,(R Z6736 u92 92),Z3073,Z3073⟩⟩,⟨⟨Z496,Z4268,Z7768,Z496⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5172 u42 42),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u102 Z2392 102),Z6108,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3224,Z6966,Z3224,Z3224⟩⟩,⟨⟨Z710,(R (R (R Z4747 u12 12) u72 72) u112 112),Z710,Z710⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5324 u120 120),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2624 113),Z6420,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z7122,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,Z7474,(R u1 Z40 1)⟩,⟨(R u82 Z1000 82),(R Z4922 u12 12),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z1975 102),Z5752,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2946 113),Z6612,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4020 u72 72) u103 103),(R Z7678 u92 92),(R u102 Z282 102)⟩,⟨(R u24 Z1193 24),(R (R Z5048 u12 12) u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2240,Z6011,Z2240,Z2240⟩,⟨Z3118,Z6815,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z545 79),(R Z4356 u112 112),Z7845,(R u79 Z545 79)⟩,⟨Z1500,Z5196,Z1500,Z1500⟩,⟨(R Z2479 u40 40),Z6153,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3256 127),Z6988,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4773 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z5369 u112 112),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u100 Z2681 100),(R Z6474 u92 92),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3525,Z7164,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3808,Z7583,(R u65 Z115 65)⟩,⟨Z1065,(R (R Z4945 u12 12) u42 42),Z1065,Z1065⟩,⟨Z2115,(R (R Z5844 u42 42) u120 120),Z2115,Z2115⟩,⟨(R u90 Z2995 90),Z6675,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4096 u12 12) u42 42),Z7695,(R u24 Z356 24)⟩,⟨(R u90 Z1267 90),(R Z5069 u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2284,Z6040,Z2284,Z2284⟩,⟨(R u127 Z3162 127),Z6835,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4656 u42 42),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u90 Z1531 90),Z5221,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2528 113),Z6254,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z7033,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4797 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1847 100),(R Z5414 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2733 113),Z6512,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z7334 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3847,Z7624,(R (R Z167 u12 12) u36 36)⟩,⟨(R u24 Z1092 24),(R (R Z4987 u12 12) u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2170,Z5882,Z2170,Z2170⟩,⟨(R u63 Z3024 63),Z6703,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4192,Z7727,(R u65 Z449 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5099 u120 120),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2344,Z6071,Z2344,Z2344⟩,⟨Z3196,Z6898,Z3196,Z3196⟩⟩,⟨⟨Z671,(R Z4716 u112 112),Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5267,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z6312,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R Z7095 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z917,(R (R Z4852 u42 42) u72 72),Z917,Z917⟩,⟨(R u100 Z1864 100),Z5587,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u102 Z2789 102),Z6551,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3661,Z7389,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7441,(R u65 Z21 65)⟩,⟨Z970,(R Z4905 u12 12),Z970,Z970⟩,⟨(R u102 Z1958 102),(R Z5733 u42 42),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2880 u40 40),Z6587,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z244,Z3886,(R Z7649 u92 92),Z244⟩,⟨(R Z1180 u88 88),(R (R Z5036 u12 12) u42 42),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2193,(R Z5984 u92 92),Z2193,Z2193⟩,⟨Z3086,(R Z6767 u92 92),Z3086,Z3086⟩⟩,⟨⟨Z500,Z4292,Z7809,Z500⟩,⟨Z1465,(R Z5176 u42 42),Z1465,Z1465⟩,⟨Z2401,Z6128,Z2401,Z2401⟩,⟨Z3228,(R Z6972 u92 92),Z3228,Z3228⟩⟩,⟨⟨Z716,(R Z4751 u72 72),Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5349 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6438,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,Z7126,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z7481,(R u65 Z63 65)⟩,⟨Z1023,(R (R Z4930 u12 12) u42 42),Z1023,Z1023⟩,⟨(R Z2002 u40 40),(R (R Z5824 u103 103) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),Z6619,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4036 u72 72) u112 112),(R Z7682 u92 92),(R u102 Z293 102)⟩,⟨(R u24 Z1197 24),(R (R Z5052 u12 12) u112 112),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6018,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3122 u92 92),(R Z6820 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4440 u103 103),Z7849,(R u79 Z556 79)⟩,⟨Z1508,Z5202,Z1508,Z1508⟩,⟨(R u49 Z2513 49),Z6159,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3260 127),Z6996,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4781 u72 72) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1785,(R (R Z5393 u103 103) u112 112),Z1785,Z1785⟩,⟨(R u100 Z2693 100),(R Z6483 u92 92),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3559,Z7169,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,Z7587,(R u65 Z126 65)⟩,⟨(R Z1072 u81 81),(R (R Z4949 u12 12) u120 120),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2122,(R (R Z5848 u42 42) u112 112),Z2122,Z2122⟩,⟨Z3003,Z6680,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4112 u12 12) u120 120),Z7703,(R u1 Z411 1)⟩,⟨Z1280,Z5073,Z1280,Z1280⟩,⟨Z2300,(R Z6054 u92 92),Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6846,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4665 u42 42),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1537 90),(R Z5244 u120 120),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2534 113),Z6272,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),(R Z7056 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4806 u42 42) u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5443,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2750,Z6520,Z2750,Z2750⟩,⟨Z3620,(R Z7341 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z181,Z3860,Z7629,Z181⟩,⟨(R u82 Z1109 82),(R Z4991 u12 12),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2174,Z5922,Z2174,Z2174⟩,⟨(R u63 Z3037 63),Z6708,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4211,Z7731,Z459⟩,⟨Z1345,Z5136,Z1345,Z1345⟩,⟨Z2351,Z6084,Z2351,Z2351⟩,⟨Z3201,Z6927,Z3201,Z3201⟩⟩,⟨⟨Z688,(R Z4728 u120 120),Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5295 u42 42) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6328,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3357,(R Z7108 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z940,(R Z4858 u72 72),Z940,Z940⟩,⟨Z1886,Z5607,Z1886,Z1886⟩,⟨(R u102 Z2799 102),Z6556,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3668,Z7396,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R Z7423 u92 92),(R u1 Z4 1)⟩,⟨Z951,(R (R (R Z4886 u42 42) u72 72) u120 120),Z951,Z951⟩,⟨(R u102 Z1905 102),(R Z5659 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),Z6563,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3873,(R Z7634 u92 92),Z194⟩,⟨(R Z1126 u88 88),(R Z5001 u12 12),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2179,Z5956,Z2179,Z2179⟩,⟨(R u127 Z3056 127),(R Z6719 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4241 u120 120),Z7761,(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1390 u92 92),(R Z5144 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6092,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3212,Z6937,Z3212,Z3212⟩⟩,⟨⟨Z694,(R (R Z4736 u12 12) u72 72),Z694,Z694⟩,⟨(R u24 Z1617 24),(R Z5310 u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2597 49),Z6344,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,(R Z7114 u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3742,Z7447,(R u65 Z28 65)⟩,⟨Z979,(R Z4915 u12 12),Z979,Z979⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5741,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2921 49),Z6594,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z268,(R Z3984 u72 72),(R Z7657 u92 92),Z268⟩,⟨(R u24 Z1186 24),(R (R Z5041 u12 12) u42 42),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2217,Z5992,Z2217,Z2217⟩,⟨Z3094,Z6782,Z3094,Z3094⟩⟩,⟨⟨Z512,(R Z4304 u120 120),Z7817,Z512⟩,⟨Z1482,(R Z5188 u112 112),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6980 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z721,(R (R Z4765 u72 72) u120 120),Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5360 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,(R Z6452 u92 92),Z2665,Z2665⟩,⟨Z3500,Z7141,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3774,(R Z7568 u92 92),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1051,(R Z4935 u12 12),Z1051,Z1051⟩,⟨(R Z2105 u42 42),(R (R Z5834 u103 103) u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2986 u42 42),Z6628,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4056 u12 12),(R Z7687 u92 92),(R u15 Z308 15)⟩,⟨(R u24 Z1202 24),Z5057,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u100 Z2270 100),Z6024,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u63 Z3136 63),(R Z6826 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z602,(R Z4528 u42 42),Z602,Z602⟩,⟨Z1516,Z5207,Z1516,Z1516⟩,⟨(R u49 Z2520 49),Z6234,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3266 63),Z7008,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4787 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1791,(R Z5401 u42 42),Z1791,Z1791⟩,⟨(R u49 Z2712 49),(R Z6492 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3585,Z7302,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3828,Z7604,Z139⟩,⟨(R u24 Z1079 24),(R (R Z4962 u12 12) u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2135,(R Z5864 u112 112),Z2135,Z2135⟩,⟨Z3008,Z6691,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z424 1),Z4144,Z7720,(R u1 Z424 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5082,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2315,Z6062,Z2315,Z2315⟩,⟨Z3185,Z6875,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z648 79),(R Z4684 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1542,Z5256,Z1542,Z1542⟩,⟨(R u49 Z2542 49),Z6286,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z7070 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4812 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5463,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2774 u38 38),Z6534,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3639,Z7351,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3704,(R Z7430 u92 92),(R u1 Z8 1)⟩,⟨Z962,(R Z4896 u72 72),Z962,Z962⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5691 u42 42),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2847 127),Z6568,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R Z7641 u92 92),(R u65 Z221 65)⟩,⟨(R u24 Z1133 24),(R (R Z5009 u12 12) u120 120),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2183,Z5966,Z2183,Z2183⟩,⟨(R u127 Z3063 127),Z6730,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z489,Z4252,Z7765,Z489⟩,⟨Z1401,(R Z5166 u103 103),Z1401,Z1401⟩,⟨(R u102 Z2382 102),Z6099,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3220,Z6944,Z3220,Z3220⟩⟩,⟨⟨Z704,(R (R (R Z4744 u12 12) u42 42) u72 72),Z704,Z704⟩,⟨(R (R Z1654 u88 88) u92 92),Z5316,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2610 49),Z6411,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3413,Z7118,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z7452,(R u1 Z36 1)⟩,⟨(R u24 Z989 24),(R Z4919 u12 12),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u102 Z1967 102),(R Z5749 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2935,Z6600,Z2935,Z2935⟩⟩,⟨⟨(R Z272 u38 38),(R Z4000 u72 72),(R Z7673 u92 92),(R Z272 u38 38)⟩,⟨(R u24 Z1190 24),(R Z5045 u12 12),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2236,Z5999,Z2236,Z2236⟩,⟨Z3108,Z6807,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z539 79),(R Z4340 u103 103),Z7841,(R u79 Z539 79)⟩,⟨Z1496,Z5192,Z1496,Z1496⟩,⟨(R Z2476 u40 40),Z6148,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3253 127),Z6984,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4769 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5366 u42 42),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2671 u36 36),(R Z6460 u92 92),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3519,Z7151,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3797,(R Z7577 u92 92),(R u1 Z101 1)⟩,⟨Z1059,(R Z4940 u12 12),Z1059,Z1059⟩,⟨Z2110,(R Z5841 u42 42),Z2110,Z2110⟩,⟨(R (R Z2991 u26 26) u42 42),Z6664,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4076 u12 12),Z7692,(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),(R Z5066 u42 42),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2278,Z6031,Z2278,Z2278⟩,⟨(R u127 Z3152 127),Z6831,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z613,(R (R Z4636 u103 103) u112 112),Z613,Z613⟩,⟨Z1528,(R Z5218 u112 112),Z1528,Z1528⟩,⟨(R u113 Z2525 113),(R Z6246 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z7029,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4793 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1817 u103 103),Z5411,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2727 113),Z6499,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3595,Z7331,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3842,Z7620,(R Z164 u36 36)⟩,⟨Z1086,(R Z4980 u12 12),Z1086,Z1086⟩,⟨Z2167,(R (R Z5870 u112 112) u120 120),Z2167,Z2167⟩,⟨Z3018,Z6700,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),(R Z4176 u112 112),Z7724,(R u65 Z440 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5086,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2327,Z6067,Z2327,Z2327⟩,⟨Z3191,Z6890,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z659 79),Z4704,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1546,(R Z5264 u112 112),Z1546,Z1546⟩,⟨(R u49 Z2547 49),(R Z6304 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,Z7079,Z3326,Z3326⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4838 u72 72),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5503 u112 112) u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R Z2778 u38 38),Z6539,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3645,Z7374,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,Z7436,(R u1 Z18 1)⟩,⟨(R Z966 u81 81),(R (R Z4902 u72 72) u120 120),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1955 102),(R Z5706 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2870,Z6580,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R Z7646 u92 92),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z5032 u12 12) u103 103) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2188,Z5980,Z2188,Z2188⟩,⟨Z3075,Z6737,Z3075,Z3075⟩⟩,⟨⟨(R u90 Z497 90),Z4272,Z7788,(R u90 Z497 90)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5173 u42 42),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2393,Z6112,Z2393,Z2393⟩,⟨Z3225,Z6968,Z3225,Z3225⟩⟩,⟨⟨Z711,(R (R (R Z4748 u12 12) u72 72) u120 120),Z711,Z711⟩,⟨Z1659,Z5325,Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z6428,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,Z7123,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,Z7478,(R u1 Z42 1)⟩,⟨Z1006,(R Z4924 u12 12),Z1006,Z1006⟩,⟨Z1989,(R (R Z5817 u42 42) u103 103),Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z6615,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4024 u42 42) u72 72),(R Z7679 u92 92),(R u102 Z283 102)⟩,⟨(R u24 Z1194 24),(R Z5049 u12 12),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2241,Z6012,Z2241,Z2241⟩,⟨(R Z3119 u92 92),Z6817,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4360 u120 120),Z7846,(R u79 Z550 79)⟩,⟨Z1502,Z5197,Z1502,Z1502⟩,⟨(R u49 Z2509 49),Z6155,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z6989,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4777 u42 42) u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R Z5370 u120 120),Z1765,Z1765⟩,⟨Z2682,(R Z6476 u92 92),Z2682,Z2682⟩,⟨Z3553,Z7165,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,Z7584,(R u65 Z116 65)⟩,⟨Z1069,(R Z4946 u12 12),Z1069,Z1069⟩,⟨Z2116,(R Z5845 u42 42),Z2116,Z2116⟩,⟨(R u90 Z2998 90),Z6676,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z364,(R Z4100 u12 12),Z7696,Z364⟩,⟨(R u90 Z1268 90),(R Z5070 u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u100 Z2288 100),Z6042,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3163 127),Z6836,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4660 u42 42) u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u90 Z1532 90),Z5235,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2530 113),Z6256,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z7034,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4798 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1848 100),(R Z5415 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2739 113),Z6513,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,(R Z7335 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z175,Z3848,Z7625,Z175⟩,⟨Z1096,(R (R Z4988 u12 12) u120 120),Z1096,Z1096⟩,⟨Z2171,Z5890,Z2171,Z2171⟩,⟨(R u63 Z3025 63),Z6704,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4196,Z7728,(R u65 Z450 65)⟩,⟨Z1341,(R Z5131 u42 42),Z1341,Z1341⟩,⟨Z2345,Z6072,Z2345,Z2345⟩,⟨Z3197,Z6900,Z3197,Z3197⟩⟩,⟨⟨Z676,(R Z4720 u112 112),Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5292 u42 42),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6314,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,Z7103,Z3352,Z3352⟩⟩,⟨⟨Z937,(R (R Z4855 u72 72) u112 112),Z937,Z937⟩,⟨(R u100 Z1868 100),(R Z5601 u42 42),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u102 Z2796 102),Z6552,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3663,Z7390,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,Z7442,(R u65 Z23 65)⟩,⟨(R u24 Z975 24),(R Z4909 u12 12),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1959 102),(R (R Z5734 u42 42) u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2912,Z6588,Z2912,Z2912⟩⟩,⟨⟨Z247,(R Z3898 u12 12),(R Z7650 u92 92),Z247⟩,⟨Z1181,(R (R Z5037 u12 12) u42 42),Z1181,Z1181⟩,⟨Z2197,Z5986,Z2197,Z2197⟩,⟨Z3087,Z6768,Z3087,Z3087⟩⟩,⟨⟨(R u90 Z501 90),Z4296,Z7810,(R u90 Z501 90)⟩,⟨Z1469,(R Z5177 u42 42),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6130,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3229,(R Z6973 u92 92),Z3229,Z3229⟩⟩,⟨⟨Z717,(R Z4752 u72 72),Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5350,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6440,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z7127,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3767,Z7485,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1025,(R Z4931 u12 12),Z1025,Z1025⟩,⟨Z2083,(R Z5826 u103 103),Z2083,Z2083⟩,⟨Z2961,Z6620,Z2961,Z2961⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4040 u72 72) u120 120),(R Z7683 u92 92),(R Z294 u72 72)⟩,⟨(R u24 Z1198 24),(R (R Z5053 u12 12) u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6019,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R Z3123 u92 92),(R Z6821 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4444 u42 42),Z7850,(R u79 Z557 79)⟩,⟨Z1509,Z5203,Z1509,Z1509⟩,⟨(R u49 Z2514 49),Z6160,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3262 127),Z6998,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4782 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),(R Z5397 u42 42),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2695 u120 120),(R Z6484 u92 92),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3560,Z7170,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,Z7592,(R u65 Z127 65)⟩,⟨(R Z1074 u81 81),(R Z4950 u12 12),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2130,(R (R Z5849 u42 42) u112 112),Z2130,Z2130⟩,⟨(R u90 Z3004 90),Z6682,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4116 u12 12),Z7707,(R u1 Z414 1)⟩,⟨(R Z1287 u81 81),Z5075,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2303,(R Z6056 u92 92),Z2303,Z2303⟩,⟨Z3175,Z6854,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R Z4668 u42 42),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1538 90),Z5246,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2535 113),Z6276,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7057,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z790 79),(R Z4808 u72 72),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1853 100),(R Z5451 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2753,Z6522,Z2753,Z2753⟩,⟨Z3632,(R Z7342 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3861,Z7630,(R u100 Z182 100)⟩,⟨Z1110,(R (R Z4995 u12 12) u42 42),Z1110,Z1110⟩,⟨Z2175,Z5930,Z2175,Z2175⟩,⟨(R u127 Z3045 127),Z6711,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4212,Z7732,(R (R Z480 u12 12) u26 26)⟩,⟨Z1350,Z5137,Z1350,Z1350⟩,⟨Z2352,Z6087,Z2352,Z2352⟩,⟨Z3203,Z6929,Z3203,Z3203⟩⟩,⟨⟨Z689,Z4731,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5296 u42 42),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z6332,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R Z7109 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z941,(R (R (R Z4879 u72 72) u103 103) u112 112),Z941,Z941⟩,⟨(R Z1892 u38 38),(R Z5636 u42 42),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2801 u120 120),Z6558,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3670,Z7417,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3699,(R Z7424 u92 92),(R u1 Z5 1)⟩,⟨Z952,(R (R Z4887 u42 42) u72 72),Z952,Z952⟩,⟨(R u102 Z1906 102),(R Z5660 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2820 63),Z6564,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3874,(R Z7638 u92 92),(R u1 Z200 1)⟩,⟨Z1129,(R Z5006 u12 12),Z1129,Z1129⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨(R u127 Z3057 127),Z6720,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R Z4243 u120 120),Z7762,(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R Z1392 u92 92),(R Z5145 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6094,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3214,Z6941,Z3214,Z3214⟩⟩,⟨⟨Z695,(R (R Z4738 u12 12) u72 72),Z695,Z695⟩,⟨Z1629,(R Z5311 u120 120),Z1629,Z1629⟩,⟨(R u49 Z2598 49),Z6348,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R Z7115 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3745,Z7449,(R u65 Z30 65)⟩,⟨Z980,(R Z4916 u12 12),Z980,Z980⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5743 u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2926 49),Z6595,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3987 u72 72),(R Z7658 u92 92),(R Z269 u38 38)⟩,⟨(R u24 Z1187 24),(R Z5042 u12 12),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2218,Z5994,Z2218,Z2218⟩,⟨Z3096,Z6789,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z525 15),Z4308,Z7834,(R u15 Z525 15)⟩,⟨Z1491,(R Z5189 u112 112),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6139,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6981 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z722,(R Z4766 u72 72),Z722,Z722⟩,⟨Z1712,Z5361,Z1712,Z1712⟩,⟨(R Z2668 u36 36),(R Z6454 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3503,Z7144,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R Z7573 u92 92),Z88⟩,⟨Z1052,(R Z4936 u12 12),Z1052,Z1052⟩,⟨(R Z2107 u42 42),(R Z5838 u42 42),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2987 u26 26),Z6656,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4060 u12 12),Z7688,(R u15 Z309 15)⟩,⟨Z1235,Z5058,Z1235,Z1235⟩,⟨Z2272,Z6026,Z2272,Z2272⟩,⟨(R u63 Z3138 63),(R Z6827 u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z604,(R Z4544 u120 120),Z604,Z604⟩,⟨Z1520,Z5210,Z1520,Z1520⟩,⟨(R u49 Z2521 49),Z6236,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3267 63),Z7022,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4788 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1799 100),(R Z5402 u42 42),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2717 49),Z6494,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3586,Z7304,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z7606,Z141⟩,⟨(R u24 Z1080 24),(R (R Z4963 u12 12) u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2163,(R Z5865 u112 112),Z2163,Z2163⟩,⟨(R u90 Z3009 90),Z6692,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4164 u42 42),Z7721,(R u1 Z426 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5083,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2318,Z6063,Z2318,Z2318⟩,⟨Z3186,Z6881,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z656 79),Z4692,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1543 90),Z5257,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2543 49),Z6288,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3322,Z7071,Z3322,Z3322⟩⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R Z4827 u72 72),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨(R u100 Z1858 100),(R (R Z5491 u42 42) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2775,Z6535,Z2775,Z2775⟩,⟨Z3641,Z7357,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R Z7431 u92 92),(R u1 Z9 1)⟩,⟨Z963,(R (R (R Z4898 u72 72) u112 112) u120 120),Z963,Z963⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5700,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2850 127),Z6570,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R Z7642 u92 92),(R u65 Z225 65)⟩,⟨Z1167,(R Z5010 u12 12),Z1167,Z1167⟩,⟨Z2184,Z5968,Z2184,Z2184⟩,⟨Z3068,Z6732,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z491 90),Z4256,Z7766,(R u90 Z491 90)⟩,⟨Z1403,(R (R Z5168 u103 103) u112 112),Z1403,Z1403⟩,⟨(R u102 Z2383 102),Z6100,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3222,Z6945,Z3222,Z3222⟩⟩,⟨⟨Z705,(R (R Z4745 u12 12) u72 72),Z705,Z705⟩,⟨(R Z1655 u92 92),(R Z5320 u42 42),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2621 113),Z6412,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3415,Z7119,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7456,(R u1 Z37 1)⟩,⟨Z990,(R Z4920 u12 12),Z990,Z990⟩,⟨(R u102 Z1968 102),(R Z5750 u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2940 113),Z6608,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4004 u72 72),(R Z7674 u92 92),(R Z273 u38 38)⟩,⟨(R u24 Z1191 24),(R Z5046 u12 12),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2237,Z6000,Z2237,Z2237⟩,⟨Z3109,Z6812,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z543 79),(R Z4344 u42 42),Z7843,(R u79 Z543 79)⟩,⟨Z1497,Z5193,Z1497,Z1497⟩,⟨Z2477,Z6151,Z2477,Z2477⟩,⟨(R u127 Z3254 127),Z6986,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4771 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5367,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2672 u36 36),(R Z6464 u92 92),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3521,Z7159,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,Z7578,(R u1 Z103 1)⟩,⟨Z1063,(R Z4941 u12 12),Z1063,Z1063⟩,⟨Z2112,(R Z5842 u42 42),Z2112,Z2112⟩,⟨Z2992,Z6668,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4092 u12 12) u103 103),Z7693,(R u79 Z343 79)⟩,⟨(R u90 Z1264 90),Z5067,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u100 Z2282 100),Z6032,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u127 Z3153 127),Z6833,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4651 u42 42),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1529,(R Z5219 u120 120),Z1529,Z1529⟩,⟨(R u113 Z2526 113),(R Z6248 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z7030,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4795 u72 72) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5412 u112 112) u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2731 113),Z6500,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3596,(R Z7332 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3843,Z7621,(R (R Z165 u12 12) u36 36)⟩,⟨(R u24 Z1090 24),(R Z4985 u12 12),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2168,(R Z5871 u112 112),Z2168,Z2168⟩,⟨(R u63 Z3019 63),Z6701,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4180 u120 120),Z7725,(R u65 Z441 65)⟩,⟨(R u90 Z1333 90),Z5087,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨Z3194,Z6891,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),Z4708,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1550,(R Z5265 u120 120),Z1550,Z1550⟩,⟨(R u49 Z2549 49),Z6310,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z7080,Z3327,Z3327⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z4846 u72 72) u120 120),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5506 u120 120),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2779 u38 38),Z6540,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3647,Z7385,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,Z7439,(R u65 Z19 65)⟩,⟨(R Z967 u81 81),(R Z4903 u72 72),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1956 102),(R (R Z5728 u103 103) u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u24 Z2872 24),Z6583,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z237 65),Z3884,(R Z7647 u92 92),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z5033 u12 12) u103 103) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,(R Z5981 u92 92),Z2189,Z2189⟩,⟨Z3082,Z6744,Z3082,Z3082⟩⟩,⟨⟨Z498,(R Z4284 u103 103),Z7789,Z498⟩,⟨Z1447,(R (R Z5174 u42 42) u112 112),Z1447,Z1447⟩,⟨(R u102 Z2394 102),Z6120,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3226,Z6970,Z3226,Z3226⟩⟩,⟨⟨Z714,(R (R Z4749 u12 12) u72 72),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5326,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6432,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z7124,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7479,(R u1 Z44 1)⟩,⟨(R u82 Z1012 82),(R Z4925 u12 12),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1990,(R (R (R Z5819 u42 42) u103 103) u112 112),Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z6616,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z290,(R Z4028 u72 72),(R Z7680 u92 92),Z290⟩,⟨(R u24 Z1195 24),(R Z5050 u12 12),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2242,Z6015,Z2242,Z2242⟩,⟨(R Z3120 u92 92),(R Z6818 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z551 79),Z4364,Z7847,(R u79 Z551 79)⟩,⟨Z1503,(R Z5200 u103 103),Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z6156,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z6990,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4778 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,Z5371,Z1782,Z1782⟩,⟨(R u100 Z2683 100),(R Z6480 u92 92),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3555,Z7166,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,Z7585,(R u65 Z117 65)⟩,⟨(R Z1070 u81 81),(R Z4947 u12 12),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2119,(R Z5846 u42 42),Z2119,Z2119⟩,⟨(R u90 Z3001 90),Z6677,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4104 u12 12),Z7700,(R u24 Z365 24)⟩,⟨(R u90 Z1271 90),Z5071,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2291 u112 112),Z6044,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨(R u127 Z3164 127),Z6837,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,(R (R Z4661 u42 42) u120 120),Z618,Z618⟩,⟨(R u90 Z1533 90),Z5236,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2531 113),Z6260,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7035,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4801 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5416 u120 120),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2744 113),Z6515,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R Z7338 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3849,Z7626,(R u100 Z176 100)⟩,⟨(R u82 Z1107 82),(R Z4989 u12 12),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2172,Z5891,Z2172,Z2172⟩,⟨(R u63 Z3031 63),Z6706,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4208,Z7729,(R u65 Z452 65)⟩,⟨Z1343,(R Z5134 u112 112),Z1343,Z1343⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨Z3198,(R Z6920 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z682,(R Z4721 u120 120),Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5293 u42 42),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6316,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3353,Z7106,Z3353,Z3353⟩⟩,⟨⟨Z938,(R (R Z4856 u72 72) u120 120),Z938,Z938⟩,⟨Z1871,(R Z5604 u112 112),Z1871,Z1871⟩,⟨Z2797,Z6554,Z2797,Z2797⟩,⟨Z3665,Z7391,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7443,(R u65 Z24 65)⟩,⟨(R u24 Z976 24),(R Z4910 u12 12),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1960 102),(R (R Z5735 u42 42) u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2914 49),Z6590,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z249,(R Z3962 u120 120),(R Z7651 u92 92),Z249⟩,⟨(R u24 Z1183 24),(R (R (R Z5038 u12 12) u42 42) u112 112),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2210,Z5988,Z2210,Z2210⟩,⟨Z3088,Z6774,Z3088,Z3088⟩⟩,⟨⟨(R u90 Z504 90),(R Z4300 u112 112),Z7811,(R u90 Z504 90)⟩,⟨Z1470,(R Z5180 u120 120),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6977 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z718,(R Z4753 u72 72),Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5352,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6444,Z2645,Z2645⟩,⟨Z3465,Z7132,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,Z7486,(R u65 Z66 65)⟩,⟨Z1027,(R Z4932 u12 12),Z1027,Z1027⟩,⟨Z2095,(R (R Z5828 u103 103) u112 112),Z2095,Z2095⟩,⟨Z2965,Z6623,Z2965,Z2965⟩⟩,⟨⟨Z300,(R Z4044 u72 72),(R Z7684 u92 92),Z300⟩,⟨(R u24 Z1199 24),(R (R Z5054 u12 12) u120 120),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6020,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3124,(R Z6823 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z562,(R Z4488 u42 42),Z7852,Z562⟩,⟨Z1510,(R Z5204 u112 112),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6163,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z6999,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4783 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),(R Z5398 u42 42),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,(R Z6486 u92 92),Z2700,Z2700⟩,⟨Z3561,Z7171,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,Z7593,(R u65 Z128 65)⟩,⟨(R Z1075 u81 81),(R Z4951 u12 12),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2131,(R (R Z5851 u42 42) u120 120),Z2131,Z2131⟩,⟨Z3005,Z6683,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z415 1),(R Z4120 u12 12),Z7709,(R u1 Z415 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5076,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2305,Z6057,Z2305,Z2305⟩,⟨Z3177,Z6859,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),(R Z4672 u42 42),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1539 90),Z5247,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2537 113),Z6280,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,Z7063,Z3317,Z3317⟩⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R (R Z4809 u72 72) u112 112),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u100 Z1854 100),(R Z5457 u42 42),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2755,Z6524,Z2755,Z2755⟩,⟨Z3633,Z7348,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3863,Z7631,(R u100 Z183 100)⟩,⟨(R u82 Z1119 82),(R Z4997 u12 12),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2176,Z5942,Z2176,Z2176⟩,⟨(R u127 Z3049 127),Z6712,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4228 u42 42),Z7736,(R (R Z481 u12 12) u42 42)⟩,⟨Z1364,(R Z5141 u42 42),Z1364,Z1364⟩,⟨Z2358,Z6088,Z2358,Z2358⟩,⟨Z3208,(R Z6934 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z690,(R (R Z4733 u12 12) u72 72),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5300 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6336,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3372,(R Z7110 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z948,(R (R Z4883 u42 42) u72 72),Z948,Z948⟩,⟨(R Z1893 u38 38),Z5645,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,Z6559,Z2806,Z2806⟩,⟨Z3684,Z7418,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3701,(R Z7426 u92 92),(R u1 Z6 1)⟩,⟨Z960,(R (R Z4888 u42 42) u72 72),Z960,Z960⟩,⟨(R u102 Z1907 102),Z5661,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2824 63),Z6566,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3875,(R Z7639 u92 92),(R u1 Z201 1)⟩,⟨(R u24 Z1130 24),(R Z5007 u12 12),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2181,Z5959,Z2181,Z2181⟩,⟨(R u127 Z3061 127),Z6727,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z486,(R Z4244 u120 120),Z7763,Z486⟩,⟨Z1393,Z5146,Z1393,Z1393⟩,⟨(R u102 Z2379 102),Z6095,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3217,Z6942,Z3217,Z3217⟩⟩,⟨⟨Z697,(R (R Z4739 u12 12) u72 72),Z697,Z697⟩,⟨Z1648,Z5312,Z1648,Z1648⟩,⟨(R u49 Z2606 49),(R Z6404 u92 92),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3380,(R Z7116 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3746,Z7450,(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z987 24),(R (R Z4917 u12 12) u112 112),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5746,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2930 49),Z6596,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3988 u72 72),(R Z7662 u92 92),(R Z270 u38 38)⟩,⟨(R u24 Z1188 24),(R (R Z5043 u12 12) u112 112),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2230,Z5996,Z2230,Z2230⟩,⟨Z3099,Z6791,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z530 15),Z4312,Z7835,(R u15 Z530 15)⟩,⟨Z1494,(R Z5190 u120 120),Z1494,Z1494⟩,⟨Z2470,Z6140,Z2470,Z2470⟩,⟨(R u127 Z3251 127),Z6982,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z723,(R Z4767 u72 72),Z723,Z723⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5362,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2669,(R Z6455 u92 92),Z2669,Z2669⟩,⟨Z3505,Z7147,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7575 u92 92),(R u1 Z91 1)⟩,⟨Z1053,(R Z4937 u12 12),Z1053,Z1053⟩,⟨(R Z2108 u42 42),(R (R Z5839 u42 42) u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6660,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4064 u12 12),Z7689,(R u15 Z315 15)⟩,⟨(R Z1259 u26 26),Z5061,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u100 Z2276 100),Z6027,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3140 63),(R Z6828 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z606,(R (R Z4624 u42 42) u103 103),Z606,Z606⟩,⟨(R Z1526 u26 26),Z5211,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2522 49),Z6242,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3268 63),Z7027,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4791 u72 72) u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1800 100),(R Z5405 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2719 49),Z6495,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3587,(R Z7320 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3830,Z7607,(R Z162 u12 12)⟩,⟨Z1084,(R Z4964 u12 12),Z1084,Z1084⟩,⟨Z2165,(R Z5867 u120 120),Z2165,Z2165⟩,⟨(R u90 Z3010 90),Z6695,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,Z7722,(R u65 Z434 65)⟩,⟨(R u90 Z1324 90),(R Z5084 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2319,Z6064,Z2319,Z2319⟩,⟨Z3188,Z6883,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z657 79),(R Z4696 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1544 90),(R Z5261 u42 42),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2544 49),Z6290,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z7072,Z3324,Z3324⟩⟩,⟨⟨(R u90 (R u82 Z904 82) 90),(R (R Z4834 u72 72) u112 112),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u100 Z1859 100),(R Z5500 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2776 u38 38),Z6536,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3642,Z7359,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R Z7432 u92 92),(R u1 Z10 1)⟩,⟨(R Z964 u81 81),(R (R Z4899 u72 72) u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5701,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2860,Z6571,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R Z7643 u92 92),(R u65 Z226 65)⟩,⟨Z1168,(R Z5011 u12 12),Z1168,Z1168⟩,⟨Z2186,Z5970,Z2186,Z2186⟩,⟨Z3071,Z6735,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z495 90),Z4264,Z7767,(R u90 Z495 90)⟩,⟨Z1412,(R Z5170 u103 103),Z1412,Z1412⟩,⟨(R u102 Z2391 102),Z6106,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3223,Z6960,Z3223,Z3223⟩⟩,⟨⟨Z708,(R (R Z4746 u12 12) u72 72),Z708,Z708⟩,⟨(R Z1656 u88 88),(R Z5323 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2623 113),Z6416,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,Z7120,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,Z7467,(R u1 Z39 1)⟩,⟨(R u82 Z999 82),(R Z4921 u12 12),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1969 102),(R Z5751 u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2943 113),Z6611,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z281,(R Z4008 u72 72),(R Z7675 u92 92),Z281⟩,⟨(R u24 Z1192 24),(R (R Z5047 u12 12) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2238,Z6008,Z2238,Z2238⟩,⟨Z3111,Z6814,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z544 79),Z4348,Z7844,(R u79 Z544 79)⟩,⟨Z1499,Z5195,Z1499,Z1499⟩,⟨(R Z2478 u40 40),Z6152,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),Z6987,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4772 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5368,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2673 u36 36),(R Z6472 u92 92),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3524,Z7163,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,Z7582,(R u1 Z104 1)⟩,⟨Z1064,(R (R Z4944 u12 12) u103 103),Z1064,Z1064⟩,⟨Z2113,(R (R Z5843 u42 42) u112 112),Z2113,Z2113⟩,⟨Z2994,Z6672,Z2994,Z2994⟩⟩,⟨⟨Z354,(R (R Z4093 u12 12) u42 42),Z7694,Z354⟩,⟨(R u90 Z1265 90),Z5068,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u100 Z2283 100),Z6038,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u127 Z3154 127),Z6834,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4652 u42 42),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1530,Z5220,Z1530,Z1530⟩,⟨(R u113 Z2527 113),Z6250,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z7031,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4796 u72 72) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1846 100),(R Z5413 u112 112),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2732 113),Z6504,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3604,(R Z7333 u92 92),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3845,Z7623,(R (R Z166 u12 12) u36 36)⟩,⟨(R u24 Z1091 24),(R Z4986 u12 12),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2169,(R Z5872 u120 120),Z2169,Z2169⟩,⟨(R u63 Z3023 63),Z6702,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,Z7726,(R u65 Z447 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5091,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2343,Z6070,Z2343,Z2343⟩,⟨Z3195,Z6896,Z3195,Z3195⟩⟩,⟨⟨Z669,(R (R Z4712 u112 112) u120 120),Z669,Z669⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨(R u113 Z2568 113),Z6311,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3328,Z7081,Z3328,Z3328⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z4848 u72 72),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5507 u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u102 Z2787 102),Z6548,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3651,Z7388,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z7440,(R u65 Z20 65)⟩,⟨(R Z969 u81 81),(R Z4904 u12 12),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1957 102),(R Z5732 u42 42),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u24 Z2877 24),Z6584,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R Z7648 u92 92),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R (R Z5034 u12 12) u103 103),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2191,(R Z5982 u92 92),Z2191,Z2191⟩,⟨Z3085,Z6747,Z3085,Z3085⟩⟩,⟨⟨(R u90 Z499 90),(R Z4288 u42 42),Z7796,(R u90 Z499 90)⟩,⟨Z1452,(R (R Z5175 u42 42) u120 120),Z1452,Z1452⟩,⟨(R Z2397 u112 112),(R Z6124 u92 92),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3227,(R Z6971 u92 92),Z3227,Z3227⟩⟩,⟨⟨Z715,(R (R Z4750 u12 12) u72 72),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5341,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6436,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z7125,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,Z7480,(R u65 Z62 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4926 u12 12),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2001 u40 40),(R (R Z5821 u42 42) u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),Z6618,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4032 u72 72),(R Z7681 u92 92),(R u102 Z291 102)⟩,⟨(R u24 Z1196 24),(R (R (R Z5051 u12 12) u112 112) u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2248,Z6016,Z2248,Z2248⟩,⟨(R Z3121 u92 92),(R Z6819 u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z555 79),Z4368,Z7848,(R u79 Z555 79)⟩,⟨Z1504,(R Z5201 u42 42),Z1504,Z1504⟩,⟨(R u49 Z2511 49),Z6158,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z6991,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4780 u72 72) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,Z5372,Z1783,Z1783⟩,⟨(R u100 Z2687 100),(R Z6482 u92 92),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3557,Z7167,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,Z7586,(R u65 Z118 65)⟩,⟨(R Z1071 u81 81),(R (R Z4948 u12 12) u112 112),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2121,(R (R (R Z5847 u42 42) u112 112) u120 120),Z2121,Z2121⟩,⟨Z3002,Z6679,Z3002,Z3002⟩⟩,⟨⟨Z406,(R (R Z4108 u12 12) u112 112),Z7702,Z406⟩,⟨Z1277,Z5072,Z1277,Z1277⟩,⟨Z2295,Z6052,Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z6838,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4664 u42 42) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,(R Z5243 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6264,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),Z7036,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z785 79),(R Z4802 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5417,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2745 113),Z6516,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7340 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3854,Z7627,(R u100 Z177 100)⟩,⟨(R u82 Z1108 82),(R Z4990 u12 12),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2173,Z5918,Z2173,Z2173⟩,⟨(R u63 Z3036 63),Z6707,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,Z4209,Z7730,Z455⟩,⟨Z1344,(R Z5135 u120 120),Z1344,Z1344⟩,⟨Z2348,Z6083,Z2348,Z2348⟩,⟨Z3200,Z6921,Z3200,Z3200⟩⟩,⟨⟨Z686,(R Z4724 u120 120),Z686,Z686⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5294 u42 42) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z6320,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3355,(R Z7107 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z939,(R Z4857 u72 72),Z939,Z939⟩,⟨Z1885,(R Z5605 u120 120),Z1885,Z1885⟩,⟨(R u102 Z2798 102),Z6555,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3666,Z7395,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7444,(R u65 Z25 65)⟩,⟨(R u24 Z977 24),(R (R Z4913 u12 12) u103 103),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5736 u42 42),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2917 49),Z6591,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z258,(R (R Z3976 u12 12) u72 72),(R Z7655 u92 92),Z258⟩,⟨(R u24 Z1184 24),(R (R (R Z5039 u12 12) u42 42) u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2212,Z5990,Z2212,Z2212⟩,⟨Z3091,Z6776,Z3091,Z3091⟩⟩,⟨⟨(R u90 Z505 90),(R Z4301 u120 120),Z7814,(R u90 Z505 90)⟩,⟨Z1471,Z5182,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6978 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z719,(R Z4756 u72 72),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5356 u42 42),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6446,Z2647,Z2647⟩,⟨Z3467,Z7133,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3771,Z7487,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1046,(R (R Z4933 u12 12) u112 112),Z1046,Z1046⟩,⟨Z2096,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2096,Z2096⟩,⟨Z2966,Z6624,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z302 15),(R Z4048 u72 72),(R Z7685 u92 92),(R u15 Z302 15)⟩,⟨(R u24 Z1200 24),(R (R Z5055 u12 12) u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6022,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3127 63),(R Z6824 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z593,Z4492,Z593,Z593⟩,⟨Z1514,(R Z5205 u120 120),Z1514,Z1514⟩,⟨(R u49 Z2518 49),Z6164,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z7000,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),(R Z4784 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),(R (R Z5399 u42 42) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),(R Z6487 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,Z7172,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,Z7594,(R u65 Z129 65)⟩,⟨Z1076,(R Z4955 u12 12),Z1076,Z1076⟩,⟨Z2133,(R Z5852 u42 42),Z2133,Z2133⟩,⟨(R u90 Z3006 90),Z6684,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z421 1),Z4124,Z7711,(R u1 Z421 1)⟩,⟨(R u90 Z1320 90),Z5077,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2312,Z6059,Z2312,Z2312⟩,⟨Z3182,Z6870,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),Z4676,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1540,Z5252,Z1540,Z1540⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6282,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3318,Z7065,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4810 u72 72) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5461 u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2764,Z6528,Z2764,Z2764⟩,⟨Z3635,Z7349,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3866,Z7632,(R u100 Z187 100)⟩,⟨(R u82 Z1120 82),(R (R Z4999 u12 12) u120 120),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2177,Z5954,Z2177,Z2177⟩,⟨(R u127 Z3050 127),Z6713,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z4232,Z7754,(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R Z1388 u92 92),Z5142,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2364,Z6090,Z2364,Z2364⟩,⟨Z3210,Z6935,Z3210,Z3210⟩⟩,⟨⟨Z691,(R (R Z4734 u12 12) u72 72),Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5307 u112 112) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6338,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3373,(R Z7112 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z949,(R (R Z4884 u42 42) u72 72),Z949,Z949⟩,⟨(R Z1894 u38 38),(R Z5648 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2811 63),Z6560,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3686,Z7421,Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31376 ok31376)
