import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s17958 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1117002666804314140) (lf 90119) (lf 90119)) (node (lf 1531963) (lf 129757338238996) (lf 1531963) (lf 1531963)) (node (lf 68727597867109) (lf 103361878196284) (lf 68727597867109) (lf 68727597867109)) (lf 117660831105068)) (node (node (lf 5301723147) (lf 131949717749804) (lf 5301723147) (lf 5301723147)) (node (lf 98531217785703672605851654) (lf 6980100178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8658034801) (lf 837748699420655632)) (node (node (lf 778273) (lf 1080963973643976758) (lf 778273) (lf 778273)) (node (lf 12470512453668972421186) (lf 108859436351496) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3424567) (lf 927820694115958800)) (node (node (lf 1433647) (lf 131948912312410) (lf 1433647) (lf 1433647)) (node (lf 66528037642341) (lf 7785185300) (lf 66528037642341) (lf 66528037642341)) (lf 3441009) (lf 8855301930079440338968))) (node (node (node (lf 4630585349) (lf 95663954444332) (lf 4630585349) (lf 4630585349)) (node (lf 68723839311931) (lf 14966226982) (lf 68723839311931) (lf 68723839311931)) (lf 16577650871) (lf 107214598307894)) (node (node (lf 1812111379) (lf 95665833902126) (lf 1812111379) (lf 1812111379)) (node (lf 40136939708425) (lf 76969572139016) (lf 40136939708425) (lf 40136939708425)) (lf 3350935) (lf 927820693310373904)) (node (node (lf 1826967) (lf 1080966172667281466) (lf 1826967) (lf 1826967)) (node (lf 14430052505) (lf 765688906225369100) (lf 14430052505) (lf 14430052505)) (lf 3195205) (lf 1080943083728535568)) (node (node (lf 92484965266054652776169490) (lf 105014769303560) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15906726059) (lf 7785087014) (lf 15906726059) (lf 15906726059)) (lf 3375485) (lf 1116976278525394968))) (node (node (node (lf 9740205138888510980100) (lf 864793387331960876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105565801365684) (lf 12818350136) (lf 105565801365684) (lf 105565801365684)) (lf 68727732084845) (lf 109964250021960)) (node (node (lf 10268893319) (lf 900818889842688052) (lf 10268893319) (lf 10268893319)) (node (lf 1053955576127045770) (lf 7784792072) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3490073) (lf 810727103804112912)) (node (node (lf 105563922038928) (lf 1116998268757950528) (lf 105563922038928) (lf 105563922038928)) (node (lf 1585337444088922144) (lf 1062926485121695756) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3277139) (lf 83569326522392)) (node (node (lf 33538930286643) (lf 129755190755336) (lf 33538930286643) (lf 33538930286643)) (node (lf 7584211051) (lf 8707709972986590625834) (lf 7584211051) (lf 7584211051)) (lf 107212047745040) (lf 136347495268380))) (node (node (node (lf 13624369291) (lf 1080973869248479276) (lf 13624369291) (lf 13624369291)) (node (lf 12953559201) (lf 122608163913788) (lf 12953559201) (lf 12953559201)) (lf 2105591) (lf 684626311150501904)) (node (node (lf 10738671766) (lf 7896071254737473241142) (lf 10738671766) (lf 10738671766)) (node (lf 1071978770998050958) (lf 103358120001544) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3309863) (lf 8855274904083629555728)) (node (node (lf 90068884478223274941366282) (lf 1117002666804461640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1876069) (lf 846774590507466772) (lf 1876069) (lf 1876069)) (lf 3514795) (lf 6863008534118911098904)) (node (node (lf 93696104730989123407855638) (lf 105012756545548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62129856946281) (lf 97864320352306) (lf 62129856946281) (lf 62129856946281)) (lf 107212584992792) (lf 100063880069148)))) (node (node (node (node (lf 1138821) (lf 113258019799068) (lf 1138821) (lf 1138821)) (node (lf 103916399648939) (lf 105015306240038) (lf 103916399648939) (lf 103916399648939)) (node (lf 8121147479) (lf 108858631045188) (lf 8121147479) (lf 8121147479)) (lf 131954482479148)) (node (node (lf 11745222795) (lf 9150404811357684154414) (lf 11745222795) (lf 11745222795)) (node (lf 127008023060679) (lf 12818743378) (lf 127008023060679) (lf 127008023060679)) (lf 8657969217) (lf 963849490866077712)) (node (node (lf 516111) (lf 100063880413238) (lf 516111) (lf 516111)) (node (lf 65426781003847) (lf 129750157590536) (lf 65426781003847) (lf 65426781003847)) (lf 3440955) (lf 927820696397660176)) (node (node (lf 1071961176664260750) (lf 136347764326490) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13282160193960349040712) (lf 7785480212) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178869) (lf 900803494800850968))) (node (node (node (lf 1155205) (lf 963869282075574316) (lf 1155205) (lf 1155205)) (node (lf 68723570860061) (lf 93464864260138) (lf 68723570860061) (lf 68723570860061)) (lf 113643749955258445950943288) (lf 107214866694202)) (node (node (lf 12013756563) (lf 7379517383576880857140) (lf 12013756563) (lf 12013756563)) (node (lf 7047028805) (lf 76971316969480) (lf 7047028805) (lf 7047028805)) (lf 3260681) (lf 1080943082922672144)) (node (node (lf 2214830097) (lf 900825484630753344) (lf 2214830097) (lf 2214830097)) (node (lf 16711753881) (lf 8707664920497642422284) (lf 16711753881) (lf 16711753881)) (lf 3342661) (lf 837753097467166744)) (node (node (lf 100617462112403) (lf 14965735432) (lf 100617462112403) (lf 100617462112403)) (node (lf 15772246187) (lf 103361878130726) (lf 15772246187) (lf 15772246187)) (lf 3473789) (lf 83571205996568))) (node (node (node (lf 2885787659) (lf 1116994970222805036) (lf 2885787659) (lf 2885787659)) (node (lf 532543) (lf 14965948472) (lf 532543) (lf 532543)) (lf 14020102025499227619388) (lf 117660831137878)) (node (node (lf 14429642899) (lf 1080962874132348980) (lf 14429642899) (lf 14429642899)) (node (lf 1941645) (lf 93462246801416) (lf 1941645) (lf 1941645)) (lf 3440925) (lf 810727106085814288)) (node (node (lf 1482885) (lf 105561438552128) (lf 1482885) (lf 1482885)) (node (lf 106994141370981130044981282) (lf 1062926485658894348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599) (lf 6715398552731947221016)) (node (node (lf 64325524299827) (lf 14966226952) (lf 64325524299827) (lf 64325524299827)) (node (lf 7449960495) (lf 1062942977796407338) (lf 7449960495) (lf 7449960495)) (lf 900827137522073616) (lf 864790088797028380))) (node (node (node (lf 24740957888523) (lf 1080977167783411756) (lf 24740957888523) (lf 24740957888523)) (node (lf 565315) (lf 6376013892) (lf 565315) (lf 565315)) (lf 2056439) (lf 7379382255796850196496)) (node (node (lf 6107127819) (lf 9150449851752004452406) (lf 6107127819) (lf 6107127819)) (node (lf 7583948873) (lf 7785086984) (lf 7583948873) (lf 7583948873)) (lf 3391789) (lf 7600923328666862616592)) (node (node (lf 128655344124075) (lf 9150666034429723279432) (lf 128655344124075) (lf 128655344124075)) (node (lf 7852630117) (lf 103358120001556) (lf 7852630117) (lf 7852630117)) (lf 3178857) (lf 819738701105381400)) (node (node (lf 1107989974220161174) (lf 12818104340) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 13577380161132323242088) (lf 103361878130744) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 107214597963804) (lf 1080966172666970140)))) (node (node (node (node (lf 1204359) (lf 131948912263196) (lf 1204359) (lf 1204359)) (node (lf 7010609527555859234970) (lf 6375899174) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16712130803) (lf 7785480260) (lf 16712130803) (lf 16712130803)) (lf 107214061436974)) (node (node (lf 13892968591) (lf 9150449847353957941294) (lf 13892968591) (lf 13892968591)) (node (lf 8486466157489772093634) (lf 12818743400) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 17248952513) (lf 1116971880478375952)) (node (node (lf 1319055) (lf 864793389479493690) (lf 1319055) (lf 1319055)) (node (lf 103367511432038389123694614) (lf 76970377510924) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3375425) (lf 79171280388112)) (node (node (lf 12953444497) (lf 1117024657305698416) (lf 12953444497) (lf 12953444497)) (node (lf 7449976939) (lf 97860293378086) (lf 7449976939) (lf 7449976939)) (lf 3252619) (lf 927825092565123096))) (node (node (node (lf 4764803079) (lf 864791188308672556) (lf 4764803079) (lf 4764803079)) (node (lf 35738221912093) (lf 105015306289202) (lf 35738221912093) (lf 35738221912093)) (lf 2056315) (lf 107215269396544)) (node (node (lf 29139004497941) (lf 7379562419573154644020) (lf 29139004497941) (lf 29139004497941)) (node (lf 1646790) (lf 93461307097096) (lf 1646790) (lf 1646790)) (lf 3244301) (lf 783705506039840784)) (node (node (lf 4362346521) (lf 900825486912454720) (lf 4362346521) (lf 4362346521)) (node (lf 12765696389844702937114) (lf 1062926485121597452) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162443) (lf 1116976278524887064)) (node (node (lf 102816619585683) (lf 6375899144) (lf 102816619585683) (lf 102816619585683)) (node (lf 68727060930605) (lf 801734195918815274) (lf 68727060930605) (lf 68727060930605)) (lf 3383707) (lf 98959536521244))) (node (node (node (lf 5033517067) (lf 963875879145439276) (lf 5033517067) (lf 5033517067)) (node (lf 1581247) (lf 129757338239032) (lf 1581247) (lf 1581247)) (lf 1056891) (lf 136352529055834)) (node (node (lf 7896026202252887867526) (lf 9150666023434607001652) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7449731143) (lf 93465468026888) (lf 7449731143) (lf 7449731143)) (lf 3359007) (lf 819734303461523472)) (node (node (lf 56628540203047) (lf 927851480441536584) (lf 56628540203047) (lf 56628540203047)) (node (lf 1876163) (lf 6979633172) (lf 1876163) (lf 1876163)) (lf 3391835) (lf 9150368770466037219352)) (node (node (lf 64325255864341) (lf 105012756004876) (lf 64325255864341) (lf 64325255864341)) (node (lf 16175194347) (lf 97863514652722) (lf 16175194347) (lf 16175194347)) (lf 79173158985744) (lf 1116991671687872540))) (node (node (node (lf 9887652997285959254020) (lf 117656066375724) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1630403) (lf 129755190755396) (lf 1630403) (lf 1630403)) (lf 2023615) (lf 684626314640162832)) (node (node (lf 102264984453258) (lf 8855337975369133785142) (lf 102264984453258) (lf 102264984453258)) (node (lf 7583948817) (lf 103361878130696) (lf 7583948817) (lf 7583948817)) (lf 3359023) (lf 9150449830861283524624)) (node (node (lf 33538124898317) (lf 1080977167783559246) (lf 33538124898317) (lf 33538124898317)) (node (lf 1892455) (lf 129749620293652) (lf 1892455) (lf 1892455)) (lf 3309929) (lf 819738703387082776)) (node (node (lf 66524279136309) (lf 14965735444) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852679251) (lf 7785185336) (lf 7852679251) (lf 7852679251)) (lf 8321785884) (lf 927847081589604380)))) (node (node (node (node (lf 1597587) (lf 1117024657037197340) (lf 1597587) (lf 1597587)) (node (lf 9224227823600260169882) (lf 14966128678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577880279) (lf 129750157590632) (lf 16577880279) (lf 16577880279)) (lf 878307492667850806)) (node (node (lf 2214731785) (lf 900815591307804718) (lf 2214731785) (lf 2214731785)) (node (lf 8486466157489704943750) (lf 76967156219912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3195139) (lf 819734300642869264)) (node (node (lf 1269903) (lf 900822186498523194) (lf 1269903) (lf 1269903)) (node (lf 1761481) (lf 76969572352012) (lf 1761481) (lf 1761481)) (lf 3506497) (lf 1080943082923098128)) (node (node (lf 1974417) (lf 12817956872) (lf 1974417) (lf 1974417)) (node (lf 7181262891) (lf 4563861542) (lf 7181262891) (lf 7181262891)) (lf 3506553) (lf 8855401009271242670104))) (node (node (node (lf 108861718642823) (lf 100062001020972) (lf 108861718642823) (lf 108861718642823)) (node (lf 68723570810925) (lf 1062954527366152242) (lf 68723570810925) (lf 68723570810925)) (lf 8255135803) (lf 927851487487967304)) (node (node (lf 3691192343) (lf 864790092823658548) (lf 3691192343) (lf 3691192343)) (node (lf 12175328513094792527882) (lf 4563566600) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3293461) (lf 6862999522521609830416)) (node (node (lf 6510092321) (lf 927847084676726848) (lf 6510092321) (lf 6510092321)) (node (lf 778327) (lf 8707709956493916209164) (lf 778327) (lf 778327)) (lf 3244369) (lf 864774695634173976)) (node (node (lf 1089973376620331187) (lf 14965948424) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16175177963) (lf 1062942977796014122) (lf 16175177963) (lf 16175177963)) (lf 3539327) (lf 113254932512796))) (node (node (node (lf 13624254603) (lf 1116998268757737516) (lf 13624254603) (lf 13624254603)) (node (lf 1581121) (lf 105015977476156) (lf 1581121) (lf 1581121)) (lf 974959) (lf 8322285635)) (node (node (lf 31338296188949) (lf 8855274924974350483510) (lf 31338296188949) (lf 31338296188949)) (node (lf 61028197556239) (lf 97861098684424) (lf 61028197556239) (lf 61028197556239)) (lf 3490079) (lf 7379535378184181071888)) (node (node (lf 32438747504683) (lf 927851482723237960) (lf 32438747504683) (lf 32438747504683)) (node (lf 1990891) (lf 93462246801428) (lf 1990891) (lf 1990891)) (lf 3408225) (lf 7379508360984463310872)) (node (node (lf 1499191) (lf 105012756250636) (lf 1499191) (lf 1499191)) (node (lf 16040911055) (lf 97863514751026) (lf 16040911055) (lf 16040911055)) (lf 107212584615960) (lf 963870381587218460))) (node (node (node (lf 1171471) (lf 131948912312364) (lf 1171471) (lf 1171471)) (node (lf 11953940559313576148996) (lf 14966227012) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8658067577) (lf 79167790219280)) (node (node (lf 10478020867438799962132) (lf 8855364996966898057270) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 7584096273) (lf 129749620391944) (lf 7584096273) (lf 7584096273)) (lf 3277107) (lf 900799096754339856)) (node (node (lf 1351112876580225036) (lf 1080977168588996686) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 7449927751) (lf 103361878130708) (lf 7449927751) (lf 7449927751)) (lf 3244397) (lf 7379562404179991855128)) (node (node (lf 35737953542169) (lf 12818464788) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577880243) (lf 129750157590584) (lf 16577880243) (lf 16577880243)) (lf 105557411594275) (lf 105561438289948))))) (node (node (node (node (node (lf 155655) (lf 109959484866588) (lf 155655) (lf 155655)) (node (lf 33539064487979) (lf 12818743316) (lf 33539064487979) (lf 33539064487979)) (node (lf 68727597867061) (lf 1062952873401057340) (lf 68727597867061) (lf 68727597867061)) (lf 13086965804)) (node (node (lf 5301723143) (lf 136347764326444) (lf 5301723143) (lf 5301723143)) (node (lf 118211393167559) (lf 14966128722) (lf 118211393167559) (lf 118211393167559)) (lf 8658034785) (lf 864770297587531792)) (node (node (lf 221207) (lf 100063880364086) (lf 221207) (lf 221207)) (node (lf 12470512451469747699730) (lf 6979993608) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3522871) (lf 927820694518611984)) (node (node (lf 61026049777679) (lf 136347495694426) (lf 61026049777679) (lf 61026049777679)) (node (lf 66528037642313) (lf 108858631045140) (lf 66528037642313) (lf 66528037642313)) (lf 3457393) (lf 9150449835259330035736))) (node (node (node (lf 1409392645) (lf 1080959575597105196) (lf 1409392645) (lf 1409392645)) (node (lf 33539064504349) (lf 105014769418282) (lf 33539064504349) (lf 33539064504349)) (lf 9150697582724241866934) (lf 1080971125167358006)) (node (node (lf 3422724115) (lf 9150666020136072118318) (lf 3422724115) (lf 3422724115)) (node (lf 7047028807) (lf 846753699786227720) (lf 7047028807) (lf 7047028807)) (lf 3178761) (lf 963849490866208784)) (node (node (lf 1564815) (lf 102262903668794) (lf 1564815) (lf 1564815)) (node (lf 2040009) (lf 765688907030675468) (lf 2040009) (lf 2040009)) (lf 3227973) (lf 1116971880747565072)) (node (node (lf 92487031301390908245950482) (lf 105015306240008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040943819) (lf 103358656905254) (lf 16040943819) (lf 16040943819)) (lf 3391869) (lf 83571205947416))) (node (node (node (lf 9740205143286557491204) (lf 900822184887795756) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12886450362) (lf 14965833784) (lf 12886450362) (lf 12886450362)) (lf 70926889558125) (lf 113262784675918)) (node (node (lf 12282175639) (lf 927840485727911988) (lf 12282175639) (lf 12282175639)) (node (lf 1941707) (lf 3758407688) (lf 1941707) (lf 1941707)) (lf 3522841) (lf 810727104206766096)) (node (node (lf 319523) (lf 105561438502976) (lf 319523) (lf 319523)) (node (lf 843877) (lf 891789699013197836) (lf 843877) (lf 843877)) (lf 3293523) (lf 1080947480969183256)) (node (node (lf 31339638579221) (lf 129757338238984) (lf 31339638579221) (lf 31339638579221)) (node (lf 7584211047) (lf 891806189405896746) (lf 7584211047) (lf 7584211047)) (lf 810727101253836816) (lf 8321859612))) (node (node (node (lf 13624500363) (lf 1117002666804314156) (lf 13624500363) (lf 13624500363)) (node (lf 17248559293) (lf 111063492804676) (lf 17248559293) (lf 17248559293)) (lf 2105583) (lf 6641512492847125954576)) (node (node (lf 1269787) (lf 864791190053584950) (lf 1269787) (lf 1269787)) (node (lf 1071978770998018190) (lf 4563861512) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3326247) (lf 9150422809263519252496)) (node (node (lf 90068884532266470469812234) (lf 1080973869248675912) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315726437) (lf 97861098684436) (lf 7315726437) (lf 7315726437)) (lf 3539297) (lf 7084369463003828371480)) (node (node (lf 93696104730989123407757334) (lf 122604942589964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7584211053) (lf 103358656905272) (lf 7584211053) (lf 7584211053)) (lf 107212585041944) (lf 864793387331960860)))) (node (node (node (node (lf 1204357) (lf 117654187327516) (lf 1204357) (lf 1204357)) (node (lf 103916399648923) (lf 12818251814) (lf 103916399648923) (lf 103916399648923)) (node (lf 8121147447) (lf 1062958370958917700) (lf 8121147447) (lf 8121147447)) (lf 136352529055788)) (node (node (lf 13892706443) (lf 819750798014988334) (lf 13892706443) (lf 13892706443)) (node (lf 127008023109831) (lf 14966227026) (lf 127008023109831) (lf 127008023109831)) (lf 8657838145) (lf 79170877227024)) (node (node (lf 86441664369572614215221262) (lf 9150666024534118629430) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834326425623) (lf 76968364245004) (lf 47834326425623) (lf 47834326425623)) (lf 3506491) (lf 963849491537641488)) (node (node (lf 1581231) (lf 1117024657037197408) (lf 1581231) (lf 1581231)) (node (lf 13282196222757368004680) (lf 93462246801446) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195253) (lf 8855337958876459368472))) (node (node (node (lf 1105927) (lf 98962489376812) (lf 1105927) (lf 1105927)) (node (lf 35738221977645) (lf 105014769631274) (lf 35738221977645) (lf 35738221977645)) (lf 13872528070710259515448) (lf 927848738507571264)) (node (node (lf 97866870866067) (lf 819754094670823476) (lf 97866870866067) (lf 97866870866067)) (node (lf 4899512329) (lf 76972793364488) (lf 4899512329) (lf 4899512329)) (lf 3293449) (lf 1116971880478507024)) (node (node (lf 4362346525) (lf 900825485033406528) (lf 4362346525) (lf 4362346525)) (node (lf 136353804779672) (lf 846753699786588172) (lf 136353804779672) (lf 136353804779672)) (lf 3162439) (lf 864774695634042904)) (node (node (lf 133602945179827) (lf 105015977410568) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224444023324234301610) (lf 6979878950) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506557) (lf 9150666008041444212760))) (node (node (node (lf 5033271307) (lf 102262903357484) (lf 5033271307) (lf 5033271307)) (node (lf 516155) (lf 12818645048) (lf 516155) (lf 516155)) (lf 14020102025499227553852) (lf 117660831187030)) (node (node (lf 12282159239) (lf 1080962874132398132) (lf 12282159239) (lf 12282159239)) (node (lf 15839346828) (lf 846770192460890120) (lf 15839346828) (lf 15839346828)) (lf 3473693) (lf 7084369458605781860368)) (node (node (lf 1876149) (lf 9150666030031676768320) (lf 1876149) (lf 1876149)) (node (lf 1892581) (lf 97859890626580) (lf 1892581) (lf 1892581)) (lf 3490135) (lf 7084333434206809341976)) (node (node (lf 64324987412501) (lf 105012755857420) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449927727) (lf 93466273841194) (lf 7449927727) (lf 7449927727)) (lf 79171279937552) (lf 900818886352863260))) (node (node (node (lf 24740957921293) (lf 1117005965339246636) (lf 24740957921293) (lf 24740957921293)) (node (lf 581699) (lf 12818645060) (lf 581699) (lf 581699)) (lf 2056431) (lf 7600743184681767469072)) (node (node (lf 6107389979) (lf 864791192335286326) (lf 6107389979) (lf 6107389979)) (node (lf 5302198289) (lf 103358656905224) (lf 5302198289) (lf 5302198289)) (lf 3440941) (lf 7896071233846752313360)) (node (node (lf 128654538793098) (lf 1080973870054113352) (lf 128654538793098) (lf 128654538793098)) (node (lf 7315693637) (lf 4563861524) (lf 7315693637) (lf 7315693637)) (lf 3211625) (lf 819738701508034584)) (node (node (lf 135252682399894) (lf 14965587988) (lf 135252682399894) (lf 135252682399894)) (node (lf 16175194349) (lf 108856349327416) (lf 16175194349) (lf 16175194349)) (lf 107215269134364) (lf 1116994970222805020)))) (node (node (node (node (lf 1597575) (lf 131948912312348) (lf 1597575) (lf 1597575)) (node (lf 9224227824150620029098) (lf 14965833766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16712130791) (lf 129750157590596) (lf 16712130791) (lf 16712130791)) (lf 1080959575597105187)) (node (node (lf 7600842263877932630150) (lf 864786794288775214) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7896134315035445444742) (lf 7785480287) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 141303889133760) (lf 79173158928400)) (node (node (lf 1564833) (lf 8855301948771138011194) (lf 1564833) (lf 1564833)) (node (lf 16577650887) (lf 76971317035020) (lf 16577650887) (lf 16577650887)) (lf 3408193) (lf 1080943082923048976)) (node (node (lf 16174669969) (lf 14966128703) (lf 16174669969) (lf 16174669969)) (node (lf 7315742795) (lf 1062947375842476070) (lf 7315742795) (lf 7315742795)) (lf 3375481) (lf 8855364980474223640600))) (node (node (node (lf 4765048839) (lf 900819985864507436) (lf 4765048839) (lf 4765048839)) (node (lf 68723839311917) (lf 122607492333618) (lf 68723839311917) (lf 68723839311917)) (lf 8389615707) (lf 1080971125838446656)) (node (node (lf 10182836929063844724740) (lf 864790090944610356) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1663051) (lf 97859890479112) (lf 1663051) (lf 1663051)) (lf 3326221) (lf 783705506442493968)) (node (node (lf 6509830169) (lf 927847082797678656) (lf 6509830169) (lf 6509830169)) (node (lf 1826911) (lf 76973599031308) (lf 1826911) (lf 1826911)) (lf 3260747) (lf 83571205439512)) (node (node (lf 133603213631667) (lf 14965833736) (lf 133603213631667) (lf 133603213631667)) (node (lf 68726792429613) (lf 846770192461004842) (lf 68726792429613) (lf 68726792429613)) (lf 3408255) (lf 100059182366748))) (node (node (node (lf 9597722763) (lf 105559156588588) (lf 9597722763) (lf 9597722763)) (node (lf 1564859) (lf 12818743352) (lf 1564859) (lf 1564859)) (lf 1056863) (lf 13087244378)) (node (node (lf 1253401) (lf 1080962874937835572) (lf 1253401) (lf 1253401)) (node (lf 5302181903) (lf 1062942977795899400) (lf 5302181903) (lf 5302181903)) (lf 3408159) (lf 8855256889685120040976)) (node (node (lf 10847144907794593103878) (lf 927851480844189768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1925351) (lf 129749620146196) (lf 1925351) (lf 1925351)) (lf 3490139) (lf 6715425574329711493144)) (node (node (lf 64325524299797) (lf 105012756152332) (lf 64325524299797) (lf 64325524299797)) (node (lf 16175194319) (lf 1062947375842525234) (lf 16175194319) (lf 16175194319)) (lf 79173159247888) (lf 98964368424988))) (node (node (node (lf 9731940491) (lf 6443188268) (lf 9731940491) (lf 9731940491)) (node (lf 1663171) (lf 129749620613188) (lf 1663171) (lf 1663171)) (lf 1958079) (lf 8855121781696298680336)) (node (node (lf 33537051025429) (lf 9150485880549023481910) (lf 33537051025429) (lf 33537051025429)) (node (lf 7584096329) (lf 108856349327368) (lf 7584096329) (lf 7584096329)) (lf 3408175) (lf 864770301614358544)) (node (node (lf 59927477723179) (lf 1117005965339394126) (lf 59927477723179) (lf 59927477723179)) (node (lf 7449944167) (lf 7785086996) (lf 7449944167) (lf 7449944167)) (lf 3342697) (lf 7084387477402337886232)) (node (node (lf 35737953558553) (lf 105015977410580) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852679219) (lf 108858631045176) (lf 7852679219) (lf 7852679219)) (lf 13087244316) (lf 105559559241756)))) (node (node (node (node (lf 873778601320824964) (lf 131949717749788) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1548349) (lf 129755190755366) (lf 1548349) (lf 1548349)) (lf 16577880247) (lf 900827140072210486)) (node (node (lf 9731956877) (lf 8855401021365870575662) (lf 9731956877) (lf 9731956877)) (node (lf 1646665) (lf 76968364179464) (lf 1646665) (lf 1646665)) (lf 3219847) (lf 837748699420786704)) (node (node (lf 1564827) (lf 8855364999165921312826) (lf 1564827) (lf 1564827)) (node (lf 2040023) (lf 846753699786440716) (lf 2040023) (lf 2040023)) (lf 3522881) (lf 1116971880478933008)) (node (node (lf 16174817425) (lf 14965440520) (lf 16174817425) (lf 16174817425)) (node (lf 16040960235) (lf 108856349229094) (lf 16040960235) (lf 16040960235)) (lf 3539321) (lf 9150548914451132366872))) (node (node (node (lf 40133852209159) (lf 1080963973643681836) (lf 40133852209159) (lf 40133852209159)) (node (lf 68723570810909) (lf 122607492825138) (lf 68723570810909) (lf 68723570810909)) (lf 16846315707) (lf 109964249743432)) (node (node (lf 5838675991) (lf 7600959377255090946100) (lf 5838675991) (lf 5838675991)) (node (lf 15772278987) (lf 108856348934152) (lf 15772278987) (lf 15772278987)) (lf 3326229) (lf 7084360451406527102992)) (node (node (lf 10805780625) (lf 8855401031261475225664) (lf 10805780625) (lf 10805780625)) (node (lf 778319) (lf 846753703544717324) (lf 778319) (lf 778319)) (lf 3293521) (lf 900803493190008856)) (node (node (lf 1089971177462849682) (lf 12818645000) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16175177957) (lf 93466273447978) (lf 16175177957) (lf 16175177957)) (lf 107214597963811) (lf 117653515894812))) (node (node (node (lf 11476787339) (lf 105561438289964) (lf 11476787339) (lf 11476787339)) (node (lf 96718788228421268288241696) (lf 105015977590844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 974943) (lf 13087244384)) (node (node (lf 31337759285257) (lf 9150422830154240180278) (lf 31337759285257) (lf 31337759285257)) (node (lf 113813078204559) (lf 97863514603528) (lf 113813078204559) (lf 113813078204559)) (lf 3522847) (lf 7600896307069098344464)) (node (node (lf 25841543503883) (lf 963880277863219272) (lf 25841543503883) (lf 25841543503883)) (node (lf 1925315) (lf 93465468026900) (lf 1925315) (lf 1925315)) (lf 3440993) (lf 810731502253277208)) (node (node (lf 31339772796967) (lf 76972189843468) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040911023) (lf 1062947375842623538) (lf 16040911023) (lf 16040911023)) (lf 878301993096364056) (lf 100062001020956))) (node (node (node (lf 3154255887) (lf 136347495694380) (lf 3154255887) (lf 3154255887)) (node (lf 11953940559313576148996) (lf 111057050419274) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8658067569) (lf 783705503086903312)) (node (node (lf 10478020867438799962124) (lf 9150512902146787754038) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1513271053890732104) (lf 7785185288) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 3309875) (lf 8855337954478412857360)) (node (node (lf 1351139265865949226) (lf 117654187360342) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 6912794663) (lf 108856349327380) (lf 6912794663) (lf 6912794663)) (lf 3260781) (lf 7600923333064909127704)) (node (node (lf 66524816023605) (lf 12818645012) (lf 66524816023605) (lf 66524816023605)) (node (lf 16846315699) (lf 103359596494908) (lf 16846315699) (lf 16846315699)) (lf 105557613084716) (lf 927851479636181020))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113256140750876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94905178124558541550665754) (lf 14966226964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13724918087124272316468) (lf 1062952873937961020) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 131948911886371)) (node (node (lf 5301985295) (lf 7084369475098456277038) (lf 5301985295) (lf 5301985295)) (node (lf 127007486189767) (lf 129755190755410) (lf 127007486189767) (lf 127007486189767)) (lf 8658034753) (lf 900799095143366672)) (node (node (lf 221199) (lf 1080963973644025910) (lf 221199) (lf 221199)) (node (lf 12470512453668770955282) (lf 129749620686856) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3359035) (lf 8855364976076177129488)) (node (node (lf 11142328850567594852366) (lf 8322285658) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 108807751488355205487820872) (lf 1062960569982205972) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3482023) (lf 864774699660869656))) (node (node (node (lf 4630618117) (lf 95665833492524) (lf 4630618117) (lf 4630618117)) (node (lf 33539064438813) (lf 122606955462698) (lf 33539064438813) (lf 33539064438813)) (lf 2039929) (lf 1116999922186387510)) (node (node (lf 5570207763) (lf 1080959576402952238) (lf 5570207763) (lf 5570207763)) (node (lf 4899528713) (lf 76970377445384) (lf 4899528713) (lf 4899528713)) (lf 3211529) (lf 79170877358096)) (node (node (lf 8191210140627507527822) (lf 1080966173472718906) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646745) (lf 765688909446594572) (lf 1646745) (lf 1646745)) (lf 3260741) (lf 83565836730392)) (node (node (lf 92487031319405306755432466) (lf 122607492284424) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16040943787) (lf 103361072824358) (lf 16040943787) (lf 16040943787)) (lf 3416479) (lf 1080947480969609240))) (node (node (node (lf 9740205143287027277828) (lf 102261024309292) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12685099188) (lf 122609103093816) (lf 12685099188) (lf 12685099188)) (lf 68727329366077) (lf 1080977173353726030)) (node (node (lf 14429659287) (lf 8855364995867386429492) (lf 14429659287) (lf 14429659287)) (node (lf 1663117) (lf 103358119854088) (lf 1663117) (lf 1663117)) (lf 3375389) (lf 8855247882485865283600)) (node (node (lf 352291) (lf 1080969471202164800) (lf 352291) (lf 352291)) (node (lf 876647) (lf 1062926485121990668) (lf 876647) (lf 876647)) (lf 3359063) (lf 1116976278525018136)) (node (node (lf 64325255864371) (lf 12818743304) (lf 64325255864371) (lf 64325255864371)) (node (lf 7584211023) (lf 93465468239914) (lf 7584211023) (lf 7584211023)) (lf 878301992559493136) (lf 95663954444316))) (node (node (node (lf 7453250302387237781643) (lf 109959484866604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1153027620231151776) (lf 111057050353732) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 2105567) (lf 6715299469142098378768)) (node (node (lf 3959660571) (lf 864791190456238134) (lf 3959660571) (lf 3959660571)) (node (lf 8781650092016033906830) (lf 6979780616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3162411) (lf 837748703850086416)) (node (node (lf 129204361715851) (lf 1117002666804510792) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852597349) (lf 97863514603540) (lf 7852597349) (lf 7852597349)) (lf 3162467) (lf 7379517368183718068248)) (node (node (lf 104465887019158) (lf 1062954524816015372) (lf 104465887019158) (lf 104465887019158)) (node (lf 7584194665) (lf 103361072824376) (lf 7584194665) (lf 7584194665)) (lf 1116999920173121560) (lf 900822184887795740)))) (node (node (node (node (lf 1597573) (lf 1080981565829988380) (lf 1597573) (lf 1597573)) (node (lf 103916399583387) (lf 14965735462) (lf 103916399583387) (lf 103916399583387)) (node (lf 7986798647) (lf 108859436351556) (lf 7986798647) (lf 7986798647)) (lf 878307492130979886)) (node (node (lf 11745222791) (lf 8855274920576303972398) (lf 11745222791) (lf 11745222791)) (node (lf 118211393151111) (lf 129755190755432) (lf 118211393151111) (lf 118211393151111)) (lf 17249018097) (lf 79171279880208)) (node (node (lf 1319067) (lf 1080963974449463350) (lf 1319067) (lf 1319067)) (node (lf 12618104422856248672278) (lf 801717702841499660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522875) (lf 8855401004873196158992)) (node (node (lf 1433745) (lf 131949717749856) (lf 1433745) (lf 1433745)) (node (lf 13282196226605860044872) (lf 846770192460890150) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3277173) (lf 9150485864056349065240))) (node (node (node (lf 1006706695) (lf 1080962874132037676) (lf 1006706695) (lf 1006706695)) (node (lf 35738221977629) (lf 105014769811498) (lf 35738221977629) (lf 35738221977629)) (lf 13872528070710259417144) (lf 963877535526600768)) (node (node (lf 15944596496403) (lf 8855256909476329340980) (lf 15944596496403) (lf 15944596496403)) (node (lf 57729259970569) (lf 1062926485121237000) (lf 57729259970569) (lf 57729259970569)) (lf 3326217) (lf 79173159059472)) (node (node (lf 6509830173) (lf 8855337980866691924032) (lf 6509830173) (lf 6509830173)) (node (lf 50033349713947) (lf 76970377805836) (lf 50033349713947) (lf 50033349713947)) (lf 3293511) (lf 83569326391320)) (node (node (lf 102816485367955) (lf 122608163454984) (lf 102816485367955) (lf 102816485367955)) (node (lf 1941613) (lf 129749620391974) (lf 1941613) (lf 1941613)) (lf 3539325) (lf 1080947481775046680))) (node (node (node (lf 2885804043) (lf 900825483422728236) (lf 2885804043) (lf 2885804043)) (node (lf 516151) (lf 14966128696) (lf 516151) (lf 516151)) (lf 14020088513050675347516) (lf 117660831416406)) (node (node (lf 14429642887) (lf 1116991671688233012) (lf 14429642887) (lf 14429642887)) (node (lf 1695823) (lf 93463052107784) (lf 1695823) (lf 1695823)) (lf 3490077) (lf 7379517363785671557136)) (node (node (lf 1876101) (lf 1080969472007602240) (lf 1876101) (lf 1876101)) (node (lf 1925349) (lf 3758407700) (lf 1925349) (lf 1925349)) (lf 3539287) (lf 7379481339386699038744)) (node (node (lf 33538930286613) (lf 76972189450252) (lf 33538930286613) (lf 33538930286613)) (node (lf 7449731119) (lf 846774590507515954) (lf 7449731119) (lf 7449731119)) (lf 107212048171024) (lf 98962489376796))) (node (node (node (lf 9887580933094851559428) (lf 117654187327532) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 614467) (lf 6980100164) (lf 614467) (lf 614467)) (lf 2023663) (lf 7895891089861657165840)) (node (node (lf 12550627475) (lf 7600959378354602573878) (lf 12550627475) (lf 12550627475)) (node (lf 7584096335) (lf 103361072824328) (lf 7584096335) (lf 7584096335)) (lf 3457325) (lf 864770299735310352)) (node (node (lf 128655344099466) (lf 1117002667073142856) (lf 128655344099466) (lf 128655344099466)) (node (lf 7852564549) (lf 111055640920084) (lf 7852564549) (lf 7852564549)) (lf 3228009) (lf 8855256894083166552088)) (node (node (lf 35737953558581) (lf 105014769303572) (lf 35737953558581) (lf 35737953558581)) (node (lf 17248952557) (lf 6979878968) (lf 17248952557) (lf 17248952557)) (lf 13087014940) (lf 102262903357468)))) (node (node (node (node (lf 1204363) (lf 136347495694364) (lf 1204363) (lf 1204363)) (node (lf 9224227824150620029082) (lf 14965948454) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16712130775) (lf 1062958370959196230) (lf 16712130775) (lf 16712130775)) (lf 1080959575597277230)) (node (node (lf 1187857) (lf 900815589428756526) (lf 1187857) (lf 1187857)) (node (lf 8486430125394151096454) (lf 14966227048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3162371) (lf 783705503087034384)) (node (node (lf 1826977) (lf 9150449853951027707962) (lf 1826977) (lf 1826977)) (node (lf 14430036119) (lf 76972793430028) (lf 14430036119) (lf 14430036119)) (lf 3440961) (lf 1116971880478883856)) (node (node (lf 1581201) (lf 105012755791880) (lf 1581201) (lf 1581201)) (node (lf 7315742763) (lf 97864319909926) (lf 7315742763) (lf 7315742763)) (lf 3424633) (lf 9150512885654113337368))) (node (node (node (lf 13355835527) (lf 963870381587218476) (lf 13355835527) (lf 13355835527)) (node (lf 68723839311901) (lf 105015306387506) (lf 68723839311901) (lf 68723839311901)) (lf 8389615675) (lf 1116999922857476160)) (node (node (lf 10182836931262867980292) (lf 8855301945472603127860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12175328519692063694914) (lf 3758260232) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 3178773) (lf 8855220860888101011472)) (node (node (lf 4362346513) (lf 8855365002464456196160) (lf 4362346513) (lf 4362346513)) (node (lf 794719) (lf 846753700323491852) (lf 794719) (lf 794719)) (lf 3178833) (lf 810731499300421656)) (node (node (lf 133603213598867) (lf 12818464776) (lf 133603213598867) (lf 133603213598867)) (node (lf 13429788193594314408036) (lf 93463052222506) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3441023) (lf 105557411594268))) (node (node (node (lf 10403029131) (lf 105559559241772) (lf 10403029131) (lf 10403029131)) (node (lf 1564855) (lf 7785406520) (lf 1564855) (lf 1564855)) (lf 1007735) (lf 131954482479200)) (node (node (lf 31337759301641) (lf 1116991671956865076) (lf 31337759301641) (lf 31337759301641)) (node (lf 61028197556295) (lf 93466273333256) (lf 61028197556295) (lf 61028197556295)) (lf 3440927) (lf 9150404794865009737744)) (node (node (lf 10847144912192639614982) (lf 8855365006862502707272) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1990887) (lf 7784939540) (lf 1990887) (lf 1990887)) (lf 3318163) (lf 6862999526919656341528)) (node (node (lf 12685058227) (lf 122604942196748) (lf 12685058227) (lf 12685058227)) (node (lf 16040943823) (lf 97864319959090) (lf 16040943823) (lf 16040943823)) (lf 107212048400400) (lf 864791188308672540))) (node (node (node (lf 9731940485) (lf 131948912263212) (lf 9731940485) (lf 9731940485)) (node (lf 1459221259681833026) (lf 12818743364) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 9445859000902036996286) (lf 9150269686876188377104)) (node (node (lf 33537050976269) (lf 900819989354315830) (lf 33537050976269) (lf 33537050976269)) (node (lf 6510157841) (lf 5503483912) (lf 6510157841) (lf 6510157841)) (lf 3457327) (lf 7600959357463881646096)) (node (node (lf 59926403964941) (lf 113258019946574) (lf 59926403964941) (lf 59926403964941)) (node (lf 7047274567) (lf 103358656905236) (lf 7047274567) (lf 7047274567)) (lf 3178861) (lf 9150422813661565763608)) (node (node (lf 66524816023607) (lf 12818350100) (lf 66524816023607) (lf 66524816023607)) (node (lf 7986896979) (lf 129749620686904) (lf 7986896979) (lf 7986896979)) (lf 107214061027372) (lf 1080969471201902620)))) (node (node (node (node (lf 872488965) (lf 136347764326428) (lf 872488965) (lf 872488965)) (node (lf 35738222026797) (lf 12818743334) (lf 35738222026797) (lf 35738222026797)) (lf 16577781975) (lf 963877534855512118)) (node (node (lf 10805715085) (lf 95663954804782) (lf 10805715085) (lf 10805715085)) (node (lf 4899528773) (lf 765688905285599240) (lf 4899528773) (lf 4899528773)) (lf 3285391) (lf 864770297587662864)) (node (node (lf 1237135) (lf 1080966172667232314) (lf 1237135) (lf 1237135)) (node (lf 1761433) (lf 76972793577484) (lf 1761433) (lf 1761433)) (lf 3547567) (lf 79173159485456)) (node (node (lf 131954281660560) (lf 12818104328) (lf 131954281660560) (lf 131954281660560)) (node (lf 16846266603) (lf 6979780646) (lf 16846266603) (lf 16846266603)) (lf 3187075) (lf 83569326899224))) (node (node (node (lf 40133852274697) (lf 1116992771199516716) (lf 40133852274697) (lf 40133852274697)) (node (lf 68723570745373) (lf 105015977410616) (lf 68723570745373) (lf 68723570745373)) (lf 16846250171) (lf 109964249792584)) (node (node (lf 5838921751) (lf 900818887963639860) (lf 5838921751) (lf 5838921751)) (node (lf 13893197963) (lf 6979485704) (lf 13893197963) (lf 13893197963)) (lf 3408153) (lf 7379508356586416799760)) (node (node (lf 12953329817) (lf 105559559454784) (lf 12953329817) (lf 12953329817)) (node (lf 1827031) (lf 891789696731480076) (lf 1827031) (lf 1827031)) (lf 3342673) (lf 927825091356885016)) (node (node (lf 1089973376486105234) (lf 6980100104) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 131957302051044) (lf 846770192997908522) (lf 131957302051044) (lf 131957302051044)) (lf 13087014947) (lf 6442811420))) (node (node (node (lf 13624270987) (lf 927851479636181036) (lf 13624270987) (lf 13624270987)) (node (lf 11806492703664705601568) (lf 105015977771068) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 115457138689183988937637950) (lf 136352529088632)) (node (node (lf 10330428900450345598996) (lf 7379562420672666271798) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1071978770998051014) (lf 1062947375842476040) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3162407) (lf 837748701568385040)) (node (node (lf 58827831894059) (lf 109957605965896) (lf 58827831894059) (lf 58827831894059)) (node (lf 1990851) (lf 1062942977795899412) (lf 1990851) (lf 1990851)) (lf 3473761) (lf 8855247886883911794712)) (node (node (lf 65424767508531) (lf 105012756365324) (lf 65424767508531) (lf 65424767508531)) (node (lf 16040714415) (lf 97864320057394) (lf 16040714415) (lf 16040714415)) (lf 878307490654584856) (lf 1080963973643681820))) (node (node (node (lf 5301739535) (lf 8322285612) (lf 5301739535) (lf 5301739535)) (node (lf 1459221259480481796) (lf 122609103339594) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8658067553) (lf 810727101253779472)) (node (node (lf 10478020867438799912972) (lf 927841587118587958) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1513271052682723344) (lf 108858631045128) (lf 1513271052682723344) (lf 1513271052682723344)) (lf 3326259) (lf 9150485859658302554128)) (node (node (lf 11068532865973856059404) (lf 1080981565830070358) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040911047) (lf 6979878932) (lf 16040911047) (lf 16040911047)) (lf 3211631) (lf 864774697379168280)) (node (node (lf 66524279119897) (lf 14966128660) (lf 66524279119897) (lf 66524279119897)) (node (lf 137455464243378) (lf 103361072889916) (lf 137455464243378) (lf 137455464243378)) (lf 107215269134380) (lf 109957605818396))))) (node (node (node (node (node (lf 1106053) (lf 1080977167783411740) (lf 1106053) (lf 1106053)) (node (lf 94905178124558541550600218) (lf 105014769303590) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13724936101522781798452) (lf 108857154650180) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 131948912074796)) (node (node (lf 13892722831) (lf 8855256906177794457646) (lf 13892722831) (lf 13892722831)) (node (lf 113812943986823) (lf 129749620613202) (lf 113812943986823) (lf 113812943986823)) (lf 8657969249) (lf 927820693310242832)) (node (node (lf 778263) (lf 1116992771199860790) (lf 778263) (lf 778263)) (node (lf 1761367) (lf 7785480200) (lf 1761367) (lf 1761367)) (lf 3391803) (lf 9150512881256066826256)) (node (node (lf 11745452175) (lf 1117024657037197402) (lf 11745452175) (lf 11745452175)) (node (lf 13282196226605860044900) (lf 129749620686868) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3539313) (lf 7600959361861928157208))) (node (node (node (lf 4630683653) (lf 864790088797028396) (lf 4630683653) (lf 4630683653)) (node (lf 68723570860077) (lf 105014769516586) (lf 68723570860077) (lf 68723570860077)) (lf 66528306077753) (lf 107214598537270)) (node (node (lf 12013723795) (lf 7084369478396991160372) (lf 12013723795) (lf 12013723795)) (node (lf 57729259986953) (lf 891789696731021320) (lf 57729259986953) (lf 57729259986953)) (lf 3227913) (lf 79171280011280)) (node (node (lf 2214830105) (lf 7600959383852160712768) (lf 2214830105) (lf 2214830105)) (node (lf 2039961) (lf 801717703244398604) (lf 2039961) (lf 2039961)) (lf 3293509) (lf 819738698689249304)) (node (node (lf 102816619602099) (lf 12818251784) (lf 102816619602099) (lf 102816619602099)) (node (lf 16846250155) (lf 1062952873400696870) (lf 16846250155) (lf 16846250155)) (lf 3441021) (lf 1116976278525444120))) (node (node (node (lf 1138699) (lf 1080966172666970156) (lf 1138699) (lf 1138699)) (node (lf 12886450356) (lf 12818464824) (lf 12886450356) (lf 12886450356)) (lf 114852675792889672658419772) (lf 113262784905294)) (node (node (lf 12282159251) (lf 98962489688116) (lf 12282159251) (lf 12282159251)) (node (lf 15906463885) (lf 129749620146184) (lf 15906463885) (lf 15906463885)) (lf 3391773) (lf 9150395787665754980368)) (node (node (lf 417827) (lf 1116998268757999680) (lf 417827) (lf 417827)) (node (lf 942183) (lf 76973599424524) (lf 942183) (lf 942183)) (lf 3408215) (lf 83571205570584)) (node (node (lf 33538661834773) (lf 7785406472) (lf 33538661834773) (lf 33538661834773)) (node (lf 7584210991) (lf 891806191687614506) (lf 7584210991) (lf 7584210991)) (lf 878307490117713936) (lf 1080959575597105180))) (node (node (node (lf 1155085) (lf 113256140750892) (lf 1155085) (lf 1155085)) (node (lf 1597507) (lf 12818464836) (lf 1597507) (lf 1597507)) (lf 2105535) (lf 7084234350616960499728)) (node (node (lf 6107144219) (lf 8855301946572114755638) (lf 6107144219) (lf 6107144219)) (node (lf 6510207049) (lf 129749620293640) (lf 6510207049) (lf 6510207049)) (lf 3375405) (lf 7379562399781945344016)) (node (node (lf 102266259726474) (lf 109959485063240) (lf 102266259726474) (lf 102266259726474)) (node (lf 7047258181) (lf 1062947375842476052) (lf 7047258181) (lf 7047258181)) (lf 3342691) (lf 7600878297068635340824)) (node (node (lf 135252682399922) (lf 105012756643852) (lf 135252682399922) (lf 135252682399922)) (node (lf 8657969261) (lf 1062952873400696888) (lf 8657969261) (lf 8657969261)) (lf 107212585271320) (lf 102261024309276)))) (node (node (node (node (lf 1138823) (lf 6443188252) (lf 1138823) (lf 1138823)) (node (lf 138001394393259) (lf 105015977410598) (lf 138001394393259) (lf 138001394393259)) (node (lf 7986667575) (lf 129749620686916) (lf 7986667575) (lf 7986667575)) (lf 107214061387822)) (node (node (lf 13892706439) (lf 7379562416274619760686) (lf 13892706439) (lf 13892706439)) (node (lf 127007486173319) (lf 129757338239080) (lf 127007486173319) (lf 127007486173319)) (lf 17249018049) (lf 1080943082922541072)) (node (node (lf 1319063) (lf 7379562422871689527354) (lf 1319063) (lf 1319063)) (node (lf 12618104422856248573974) (lf 76969572204556) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3350935) (lf 963849493416689680)) (node (node (lf 1974447) (lf 136347764326496) (lf 1974447) (lf 1974447)) (node (lf 13282196226605860028488) (lf 1062942977795899430) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3309941) (lf 900803496679899160))) (node (node (node (lf 2617319431) (lf 98964368425004) (lf 2617319431) (lf 2617319431)) (node (lf 68723839311925) (lf 122606955855914) (lf 68723839311925) (lf 68723839311925)) (lf 17181909238) (lf 107215269347392)) (node (node (lf 15944596496389) (lf 9150404814656219037748) (lf 15944596496389) (lf 15944596496389)) (node (lf 7047028745) (lf 76973598670856) (lf 7047028745) (lf 7047028745)) (lf 3178765) (lf 7379481334988652527632)) (node (node (lf 2214797329) (lf 9150485886046581620800) (lf 2214797329) (lf 2214797329)) (node (lf 12765696389844703002650) (lf 76972793724940) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3342663) (lf 1080947480969052184)) (node (node (lf 133603213615283) (lf 12818350088) (lf 133603213615283) (lf 133603213615283)) (node (lf 62129722712109) (lf 129750157590566) (lf 62129722712109) (lf 62129722712109)) (lf 3359103) (lf 1116976278794076184))) (node (node (node (lf 5033287691) (lf 927847081589604396) (lf 5033287691) (lf 5033287691)) (node (lf 516143) (lf 129755190755384) (lf 516143) (lf 516143)) (lf 14020102025498824900668) (lf 13087015002)) (node (node (lf 14429905047) (lf 98964368785460) (lf 14429905047) (lf 14429905047)) (node (lf 5302214671) (lf 891806189405683720) (lf 5302214671) (lf 5302214671)) (lf 3522845) (lf 7896026197850478526480)) (node (node (lf 15302295684) (lf 1116998269026631744) (lf 15302295684) (lf 15302295684)) (node (lf 1990885) (lf 103358119854100) (lf 1990885) (lf 1990885)) (lf 3359067) (lf 8855220865286147522584)) (node (node (lf 64325524332597) (lf 122604941901836) (lf 64325524332597) (lf 64325524332597)) (node (lf 110620845065368920025317422) (lf 97861098733618) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080971122617221136) (lf 1080962874132037660))) (node (node (node (lf 9887652990688889487364) (lf 1080981565829988396) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 680003) (lf 14966128708) (lf 680003) (lf 680003)) (lf 2023647) (lf 684626314237509648)) (node (node (lf 12550627467) (lf 900819987475267638) (lf 12550627467) (lf 12550627467)) (node (lf 6510206993) (lf 1062952873400696840) (lf 6510206993) (lf 6510206993)) (lf 3506477) (lf 8855301925681393827856)) (node (node (lf 1053944579064422538) (lf 113256140849230) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1941733) (lf 6979780628) (lf 1941733) (lf 1941733)) (lf 3260777) (lf 9150404799263056248856)) (node (node (lf 31339772813337) (lf 12818251796) (lf 31339772813337) (lf 31339772813337)) (node (lf 140753663541484) (lf 129749620391992) (lf 140753663541484) (lf 140753663541484)) (lf 136352529055772) (lf 900825483422728220)))) (node (node (node (node (lf 1597579) (lf 8322285596) (lf 1597579) (lf 1597579)) (node (lf 9224227824150619963546) (lf 12818645030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16712130743) (lf 108859436630086) (lf 16712130743) (lf 16712130743)) (lf 107214061666350)) (node (node (lf 1140957193) (lf 9150485876150976970798) (lf 1140957193) (lf 1140957193)) (node (lf 8486466154191170060422) (lf 129755190820972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3187075) (lf 810727101253910544)) (node (node (lf 1269911) (lf 864793391358541882) (lf 1269911) (lf 1269911)) (node (lf 1108007568553853078) (lf 1062926485121302540) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3473729) (lf 79173159436304)) (node (node (lf 1974465) (lf 122604941836296) (lf 1974465) (lf 1974465)) (node (lf 7449960523) (lf 103358120001574) (lf 7449960523) (lf 7449960523)) (lf 3449251) (lf 927825094444171288))) (node (node (node (lf 13355901063) (lf 100061598367788) (lf 13355901063) (lf 13355901063)) (node (lf 33538661785629) (lf 105015306682418) (lf 33538661785629) (lf 33538661785629)) (lf 8255266875) (lf 107215269625920)) (node (node (lf 1237015) (lf 9150449850652492824628) (lf 1237015) (lf 1237015)) (node (lf 12175256455500754599946) (lf 103358119706632) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3277077) (lf 783705508321542160)) (node (node (lf 6509830161) (lf 9150512907644345892928) (lf 6509830161) (lf 6509830161)) (node (lf 778331) (lf 846753702739410956) (lf 778331) (lf 778331)) (lf 3211601) (lf 819738698689380376)) (node (node (lf 837769598330101906) (lf 6376013832) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 13429734148749317144620) (lf 93465468141610) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506559) (lf 109955994976284))) (node (node (node (lf 11476770955) (lf 1080969471201902636) (lf 11476770955) (lf 11476770955)) (node (lf 1564847) (lf 14966227000) (lf 1564847) (lf 1564847)) (lf 1007727) (lf 136352529055840)) (node (node (lf 18143619751945) (lf 7084387493895012302902) (lf 18143619751945) (lf 18143619751945)) (node (lf 43435743043599) (lf 97860293378056) (lf 43435743043599) (lf 43435743043599)) (lf 3473695) (lf 819734305340571664)) (node (node (lf 1400875) (lf 9150512912042392404040) (lf 1400875) (lf 1400875)) (node (lf 1892547) (lf 801734195516096532) (lf 1892547) (lf 1892547)) (lf 3375457) (lf 7084360455804573614104)) (node (node (lf 12617949362) (lf 860290892316508172) (lf 12617949362) (lf 12617949362)) (node (lf 16040943791) (lf 846774594265645106) (lf 16040943791) (lf 16040943791)) (lf 107212584484888) (lf 900819985864507420))) (node (node (node (lf 79174300680324) (lf 136347495645228) (lf 79174300680324) (lf 79174300680324)) (node (lf 1459205866317692932) (lf 7785406532) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 2105473) (lf 684626316519211024)) (node (node (lf 85835946946058649289785356) (lf 927841585239539766) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7583899665) (lf 6979878920) (lf 7583899665) (lf 7583899665)) (lf 3162419) (lf 900799096351686672)) (node (node (lf 59927477723149) (lf 9150666037728258162766) (lf 59927477723149) (lf 59927477723149)) (node (lf 7047274535) (lf 103361072824340) (lf 7047274535) (lf 7047274535)) (lf 3195245) (lf 837753101896597528)) (node (node (lf 66524279136281) (lf 14965833748) (lf 66524279136281) (lf 66524279136281)) (node (lf 7718199347) (lf 7785480248) (lf 7718199347) (lf 7718199347)) (lf 107214597963820) (lf 1116998268757737500)))) (node (node (node (node (lf 1409359877) (lf 900815587817930796) (lf 1409359877) (lf 1409359877)) (node (lf 35738222026781) (lf 7785406502) (lf 35738222026781) (lf 35738222026781)) (lf 16577781943) (lf 107214598258742)) (node (node (lf 87970662170764) (lf 1080959575597514798) (lf 87970662170764) (lf 87970662170764)) (node (lf 57729259987013) (lf 801717702841434120) (lf 57729259987013) (lf 57729259987013)) (lf 3318163) (lf 900799095143497744)) (node (node (lf 1564823) (lf 1116994970223067194) (lf 1564823) (lf 1564823)) (node (lf 16711868617) (lf 1062926485121449996) (lf 16711868617) (lf 16711868617)) (lf 3178821) (lf 9150666003643397701648)) (node (node (lf 1466419) (lf 14965587976) (lf 1466419) (lf 1466419)) (node (lf 15906726091) (lf 129749620293670) (lf 15906726091) (lf 15906726091)) (lf 3219847) (lf 1080947480969560088))) (node (node (node (lf 9739988966106397196292) (lf 100063880069164) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 106115557187765) (lf 122608163455032) (lf 106115557187765) (lf 106115557187765)) (lf 138004951548090) (lf 1080973874818842696)) (node (node (lf 10268893331) (lf 8855337974269622157364) (lf 10268893331) (lf 10268893331)) (node (lf 129206509461643) (lf 129749619998728) (lf 129206509461643) (lf 129206509461643)) (lf 3424537) (lf 7600869285471334072336)) (node (node (lf 12953329809) (lf 1080969471202115648) (lf 12953329809) (lf 12953329809)) (node (lf 1827023) (lf 76972793823244) (lf 1827023) (lf 1827023)) (lf 3162451) (lf 83568923869208)) (node (node (lf 1482805) (lf 14966128648) (lf 1482805) (lf 1482805)) (node (lf 1957999) (lf 846770195413827626) (lf 1957999) (lf 1957999)) (lf 878285499884830736) (lf 131948911886364))) (node (node (node (lf 11476885643) (lf 109957605818412) (lf 11476885643) (lf 11476885643)) (node (lf 11806492703664705568800) (lf 1062954528037240892) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 2105595) (lf 684626310076760080)) (node (node (lf 10330428900450345598984) (lf 7600923349557583544374) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 999912930287337614) (lf 97864319909896) (lf 999912930287337614) (lf 999912930287337614)) (lf 3260711) (lf 837748701971038224)) (node (node (lf 58827026554891) (lf 1080973869248626760) (lf 58827026554891) (lf 58827026554891)) (node (lf 1089999768121016514) (lf 97860293378068) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3490145) (lf 9150395792063801491480)) (node (node (lf 31339772698647) (lf 76972189958156) (lf 31339772698647) (lf 31339772698647)) (node (lf 1974385) (lf 1062947375842918450) (lf 1974385) (lf 1974385)) (lf 900827138058944536) (lf 1116992771199516700))) (node (node (node (lf 3154239499) (lf 1117024657037197356) (lf 3154239499) (lf 3154239499)) (node (lf 1630279) (lf 12818645074) (lf 1630279) (lf 1630279)) (lf 8658067521) (lf 819734300642738192)) (node (node (lf 270363) (lf 100062001315894) (lf 270363) (lf 270363)) (node (lf 1513271053890682896) (lf 1062958370958917640) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 3359031) (lf 900799098633388048)) (node (node (lf 1351139265865949196) (lf 117656066457686) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 16577781959) (lf 129749620391956) (lf 16577781959) (lf 16577781959)) (lf 3285391) (lf 864774697781821464)) (node (node (lf 66524816023577) (lf 129755190755348) (lf 66524816023577) (lf 66524816023577)) (node (lf 68727597867123) (lf 1062952873400762428) (lf 68727597867123) (lf 68727597867123)) (lf 109964249595948) (lf 1080973869248479260))))))
set_option maxRecDepth 524288 in
private def p17958 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a46524cad8172037a20cc41908e90fe61fc847499570f340c24ca9887a085a649c235192505861148160994f0394652c435040d328e1d08168994309742258c9f8b1a144a64ec159040d326e0f587528aef308c2bb4c99823a0382613c25b081b130406f43cb881e02f41874161886a0394125847d025a0cd42ab85590a0a131c2c68207040a03e407d844b0892168c024839507e6028c1db8575184e13dc1a48161034610341e584da836b10ec07681b50431132626484bf01b9325e26384d28b5b133c2d641b18362079264ac0c303d5324e23f825c8b43046404f4109886a112c08485a109e20612648c28305bd323e0958c8d89120972645c25d02fe32262768516990f122c12e4c85989a03ea634c495096a02ca62dc0e501f5161e28d858698a7125428f44bd898e12f2260c4c10a31311e2a08524986f10cc1974c258682112c60dc58d0ab11d7e26d85568b7312642ab45b780b6018c27145b58216159a2d9c36d18fd16c61e983ee8b5f10cc19845a588fa0d02286c50d0ac5168e22483690895167e19a8c368b3b0a9c634416382ea058a2cbc0210ebd16461248c5a8b0b09a4629456182ea311a198c337066115561358c24894b009c25241a1828e068212fc24904bd0616127818482c305140b041e3849a078a0aac14302a9054e0a18152857309b415c41a5828e06922a9c2491835096e124825a8a3b009c13b430384de0c0a140c26b05010c06137830089ab147426a451b8a3a146a286c51d0a19140e28e850289871474261410b8ac2042a266c5610999143e2b085528983158426044b38a1e12ca256c50f095913f628784fc8a77155429d45438aaa150a2c1c5850b0513d62c284f489db161427645498b2e15222c6c5a50b4515462d285508a0f169428344e98b4a13a226dc5b109b512662d884988a9f16c42a745458b621512282c5b10a0913fe2d884fe8aff15fc2c645398b2214e2258c59109610f3e2cf83ce8a6f167c29b43498b3a0d2224ac59d092914fe2ce853e88bb16e422e457d8b6611722b3c5b708b915962da845c89b716bc22e43cf8afa0f3a1a4c565069113662b383488217136408544d789ae042a26ac4db0215134626a810a8933134408540058932001224ac495000908161258204840f092c103432f866e0cba186c33906190c4619c8310861f0ce418742b784da0ada15ac26d05690c16137830486830cd41a04c79827231e2624c48b189130ee1348c3a8313095c0c442e5867e0b92160c27305810b7e19f82de85bb0cfc16e42e3867e0b8a0f3c25503cd07ae12a81ea8433094c10c421384a6084a108c25304210a5e1388296862f0cf418b41e584aa07920f4c25503d10a661388298852b09c414a429184e20a42149c271052509961288264987b095461e44bf8b2e12fa641cb19173e05d45c544d389a6042a640c02704f5152e2b0854a8a03165c2804c7f880a09ec293858e98fb028c6394187830e016c0b54c7b8972163a046c08d0112006a13dc26904f531e619a848b0681133e28e84ce98d704e4635413b8276038263bc2550186079263ac55b0b2b165c2ca4c7384d2009c0598c6104f51fae42487f70fd608743e04c718f061dd410e874498d70cd4245834118960972424cc6b10b2087c424421584a60852637c10d022e0382636c115024203820d1c147034531ae1128231122931a61ba80310716010c633c57109571554255421784a6085a0b6c3a900c605b2632c47908061122457c36707150f6e1ed83d706bd125e0ba8496914f1c6c03588148ec71cc433a806b0e891d7e156836704f5058e1ca81450092311c0b18c27095d1d4e3b187530ebe229c0ff88ae8ebf07cc0fb88b68ea71d8c3af875303ea1d5a24bc36b072a09a40a28049004a125a293c5550a4d12e62aa84b898c700a40a74c618a5212ee28784ba98bf0d4c1aa843e98bb0f1c127807b0309316e23f825a84f309a41b58278988f01246234c59896a13de2ce84f698af021c04f41e1849a078262ac49b0a4131261248c4898a7008413c4c5184e200d4048829889e316c42784c4f8226048c04f4c4d8ab2131e2d284c68663039c19842e1867e02441704c4b8a32157e2b0855e989304e412f456b84a610f41e88474894b072c05180b48937167c25243478a42126c2b58346988f007404b806e84eb09a413a4c45869215d42ce856498870e4c1db427d84d209f2620c39502ea0eda61fc5230af316442bc44e5888a101a24ec49d0b1a101a24bc16309ca125c28f827c987b108406781e88a6314c42ce851e98770db4013827c9873029405a4c37825a042c1a084d10b62155a25bc57f096d30d606f842d186713042b08598986313fc2d885928b17015c03b449f86ca1294255849b093e162c2b88405068f0d1c1c54c2989ee16742c444dd98521372170c3dd05c130be19f83dd05c930b606180e089c70cfc17044a18942138a296c4e10aaa14b2615c59d0a6114ae2958c298b3a15a2613c59d09c9150624e8540984b0dd41404c23893615aa27cc49d09f130862ce84dc819b0ddc1c540c98192033400d4c1f8196031c00d48e9818202fc00d41098212041421a8207089614142d885a084bb092412e4763983e23a40fe81f10ec523a660f88e903de1e0a60fc1fb03da07e43b74c1d97ca0f945f3427784d209da60dc13904b5) (ReplayFast.packedGroup 6 0x18c1d482c085ab0c2c18482d705aa16d2059c9fd152a2a0c0528a6f004e30ec29484bb016629360e88a4c8107003c03b40818102020c24a4a47993e111a515c085195512c60178c52894f12c42534a27827208cc4f9456f8afe15ba501c47d089d27fe20480bb090a07fc12f8515097e15242ca80df061e0a9c21649f9846a08a43b949f388fe10cc65047fb99b2335c3fd49ef84ea27b646a83888b4304342d049e78066054a4f2c46d07dd27860e980f5187101be025806e93bb0f941db49d986ee00bc0a9437586ea0a9c018828093970ddc65f49b5855e0f941c4488b897602ca424c06100c6085a18bc421062d144664984990a211d560958cae8b2f076c527457b8a36166a272c57f0af513660d284fd09b11286242842b0b36146c12f4445890a097a0b7c2351095057e0518027016631640d1415d894214a20a8c02f1865044e1298255022606dc0dc800b069e053a089c11319ee06fc0ea815f02a229044f78a4702de28f20a8c15f03aa06fc0898cf709f6050c0a889d914ce29643aa826f07e205745138589072a0d241bb8a6a82a306fc27d814304d205444fc89cb13e60fc43aa844513da101c1ca858906920ddc4fd415184d2119c0df825508e2009c2728a7f07e202944248755085e28b452e8173088a05742cb8589110605440fa883e9093275c0b7c16f02b9165e12a825704a2224c676888a89cb119c0df8471084e10bc27283f113ba296c3aa8445145605cc44144e5880a05be272858e82bf06fc67b8a751406294c0b7815f1521044e67b811314ea280c4f38a97152205bc67581bf14a6057e4e2811f8552036c639411399ee094c233847104a229c408989ff13ca2a1401380a507e2293c0e8815f03aa297c217811f1519057e129825503720d3c631411399ee044c4e9825304a2057c0ea824082bf275c129846708e209444f0842f084e1faa089cca319d606fc0ea811313da28ac5118027014a057c05980db1341057e25b85251875044e08989ef148e009c1f880a504d213ec0a18a4b134e0ddc2cb802f0a3e308424a834902be054a089cceb037e044c4f98a5b014a29744d589b5055a31ca08fc4271092101463d80b4822733ac0df811f08ce044c238842f01c231c453f89fb1376029406d82ab18e531c61298251084e31c44da89f913320fc401082ad18fd26d6213802701b626d41f882a918fd29c608f825308ce044c238825113b229c467581d513ea29645208a6b085e26bc070842701b631c267bccf706ca0db45354cf794ea0d9c54844e58a4e30ea01fc02f01b600fa0aec3f109c9054627d814304a609541288831108205440ae83488e9307d40ff874899eb109c2024cf384ae09440ce4cf1812e0102677c04118ce0e22544c3750711255e4ab896494c723740fb892e82df029454440498092012c513816f14c530ce010827b18aa010250ec0a313dd22be01085290a4212b4611804303ee22ba50dc4ad0085285e0fb81ff1061134628084d0941f30cc06e4a0b8a4e09ea0b7c25304ae0ea4031816e94130e541a44a0787320ae24f4c0a507e20c0a4e8c66503ea199a4cec2291081221644281f70e951ece4a581f711cd13ee4f48a1709f61d545038a0b023e094c233811308e2095c50e842f084e267407080db0ea21d140ac87748eab094c12b8ce689f7282c08f8467022611c412889e9143a13ec50b842f084e267407080db0f0513ee50b89d10eaa1ecc4f48023143a07545048a0b037e0d9427d47b393a2283c50d8a0b04a6119c12a847104a227a407a87b30f6a07d421787ea943705dc0b88a1a907b21640f9883c9437286c5038ca384a6095c65144fb87e6028c67681a309f613dc25c8589016607fc2024ced83ea07cc3abc0b318f610123aac9e919d2283c676811f04a6044c128899d01c2282c06d87570eaa087439a4ced83a62872675c36f18c501c6024807099d3094c128824099cf015c0b348a991521d640f988b092ab15fc202495387e6101237ac24b086a136a27fc4ff0a210fee1fd86f512a60bc437c46f585f20bb437a43fb8df62554177896287f30fec1fc4ce5886a112a671c40901760c3a02ec05d00a60b2a670c02f0042010c66fcc5504ed337613f82b0983711f460d420581ca10d41024ca7847a0564653430d81761024186473d85da1cf266dc5030ac5336617982e7100d335e17687fe99ab04b40738c85990a0d02669c1f70172102c0f14317819e0c5a668c13301bd333e204842a906b02e405d883492ef121c1d884c88fa305ac1ea87d092e725cc4c5871f05de25da4b9cccf05f20bc44b94ccf8e360bb43834ccd87ba02441714cc3998621fa665c2f912c93326170809107ba331e0b68188998b015c6604cc390f60be43554cb7996e09ea660c3a102d5321e09c8c8692af255c38382e70df9255e17a82ef12ad317621c8c5c997f00bc0aa4cbd8162049c07c44c98866112a07ec4c901f9306e1a08c1b089104260ac810898bb056462e8cbd040d12f625e80f68b5b16b407d4cbd8a0e13ca65dc06f197312cc2944cb7871623566118520881b103412f48cd98360d02363c8cd0d8e235245bc231195d1f461d484e28d8f1f4436388b7196b04ac64988d18a32157c63c46c7832a1b1c46882f9119932ce1b7814e996315242ad48d1832e2342657c25d01f6133428c4ca581ca)) (q (ReplayFast.packedGroup 6 0x8d433e4d3f8d2608b43644a95824e02c454a4a1394261bb269ec287007134ee0fe88b08e4f1cac0fa87268ee71dcc0fa87608bb717140fa85da9a7311e44a446258c6a07cc31247879a721e1c3c44d3985e60ba43c8425b890a096a21cc24b087134de1be82989a6b021c16f4d33890612144a2457b890a15ea485c76d03ea1e023d9c90b0f6534c60fe8d109a5f24b44b481ff0f1531e609c812d02661caa45acc79116934b61be8290838f071c5ea4bcd97d22da40e58bcc9a571e240ff89649a531dfc09387f28eb307fc0fd8758923f039c072891e9a4f0dac619405580aa014c0924d2580be0492691c1d5043102f605e8d209a0302c409384790806340221cc335087228ba632c40309063192690c0e70b3d0e961d281689a3f152c28c4a0f881202ec507842c8f0f0bb43c34d1d8052162a604c0b9081630222e2c5dd03ee18622dfc5c503ee16fa68dc2f50d41340605c840b1a0134660ab82189a2f07e43634a538426294c10a4d1588fa03e605880f89a2311e40968d109a270e6c1de4d118476344207cc1270682156c2ac84bf098e03e406e4d1188063196632834093d70f644f54d0f835e0852686c7bf046a220241fc1f3107d12760fc849c8c0308ec3da449d826212722fbc2710c020c5c2fb449d816208b424e41ab8356079a50bc84d03e620ca41eca171079182e305835e9a1706ac0f44d0983ea2a0a350c6a105ce1a7a632c55b0ab216542c6842b08aa3192683c50709a523364668ce499f716542c6840319f5341668281ff03f61cd2682c73903fa209a681c2350f793406507842a99ff049c23c8a03919a280a67ec2f905da1a82198c331008133ee2238455085533e605880dc921707fc0f9890a99ef103c1874a85846a2a1267ac11703d1126e05c81e0800b010424d800499e304b462dc22518b512f609384bd01b933b6174893299b3102c0fb842c99af0ba417988669957029418144ab89560102067c0cf03d5305617986a693cf2c1460782a118290dee1bd89e6981702a46054ca1825608d42c84c9f81ce16b426441038866159207cc10301f1235646a82749927231436282ef1195323e217832a98ff24b447881f30f1531ee2428c26915b31ec36388ad03ee1d7263dcc7b03fa07c43b64c7b921607bc3d54c798f0207f44a54c718fea22bc49f4c6797ea2b9c1568bee984f04c46134c5580aa01da022cc55008913761bb89d909ba0e2227fc485026213fa62cc93505de25122bdc25b0af610b2629c403199d2c065808b07053e2bea625c037062a0a5a605c20b0379302625f85010b2a078406e81cb08552bf620580b90b69020e003808295e7218c0ff884c89ff334c27f825a8e6f07d439b4a9788c611b42174a9581ba040c07b4a8f854e0ab46054a8598f2312c2a9475f98ce010221cc4390ebd03f6058812701f92a0e205842c94ff0bbc4344a7d98aa1612293c527074129c601082ad005e2764537c5990081297e1f980a30349296e4f6827a94b3028c4c94a5380be05aa08fc367023d29361b28cf4936b0d8c4da49dd86c62772517c12d0681278601189e09443009413e4a198462323a102c229040925c60958c928aa7122c2a949518b7228621d0c3670741078620581e08e031c044ae86f705de25421fdc70307f51c0638082f505d625ba380c71105ce1c02381ca210e060bac17b89708e07288438182e90e310e8e1d182c094430bd417982e70e09285601a8124942724cc175892a941323dc17588ee854b0a945098a0905462bda509ca13054b0aac1524a1394122bca0a9c37702a50a9615782a518112826154829d15f9280609880dc93fb04e409887a693d70f541af48b7825a122c45b49e381ce26fa4e7c12d01f126fe09680fa933f07d40f987a69337120c667499387e6068a468c2ed10b9164e2a28592915f120c66a488b84120912404c015001601da2f8c027065916e62dc8365144116e6510899f065a16e406d8a0c8b73284c4cf82ad065a16e463981d1141916e60528a1485b30ddc5068a2105b207441964579804e09ec28f84f70146068c6698c72876b148c2bc83b485b30ddc506899f065a28540528343023e0b622cccc21094515be017838b09ba054a297c05702d50cc6256852e865b013c5028365065a0cc416489f714020aa42cc899a870f10142b783868b33161446a89b486630cc44e744a7828a0d8c504449d81ba130412d43a1855a16121cbc2ad115d0cfe09c848b11a2097a15cc02f05710cc602789eb133627dc5028365005e0074156827b0a5212b4678432d86ee27aa16cc377142502ce059806c8573025c619428187420ef2059c4a7008100ce019837b0501013e537804f004e27f2027ca9506da09f4292857f15060fc44fe804f149a1012038c2b10655013e0598a9515060fc41b6827d0a3e14fc4fe80a5060602ec24e8529096609a44c9804f080602c40388a7d065a0ae216bc483068231d421642b986660cfc40b88090be204cc2418341010216e2038c2d705860b145178a8f13c605d4038404f81660fc41b6827d0a3e14fc0528303081202ec292857f0a5212ec6158993066630e42038127086611e4027842d01b626fa027c0e70b32164c287810b09b60cc402782d9072e0ae224eca83152a0db413e851f0a7e0fc418280a513f90c2e24e85248613222c29442d7867e) (ReplayFast.packedGroup 6 0xbf24e6c2e711950e6e1cd839d08e9271e05c81f719a126f62ad854919c526de118869293631aa453f8878857f022c15f49af84ea0ddc4f6499b804a09ea4c9c36d06ce2fda0d2c3f3034925ee012896f86ce0ddc52d42bf857e138a49ec2ef0f2524461e98d3683470fcc0e281a291ff04f461648e380c60ea40b544d18172134424d47698476100c227475781ca08a407d428d87a60a34171473783e632b220cc33d083116b61f880a50ead15ce3d987aa89ab093405c84d4842b045c10a457188fe039c3aa44f389d213ca05ec483017915b621d8d0e8ac300bc2a8c3670a8f0ab4619405b82ce016c69244fd89fa15ca29dcb45084e2d22036c02504f632e403644f98a76244226fc36b06ce0db460c415583520792024c4fb14d60ddc0248a351482076c4d7802f02aa137c27c854714ea07144c94547809228d405189f48093290427d811314ce012453a89f504de029401181d1135e150e0a1802f01b631a22a0c1f30e8514f61bb83888a77096439b452b85ea14542ca8549097e07fc17c848319c602ec216899b19a20d94018852a83470ddc0ed838b0ad2308427b81550006068a29bc2f110cd14ce65d858488b711fc0fd85910a2a33ec289445388fa280a224c12d18350fa6223845707d10ff62a8854687b304b4642433b8b5a112219cc81305ee1a3217dc2fb03fe07d43b442fb8efa07dc47142b58ffa1e2405888bc820f351c4a2410188c60b72067c28507b20b8a025c10700960ad419b833505f60c644ae831d06361e744c180cf066a0cdc19d896f010e1c4417b803d02022602067c335066e0cec4b7864f08a60b7c271831308d627ac06783fd11fe067c66c8c3109350c061d682ca85f70cdc19c833512f50ade1e984e284fb021c1714107866e0ce419a897b04fa012c53641018202065c0ff893c8203116c080810708a630d213ec2b706da0b1417d83010a82149461d827d004a273217dc337066a0c644ae82ab136d012e15b804b0a660f9419d83350a6e0bec29d8571136226d41bb8a108a6f0adc025856d0a670d94154853680970adc025836514e60aa413a851f0a7e0c04543404b8592012a298c02900ed012e16182b70a62276c532804b0a6615041808a688a630b0c15b8365055209d428f853f0602277c1548a7b004a012c298827a8a6b150c2c744b383a229321b0c48d07dd0ad61b78361138e0cec19a8a7309660ad429a82fb07ca29b215acc2b056a0b1453244b386c2276c16589c714da0cec19a8a7307ca0bec29a853d096630841a689b10ac228a4031816b030227645084537943e0cec19a83e505f50d8615b89c706c214dc18085410a4a09d229bc36f138e26f41b0833b066a09d4290853705f60f94543404b86760cdc02549bd856e26f41b089c700422a0413d8c470601287e2918274938f271c15582a91379271e536856d855e26c2180c3f1066e0ce418042b7938e29da029c05300b2138a15ac33b066e0e4c15a404b80960ada29cc5390ad9271e4e38a9314aa0e841cb8a1e9acb0074020439786ee00bc28f8397184232fa2dbc3d30b6e33025e2c2f905e2230a5e1c415085d2b365e18bc5054e2b3217fc2ff0a4714e42914d63825208f403580fa951308cc12e455583fe0cfa295c5150a92338c1778a890a5615526b0c41308220d7a216c4090859357e664819c8983130412f4c4983fe31226aec37f08e900d601a82929ab704d412e4d579aae0b722ffc5ff003535661a5835307790a461488d57852e00d42714d55825208f40358c9e9aa70e741de4bf388d6117c1f747df890e11f44a6429d8fbe2fb414e8bf2807f007c01f4cf5890633d2699c4811a65342e20d8d0a8357106c0d5449b83ee126a210c421019d0b5619d82d489b3051c26c4d5189060d026a7cc3f04e9234643088d110bd350e5738b9f17de29c45fa48439a86210a6a6caa1055a2cb260bc7870f152a9e553829f1555281e15682a1182d27fe09889fe80a301445034d4b939e215a6a4c02f14dd23a6474813a9a8b00842d94d2987e2101a676cb7d05562af263ccc79159a0aa45684c79855e33b2579caf315da0aa45754af3855e0aac5fe476783ea1d9a022c585004201120afc1db02bd243e01385b29087210c3f947e58fca1fbc4268225121d241e4838af2922320f439c48439222089442a47e58fca08c410f88428fcb1edc10e87e497d7052400d48df83ee237a39bc83d0e6e1d123efc2a905462faa393c7270fbd2bce63c8d28939f35143df821d0fd11c9e0ff8726933f056451548f1827204c43c448db933e236c0ff876a8bcb2bcc39d45c58b8a17922edc0e7139d097e244825e8b8b176c0ff85c491db23c417688ec9a8f24140f987a496870a845a14ced85562f12493cced1a8e0bcc17689269a8f24b4173893499db2514676892a8b07160c1f44d439a861f9c10e87bc8b0f12241f4858719193516118821f108d350e118821f108935060398075183d027e087811d013d241e63c813102561cb23efc7df03e61cc246dc99f120d18963ba81f311b5179631285e49a770bbc49346bb8de608ec35d4d3988f20d0267ac4851a71274669d87788ccf274467a86f103fa199a67ac1f903f619d24e8c6c70d7607fc33146d5834e33d410a457b881607d42bd46cb8daa27440ff81f70d951b56378867503e61b5269fcd3f045e))) (q (q (ReplayFast.packedGroup 6 0x27dc00f89b28613009c184851c8b7707bc47245ad9876009c184459f9a0e3272110c9f90e520884395459388f608f41d8844a8a5b0ee41dd835e8a23074406d85ac89ff061422b8c9c89b70a5c15244d988fa309201bc03714290e3e047801a860b0294182438d8866136c2ab85a486870e3c1a1838c86fb0df46ae437b8a5a0dea006c00d1ac1130600688e8896b00346a044af801a2faa24cc00d13d50f6e00683da889f003460f40c9801a032200dc00d00350d7e006835e889b028c1f984d887ff009413b43c5825a0f121fac12d0c31097e113825e851b023c1464155818e05521e6c48b0fbd0afe1ea82be811b003404643c9849a2bf21e2c47d11990efe0f88c08876b0964393435d8536346a1adc1f11a010d5e11d8d1486a3049c69c4345811e34f218bc1f309fd0b962428d0884e703ac62e4271810e138a12fc47b145103a61eb818880fb113c228844c80df04b469c403d89062a0a01dc42d0b26338a00cc3450769005e09884c11401004e1b6827a801b097c01e800d00760c8c31a400d80de09c414e807d0c7e005c00c8013001a17fc1398197077e03a431e427380fa00f4320425f84e201bc03e829d0c7901be01e807d00de177c193803a80df097c037807d062e0b9431e425f8076097c20b827306a21952139c25f00fa01bc01d841706a218fc138827305ce34d43224351891a10ba12fc06f06a20efc0f9825e86a30654037431785e618c2172c27104e60ba41798d350c8501be03e803d0b9201bc31e4267855a2f1a12fc1990c45092612480e70a21066e20b81ea80df0bd4037419380f6325c6b14191804217aa0a9c40b03ea10aa082c13104bd02be05885da80fb09c4158406f8b920bbc17c86390c6618fa01dc03b06a200340a7403b807601f403780af064a04140cc80e90032004c00b800d0bfe0bd42e041058032004c00b800d01d217fc179860881d308cc63540af80760c9403e83bf032e02bc17a82f90c7d02be0ca85c905e6173a037c03b064a190403e827104e60b9c17a806f0c8d01f601d83250c7a00f613882a4807700ec01e85ec80df34d42ea403d8076196c01d85e30cae00f42e6806f0c22171c3218085079a03a2037c03d0b9a11e40938a350b7a099c17281910c8608d40ff81530a2a146428984bf099a143c2c68a01015a02bc0c98655078a03a40828081095e193c2d784c901f60ec4037403d946a09c403e80e9078a19543198643079a18440c8823503fe31ec01e82b10c79054e0ff8ca081d3193c23c8127146a18bc13883370866039c0858afd0ace1884204864a80fb01f403d862c807703a424c803b02a6066c0c883bf08fa04b41a085570a0a194430783170c52329c3014317847e0c0430f89df033e075a180c23f0429066e54281ff0ca1054e23e812d0682158c28d815312e20efa0a9c0e708fa04b41a085590b1a131c0a9823d12ee358c0cb81950b9d054e12c8191086611f40738317060211f409683410abe0cd412c81910b82054c0cd431786ba0d441ad83570c150c0609683410ac60cd42fa824f00f6167c26a80bb0bed066e0cd860882a717d412783c7137e159a074c499007611f409683410ab2131c2f0843301ce03a40a985da81d303a40a9c23d0bb103a623e812d190a019c23e812d068215642c6827301ea0c04225403b8bae17bc099849908fa00ec25f80718ab60d0201dc49904e200ec18b827100e100ee01d81f70b8a065c0ca862305f216fa01dc13308fa0d042ad85950076271c2f4403b826611f419a81bf04ce140401d80e90bd202e4205849b19b2334c06e842b028e028c1b28377005e007c61c84b5184213dc1a4834102a617cc2ab83c90de903a61fa83ff085500ee2808549026606fc186803b01ba02e42f4403b826611f4133801f0682155c2f380a1016a12d427b85dd01d603a42f985bb0c3a125418c803b0c3517ce205849b034a10aa2f3c54f186e177613886490c3e0c6466c863b054e0ab460344998be6126407386528933179c099865d09060d042b1851b0aae179c2ee865d02660cd424c86171892064224cc24f093201ec04286368bbb09c405d80b90bb926fe204840b0bed19361088213021a117c13246378baa171c323463585f21724318c27104e60bb469a86388ae308d42b8462f8492093c0c88610878b0f141e3862d8c860b94308410182020992315c06b0ea9189e28f8a208c3311f46424215834e079c0f28469042918361cb83a08bfb0dac0ba83b7187e16122f5ca7d0085177631383170c99171e13882731a690efe31b83bf0bd504261138108877f18c41df85c70c6a11e430c81910c1a093c19a812d0682157c5088566877f0644306827104e60efc1e682dd0c55171e2e3863108fa18bc18d862d032218341278d2101760c9c2ee45c783221834138827300f602142fe85c68c6709c41398a028bfb34d43154191949a287c0c88637148218cc23d85eb06a20d6c139862f01ce17f41de83b1099216ac26682cb00ce26fc3184a4d943e064431b85eb047a17f2520c193143d28d613880b901761884325c3170c9528a61d88ce4943f062c50f461984e2102c2048619062e18b250fc18f0b8e0b9431582f10c650b961ee82e4942310cc31742e584e209cc04882e494070f4c16e49f5812230ba4efc1331a72336c24d49db91062a143e045238a46) (ReplayFast.packedGroup 6 0x1ce2329c7c1046a220a0b7c21f02dd194611a87b08c9f340c43e464b8f7608d4438440d81761032324c747046a1c92323c865046a1eda322c22f045a1f0a321c36b1a9e0eda320c1250be518fe1b2851c889f2bac5f180db16e9019608b8065089d18f611587c904661f4a31dc1a7042104ee04f813a8c0716846278c570c050a4e18e8292896b12d404f45b78b6e330431cc00f05310e161b383848c6f30a44a9463584a6013a319caf302e631e2239c46708e60fba317c62f055e0aac5f6463188c22792291c2ab0a4518be57182a915c918b61a982988c53090c12381a704310bfe17f899a8c4f0e041214623964205cc595438591aa0e1230dccdf0081087630d821d0fc6089c3fc4621959605d455145ed97de2cb40ba8bb48bc305dc0b985ed0bc22a722f6c17702e62c922e7c5cf02ee05c45dc45cf97ce05d45d942678bda099c0ba85ce8c3f0314211421d843a08cc3f6461d84421cca30dc231047a089448b46198c321e343b281f50ef108ae115823704721fe230cca6303e607fc4794617825e1a32308c39f09c518261218d23048d130630488ca883b120c23c898c848301d403984c0822b090412980d7022a10721d5c46907550836106805a8c1f30ec62389e88c170bec4a043a782420ef2107c3a7041d0eae1d5841a8c131e94058881281df075410c80ef01da12ba2f3c00f0bcd180e01b8298841f083c0b445ff857a138a2fbc13318c917d603587ce828b123c0a245f3806e0a5a2f8c41b01ad17b62f68aa7055a2d0a2f7cc71129517b659e8b3f054e2a922ddc8b30b761dfa2f4c39d083b10ec1af4419883210741af45dd8da207d437645998b8e253a021c5990085107e47285dd128d0a865c38b7f055a2afa14ac12505290a7e14f8b7d157a0a845c1429f883e0ab414f8aba883f2ae41538b7a8837107c20d835e8bcf005406845e38e461c6c1ab8690841b083402745e1855a2c8a2efcb41155a0ab45a24575966e15d459a45dd83ee1dfa2edc23d0f091766210832a8baf1fd411289128bab22240f987508b9f279c5478af9053e2bfa133cacd0b9e099c56745cf853e0a84568400d801a10ba2e6c06b0fdd17266a68b2e8347109c1b281a2862b0c5415845c791d607dc3c245bf86de0a022dec5bf0b7914462888b368733052c1cc452386d6148c2c245c594260b9c37445c188d2117c217456b8b8215ac3f745c1846608c440145bf846626da2dec683047a1bca2dcc141009d167629183a08aeb0ab455145738d0a08f437f456b847a24c2297c36714b514961b389ed13351476017837719dd14462138b3a8977223c3a681ff112d12e604e809b009d0cee0738433067512961da87f089171b3437e81f50dcd119634e869903ea1aaa175c2eb08c90d76179835c88eb07d4504446f8f66242c2b94449926e07cc47d435d85ce23e2175c2eb08922172175c35d05d6219a232c6a10d4d1126177885e882f24ac0fa88ee881f047c0dd43f985d20b9c4c6439b85d220121c3c38707360ba44e6439b870e231417988c2872734ec373426d872609b41b483f1188a310a1c3c8bf11760bb445e438181de03b400d437d8222326219ec9c7054e3362199c08d03110cb61768670819b0d94066431186da320216cc1cb14b107a62528c610025051620b842e807710d41148448806f00ec01b412580760df2090c03b0735016e01d805a80ab00ec02a411f80760fe208ac03b0ad5035e01d8474809f049401dc04f0076292205ac36d0b7d00ee0278a5707e231b44d48115053605141998a4313e214741b685b30026029428f85290a4a31cc610853f097615fc06b8305195602d420380e708f2047c13f8a0d0076338c01789d913961534619807b09a9047e63682b1022b119419e846f191d013e0a2804f065a0454213811e822b0cb42378465085e013c08a838118da048416c80db0f061d14188838714c207540f48a3b0ede076c2dc438784621cc2188cc6d08de11942178115065a0b6406d878313fa1e9c245833d0f36007c027812106ca14442ce85b903d61dbc0ef840f062215142ab834085b3254402789c906ca0b64196846f08ca10bc08a838118da0514090814303d613e425389a51372075413783f1135a12cc1c385890b1e0d2425c83af13c2270c1648996894f0fcc0ed8a59185212ca08ac38118da0514232811508de09940ca823f0316065c10d81d5009e10bc1968951094e14bc2de80db134a16b44d9452f8cea1d443d087450eea09cc3d544a7884e17021c0cc6d028a0484232846f094e065c027842f03d6254436388ad0a3a109c1c18381139229e41cb827a894f1194237842f18da04842378c9a823f272453c8a8b014a047a1ccc56d06bd0d36297834d18c505162e28a57028a28fc0e9832c828b17142e38a331492295c1f8826f037e013c16c83650b92318c4ea85cd144a05142538a51058629141cc8a430692189a253c5c514ae0b6452483f104de129c0ba83950aea27722e6c209029e0904004818b02cd172602785c5065a0dbc5288a4305b217142e38a331492295c1f8826f037e30ec28f84a7111628922e3c5c70396171452b45c793e217164a8832d03a2013c2e0ca790c1a27222dfc1cb18f916f652b85bd140916b661d851f09ee028c2d645bd81b627222d6c3f314b20db461d85ad0a4a07dc4aa451d8be2)) (q (ReplayFast.packedGroup 6 0xb6e00e863e858314942a88377158509be5728bed041f264c61941d3965e2a842a88b2c824b0fb410781250b6d024e04b8ae312f62b0a02fc3df053623040b18037002a0dbc0cb818f056209fc02f8319120e074c322864f0126195c67185450aae35420e9c19907be16f40b581d3030f2a845968021030d074e04b81711591061e0e98b1882d72b9404b8b2e80bf0ee41f683eb033205a40b58187042a09bc02f85e70b7109be14485e90831074e1bb81d2843f047c0eb41d3965e14bc596416385920052053c5771171018632180610bf61dfa030c1fd03f2251a01bc4fb0092292c4bd89d2802b065c01b801517e60ac40e980a7031e058c0cc81410c622fcc03084770c5218220b1c28701df090c0778246814f029c0cb8037002a074c14d83df0486080442088c5072a058a053c197006e00540e9829b07be17b442c82690486091c10081d50c4617f4420882f118a051c1f98013072a125c28f8b2f0ff62c62027c8c502ea2102023cb35177a05d45ff4037802a065c0c781d305620a6c0cc8141006e0a1c3188bf308e606641ef82cb057a0b6c023804f00ba1a84333821d0a86187404b862080bb075c05384ae809f084c10b80a7022e12bc64d4047876e22c201bc38908ee06640a08907056218c45f9847305360f7c16583d10c52085c01b805d009e0c5414c834b06a60dc41608009008e179c0a781d9037e09bc10f8843043a1fac0ff85f88c53241c071811703d613e4365841f0682156426382ef094a18ac6b1893887a306641ef85cf1162193c19f884f05de1a721c4c199028201861f783d105960e24030876a87130ac42398199117600dc18a805d009d074e0c780150f0507260e481d316bd00561c4819708e62fcc00a42218052315468e8608802b06640a0802918aa0ac401b858b0a62088400a83150c520342321c6c7116607fc3ad45fb83f61e9a2bbc78503fa253a1c4c577032e0c641c4454398062ffc5778871174d0e26158827f17e611cc014829b03320f7c48380830f6634742988c550442244423b8217008e179c02981d905320d2c1b88c63037e09bc42187eb043a087c1a089bd012509be13784df0712300c577886b174d09be5fd8b7515d62e8c13780a50a850e261b582750a3e14846108c2307122bb465f8ba48aef065c18c8bf305360f7c46087b308ee17ea1dbc841118a05cc1ca864317da2b8c5cc836306ee0edc2bb89b490832edc5da88c3171517ee014819907be241c68e8c550456085c421821d067e17e61a087b510b617e442085fb02c123165fa8bef173e230e417896e91832f945708be3172e00844b742218282088245dc3ef056200dc48847b38332020c3d982b0803309ec00c852e8bfb2fe45dd8bf115d217f459948b195c22f8c5f38b2b0bfa2eca456c1290ce11dde09b812d0cbd187659a8b3716361834551422180aa14c20b1c64315c62ed40b18b2c843f088430e8785043e1dda455c13d0922099206bc263041e035a21fc11f087d05960b28188912f0f744fa8091198d222e0b081b08e7b1d0439e87429113106c0f5487186ce21aa293c9d90a4e1382435c3970b0921a61ee8868882b105414b4869812206222aec6750aba1e9a433c0d7024a108a432c41b03cd21761f88d4490b30d9c1b58bf4905f00840138ab48c472f4c5d88175164d173e2e786231661200e078803686130ec423d8d5480070c24294800314351576177879488af0ec4099848306a208f467f84d90aba109c22b85828ff70ddc1a447f185761fb624c82708fc701ac4f147df89320b723e9c8150d220be440c47cb9a66262a3bac3590ee91ec63d882968f930cfc34e43db87b60622238c4710f921c7417889748f930bb417c87088f871ef407288448f6724441f747b198be04923a2c3dd1a6d18d614282bb06bd0b9e43c82e710d1175e19682f912790eae23683aa88e31c844c682ef12f1029e053874488cf273c2eb8d4a837311c4233842e815302a4053863503711e4e3bd878105da1dfa1c3c927070e07e43c3cc170f0e1e4c17387a48d7f324c5e286bf05da1b0a3d0c1ff1a2d1e6e115866b847a08c445c432d8ce60cb433546478c8e21322f8c2550be11e3634c82f910711e0e47182ca87371fec3fe839b10251dd61a783bc8edf201c34782ef1025180635686610d32277c35345ad89320b8a253c1d1094d09260e585ac825704ac124422b84561802398c1991a2507a601381e882a712140a945a588761cc220ec481083906c609685a4818f031c0d841938252064a2a1c01f0a8514ce010853284930cdc12445fd872a17f2268c24d09a118ae118862a817b093405e476988f21da2325c65310b1024e325885080bb0174049476b85820b2a117c0e5197908b6116876b045e08d43e6476b916608ec3f9422d902e252411688ce8ecb07e43c645bb92da1e3c0ff8930883f236c20f41ed8b761d943ad81ed0ed51d960f981f911551d4645481ed03f21d923a6c7a903e624223a2c0a9009d1cc60d78212842306b4108459188fe291c2c847298f9622c411a88c08e4f218c42681f510651a8668287451a2e216232ec1ff10d5196e3a0887b03fe215220cc41901ad195e4ed88588ca320bc32888268c8b195c3a046018c8a180442d43c584520f1232bc7390e8e2a1439246558262116e117845a8c9f193c42a46498c92) (q (ReplayFast.packedGroup 6 0xd6e38e868d06b61b421dcc665079619b20aec15d13950ed6496896b046a1ffa1c7cafb055e30421bdc2ed05f21ba2162c96b12ce0bb44ac42b785e224ca152c32d0f220bc43d24293878e159a142c41d08fa121c4c8408b81160e3a110c2ed0d0d049635e82f91179048e68f8ce281931dbc34682f1100902a605481ba802b07445808a07181a0a9c6084009802a0c9c0044099804200bc2f5406f882e2592027c1190246190200ac04f075a00240cc83bb07720e8c00a862f032e0264637822100de0f440cc806b05ea0324453406f84361194092806f02f6055c3048431050a1a4c3418a270d150a160968c6b09b21bca110c009009e00540cb83bb077218bc0cc83a304420f4423242218132086c02783ad00120eec1dc801505360a940cb817f09d615241be827f0c5e06641d1806f05ea0c74110880b07961f6a110c3ad02fe13bc2668129058901be276851709de157c0928c870de21bcc0378682813306640cb804f002a18bc00483bb07720e8c57983b505ea024e049864e80231ec40078011100500560cc8009009e0eec1dc83a3032e005414987270916026418a806b02bf1f5c0fa880081330024142804f03320eec1dc83a3002a065c149837d048e07542458727037e086c1d6822101a60b0c0af82b7013204544ab8cf519150b160cc82c301f60adc0738700802b065c0cc800904420f7c00a83250dfe1a143738a850df10a160cb81990012013c1dd83b9074608841ef8285058a0a4c393848b0ad6025c5768ac512f62baa162c37b064a08b2142c19907be005414285bd05890fae3cd863c824b177438d40c98fe607d43ed40938126252411e87f2812708cc1188816809f013c110800903322fcc31882cb192a0494049818f11c60fac57980c9076a0f4617a83d087d731bc30440c998f22bcc0b880c8812711cc0494125801218c464a822105962fcc027819705261c9c0c788e318de182410b8125043a150c3108175177e2ef44388b8c824b085c10e861c81270a6c2488092809f08840c7819707be049431782cb002a238c02742c58d3a1ab411a8678809f06641ef804f0f921a9a092c5c902490a4e19280088443065c0cc829305922fcc110429380120b243188c95058a0df415b8bf307d622ac6378199064a347410b808307da0a4c15243ed89161f944ab811518d611d21f5c009115631bc0cc83df059218bc5f9832511821f9468e821687a70f4c0e881c516c10f4e5bc81c317ad0f4642a887b03ea20e21dbc02700422ada1dac5bd08c90e8e20d8c9487270df40c4415f82be2a621c4caaf02ea2b52160c38905821caa1c4c2310bb50e160fb88d686f72cd458d8b3710e22a8a105c20b03c90d861898866857f0afc31c422d8ad6191a0e9c1d3045a08ac17a8728866b104c20a41e191521d443bc81ef11b90026004848d085e104c208852d03c10c562e686e6811f138c3ef808f052d0bae3a3883f10b50b6e3a68948852b0a543a042c184661cca14ac85503e620e2146ca170e75057e54f8a9b154a2aa41fb815e85132a640bb8abe850b2f945f18ae1055a2302137c7bd0cf20bbc3dc41e180122a5c1b04037806e1d643b286c680670dec01941d39a7e1aec34141879a5624aa053c6fd03fe19a2004c0a70011047e1da87d50e5607dc3fb40c98aea17842ef4093823e0b2c1f785b1001e0e8a01bc9d1125d0026004819907be065c06483eb07da0dbc317818701260f7c19584210c5e0eb40cc83b9006e049400a84190d9a1be437386fd0cd21bfc21880b9090604cc1198591184e0c5c16d857a830f0b24064c62f019200240cc83df030e024e049869e830f03240c7818711c60f7c0278124830f03241654125830e2cba064c62f0052065c0c7800906561084092832b033220cc431873b10be1a7c40f884d049a02e4097833500f6312428a851905d6140408583d3051a014c0f080e30192006c0cf80aa82d7072c5e74125833200240cb8bf304420f7c2b588c0823f2fcc15285b10529029e0048199032e17640534115872624aa053c6cb083e0bd430c40158c5e024a004c1250012065c1234009824a002400a82b107da0fac14d836f032e1d4c35082550772106c0f3811f0a5a0dc414281150c7a08f411880a6824b00540048125032e0dbc0ea890704360eb41dc8865083e31ac0b585990866182a0b5cc6b09b21662032c11d00c9058e14382bf095d04960cb801506de058c00483ed07d60ee409284f904aa085420d85f1087e079a092c199024a095412986cb043a275c04b89aa824b0ac414d819903a6049410e85bd042a107c0b5821f847a08c42cc41d3850a087c296416b85de1292092c21f0a5a0dc408ac19907be0454092844f1802109c2ae41258a5e0e14013842716f104565768ba517fa2ddc077c0db19c1017e34e86ab03fe1982004c01506de017c0a78007032e058c15883ed07d60a6c1ef80930012230407781d302d609bc0c3852506e20ddc14c8ac3059a1672077c28906260452004c01500be0f7c14d81630126063c1b7814f0012330442081d3000205ac13781870a4a264c0b883770a662b0a02fc3df0536058c00a809300be00dc0cb818f05620c6409281d3005605ac13781870a4a0dc42968243087603ba137cae3005e2e620b5cae5005e2e72049c16b0126061a0e9c1d304de0b045718b9917e2) (ReplayFast.packedGroup 6 0x26ba1ebcced055e15ea1d2c02f0a8d035e1d280d682fb28ac279817c842305645e4411b88a2115208cc119023503b60768210877304b41dc408987ae02221fec1990b7d00661b18018811f126404740d784a2035a164c47d05910b061608648865f0cbc1fe830c8b3310cc37b4591890211ec4b6454188de0bcc20f43f988f61502173ccd705cd0b1616283f912f20bcc4ba457b957a0aa455c45778f1219a417c878a8aeb24ac17c892c89b32e045608b8916aa18345b944018866136201ac869006a1002299c8430a661f92106c20d0f45032e06581e4841b26240fb89028237045c08d820c893b12745cb413f827e0992268c4d116fd14ae363882b0a5620a22a0c3c70762042229cc13b03321e4a17ec53905f914b604b852c8007007c001827686bb2f5456f8be1172a18345ee41c983320d720e3c1c9038e2dca189c3130c810f6e1ed819c8a571cd4295882d05f21a5c2aa8195104d14ae0cc86970e6a14ac0cb8826891b206417c881482f732240bd426f84de1c9409d8679064a1edc17a87bc84df1ef4137848c8a6f0acc16544a1826210240ff84a0891b1efc24681950f6a14dc2aa87c08a6f0664191853684df1ef40cc867905ea1edc13783250e4909be3db819904de0ac414187bb0332065c3da87bd0cf20c8c3e0852b8a563122083c13b0332041a1aec857027606642a0883a85d304ec0cc8787124e07cc174835d11d90ba609d81990f0e07cc6a382e911dd092e125807b0b3d159e0e58a5e8abb218434f82f910bd0c5e36b86f30e460c5c33b4545974e149c5ff4543909e0bb442b45378f6e0bcc3df446580ae1f42140cd5905021192299c2f308cd0f0e1e1894f047a1fda297c92d0ffe257c2b8896a8a5b0f9428e45259a1a215a288c01f0c7d138e09d81990e79137e4ce885a89a303d45a0426b84d600c400244b194de272a252c75f0715115622a8428893b00bc5704439878e10e224bc60d174d12464b6893103ea23d223bc231073511365ed8c13181e2eb40d18bee8893137c2248c1106d2303a224c36306ca304a1cec22b0739105e63585ee8483090456d82a915b1090615782ab17b104ee120813a873b0e743284415832a091a207c16702d2003c3164401831221a4696430b86da0c2a1fbc18d11c50f0e329823304622072174c2e911ed0f062a483bb99ba338a1dcc12711590b5e23a82d6873b19ac31e437b85061f7a15bc37b18b20be415b41b7836e103a1c6c06b10390d8611e84d8867b0e741b08120866f1d9c3bd416182c21122196c1fd0bed059623f8a88811302240b242c9866e0e320c9c24f03250036247800c8587120c19e42878396113212fc2ab1a4d0886192800a843f0f041e18348837b0f7403cc07907ed06b627c81a9843e047a0b0c1ff11bd04762ea889080f30a1c20b400b80f204044b980c905921054005829b075a16fc238841d047a062c08e851100d60cb40b086b30e3210041e3830102121b7a0b0c127047a136422b84330e2504064d88cfd0a6e1a9a03cc2c90016052420a818b06de06fc14d83ad05860404158827f050e075c2df8d13033e06b427183f700f204440d4826508ee05840de822104be0ee42ad84a506b711d46a8425f809604a412f84010f52261448480e709a1097e03581291aa20be42ad85590a92140426383bb093633c446c4221923e127411086e30e460f1438d42218442263c6aa898284430be41ec823d132106f63e9822104be1a4c34781bd0cf5097e1ad812f092e156c2d38d51102e097c40941618922330c300804b025205843a088390f8613420b0c1291aa20be430288810c0e058442344a588021c721dcc5490a020ee4671849b0d9d127603588a70dc60f1439144978a021524671849b0fb1100611e811d0a22125c0358670823b08f408e8ae1172e2f8c5958401005e01ac619449783ee144403586d087df0be440d42218d021fa417c87e681931dbc06482f90ede088406441bd878e042208ecb3317d205c45dd4103883e1b2c17c846e8203324414181110201002e20a831900160b2414d83ef07da040c08e81bd047a2cac5f48b6917c6008c0358069002602b41348ae1172e170c25843ef882a0c6400586c705920b0c1d686bf07da040c08e823d06de16fc1de8d130a22138c035811919520fba0dec75d0cc60be43ad411d91a61b2417c88ce820720b434b82f91055002e3ba8d5905860dbc0a785bf077a344c003800b03160ac414c84e30232047465481bd07a607940818237044608ec4254415863235641b785bf1a261052248c7bd0f7e123617c8678882b0ac420a819c88eb04cc3bb40cd884e0332239c0cb068911962f4821687a70f4c5e6406580ca079221fc0bb093906b62d281ad083510566288188809f04440274125882a049445f441b8116106624c84e2882f022c1714415882a1b1417a88ca882b0bdc17986c2836f094c0db43f78036022c2ff437b86f61bba1c7c38f05520aac58343ef8d861b2433e83c50d710dee1bd86ec87a30be4177891a86b71cb417c872e8207012c3e9841d06b60f4439687db102e204c3e2880f025e093420583bf078e040a1e8c2f9026e0d0439783d10fb90d6e20e835b0cfe1a4c32f868f0d1619ec099824d08160f1c1c643ed8f9a19f417c87ce87bf178c33a435b86b619c21e8c3bf0ab50eee3cc83cb0ed9))))) (q (q (q (ReplayFast.packedGroup 6 0x88c1148435040a00ec1e28757194a168c1f9840509ca310209fc47d091e211c1e4882d047e0c0409f883b0d5209340c5825510de0b943a180bb104601ec690887487930b941e4874286a321e442b852518d5094612885ac85cb04ec19281c084ab0d4418e874282a707fc05c82e502a60954669851114010d46269888104de0f4c42b89710a32157c1a8887887a7220443c826f09aa0c6c43f83510aae14142ad8501037e12f441d849b033e0f4c0eb44bd897a30f226ac87904de220441683c99a620f2443f832310c1134e18d887e897b067c0d38205108d0f4e3038605105a222c11f8846838f071c1e944b98972109c58280db170d12e626c80db161112c66ac877506170dbc211830a8957039c0c94353911601ac3ab42d185a20db21a3c595068d0afe1a982be826b04d437c44a7999e31d46a844a58dfe259c17c896a892b04e422d4461857a0b2a22ec90303e61e8a22cc2a912dd11565cb8be515c20eac5f340c181820382129c02109e501262348048838f07340e341198262094a086c10d0231111e1b389ee86230d64188404988c201221b0c12d06c1110e0d381e483db07b437e44298a96012a20fc0670a6e16ba20cc6d105e61b4a203c8b50f421d740fd87aa87d3097464687ca87c30d2c1a98864872b13c42828394809b107c02682ed08dd05ae0b58bf0879f0ab4010836b14161382016c1cb00590f261e4829b032a065c0e043c985ea0f3c0fc82f307910f3e1ab826e8793215c0cc869c87430aec3ef4013884e004a0aec15d0741061619d84f503090f0e0ff85c683db332c4b441e183c20bcc0f641cf9752183457841cd839e073426c43ab803a0d8c157852c854b175c15243a58786192a011c023003e2a8a1c2c38507490e9e1d581e6866720242c5833283432dac55a82ab16de0d9c0d08b0f012e0f820d0cb6f06ce0e9c5b88ab50556161428f8c2b18420f241e782c707c22d640d08b6c87c305445a643cf956a33140c089d916990e9e1d683a716dd0f2655a8b6f004213cc5a643a796e22dac1f28b4d156a20bc27943a386960d4c1d143858ee607fc1c243a58c4a245208ec11d0e9222121cac0e502b213fa1c8c12703fa33e208dc47b0722165408d84290b5211642c1439188f616042d383e8866f04ec0cc87dd0e5e07cc3fa41e38d561a640f186a685cf0b9c468414384fa0cda025c04b028500b6025802c8497012c125438b809616d20c9c04b03250dd602584d486e7012c1e4436d80961bd21a3c04b0ac90cf602584d28677012c26b4279809611720e0c1c10aba0bd417b887883c7198409981e30ab635420f1c04b03c6102c24181330a020efc24d8697033e075c11f819703161ab4137869b0d521a540d884350abe050a0f1c40b03ee02e424181330d3a09e419d84bf0a0216541df825501ba126c0f1815319b200bc00f83f306ca101c2c782af09550cee34e8515189109e60fb8a8504dd004e1b68013068e16ca06bc02504f1016e0b480d700b60d4c1ac80c30c3d0cde666819c845f04a419d4223844608ba198c37500620cc2189c0b10371012602483128623012419e40118092004202ec04900b90c2e02483a685e301242f942df809212e2090c0490241016e024805a80ab012402a42d981ce22da08ac2d90b8a045216cc11505ea284a149c1f50fad09a605d84bc84b7070c1ae425790c201ac3ff416f843a05ba12ac1310e6d05be137816f09bd094e0ff825a84a318d420c420b8e821d0c17c866084070a6c26d41e9896a066a0e0c55d182a1aa20dccab716ee2dd45b4860d169d068617880508237046c223416183fa314a0adc1170415050e12782928227109c26c410b87ca14f2026c161066e1e52024c049009a26ea05ac367196d013602480b5134e266467484fb03aa271425389a2809300240248cf300ce313a024c00919e60124089810b146e292c4fd8a9101b60132085c09503d102d605a804909f6094c12a82511946002467980950276042c0a189bb1356269c4d0836706ee05c408989a30382076c101899911ae1d8405182a903fe068427e838a8287012405a800919e6025409d810b194609a427d8143004200bc0dc8a4b144628f41568a7102e2056c0208113094628c450e84948373012405a8ca3001233cc04a813b09f600bc085855114ba28b40b881130371081e017802106ce0ddc15684a4837313ec129825514ba081c516410b84aa094408581e90372292a103c9fb146e036c0ed82030ec107a62b084fa821709541288206816b095412881e9001233cc04a813b016a042c103c9a7037306e427c410b812a13ec2b08048816b012427d810b0226081c4e080b5004200bc15684b0840f0d9c27d825304ae0e944ca89ab19ce05cc4d0410b86ce13ec0858177074a26aa0f4ca8d009213ec00489bb19e6051e017809504bd042e27d89c10c1a293a05ac4fb0b2e28e2045c1c512a5020604582de809b0aac05a402d86d20fcc00f830b0622243c22184410a3e14840f480b5024e13dc2b380e505b20fcc0518147004e09a40408207072a0d24016845506e60f22016c02d009a1252040c40b049a02e40518147004e09a4284850b0a0e14042ca810b0afa15e466c808106e60f841c88183079d13ce156896e8933008c00f80271549115626a859b19b100e601c84ae86170c2c009445186ce) (ReplayFast.packedGroup 6 0x4ec023833700da0bcc03c406d85b61fca023c04d152e09c4036819905760de403c80470c66134203cc04d03322a5c13882bb06f201b4191856b008d01362d0813b033201e41b6846f031a052c08e8185000e0134043811f04a20d64055856d070a05a4112815900060f945e040ab827606140cc804d013e0d1400381d50156118425740ab8b42027c055407982761764036809f028606340a481eb03ca1084221815508da07540b78007056201e420780468287027c09d81990cb6052c444831302aa0f540b1827c80db027c09d8199032a01b401381430296066c1b6844302aa22240c8865b0bca0c4c0b182b08337027c1378199006604ec0cd81b5051a0bcc14a41b582760ac418f827f052a0bac0d8855b0ac6152428d89710e722144418883519ed050e0ca806d004e027c09d86a10336050c0a8c32306a5050e04f819500da009c09d86a103360a6c1a8406d832a027c03681e502170754123406d8b4201b41748185031a035e54b85c104e2238c304406d813e04ec00382b1031a01b41a283230ea6052c16584610c6a238c12181b5095d01b609d8199008b0c8c026401996620f94597400190b2056c06b852118460004572810b1585000642c815b01ae14846118199012a008412f8151000200ac0188b9d17362c6403683e5136a0bfc291801906e20b3454282990632249a013c18d043a0a6c0038143008a0d9c013815b02ee0f9455082531631056e04a8ae702a22e7a022c045168a05c43c18bc8808b02541b58177163a05445554027843a0a6c0038143008a009c54d8177158d009e0c6821d0536001c0a1804502b605dc0c380271531056e55681710f062b4a022c367012a00840228187040e0ae429d404586ce025402280db16a605dc5854143812a050c0f383670502056c022428195de2b145518025030d087604f813b03320874579814306ce0a040378293033631fc1f2849715dd0a4e09d8af300de06641b781e906f20d641cf87ed05d10a065708b2b05722e5a10ec5a10502092410e4281850215ac15582a90c662c12140c18d0f0509260cc836f0501079e22a8b2a8323090c0b78af2831f09041eb8249071d061e1f28458830b04ec0cc854100dd05b66a489ca82bf1a1417c87fe8007057c6018af315da2ff45f2816d166e33ac0dc81bf01b6000a0b6cba5005e025c6b284ad0a520ffa0afcbfd17ca2bcc576836b174a00bc0c8815b81b606e20a1cbfd15da2e9401780210556025430d414196b62c540ba8b8680b704f402d4115843605bc1ce82c10daa06a441e40c3879e2762037c06f0b75029e1278184810b093c042899f09ea0cea037c06f0bca029c0af87790fde115c49540a782be24ba037c0091a5d00e625781d5019500de004818f007200dc09d815f0aea1b9a01cc03900de06340a084210186069c10a815b07c2079c178846d0012029c0a18114818700240538d5f022900e603781550842030c1d18c95088611b41be839302da061c1488038830f01bc061844300120634210800f030e225c1fd418f82be223a0c3c29706fe32520afc06f014e030c09d800903da07ec0928443014e002409d8d5f07f5029e0c381ff014e00242bb40a7830e07fc05384bb11e206643c585e502be1e3a0c3c187031e06644b485e512c225b41d88a26831f00240f640a7830e063405382f9031e34ba0afc23307620f1c242825d0b0e144c213858d00f901be248806f052632d40af4293925624a43f784910c3204ec245892f08f21c9c1168cd5062a01ac149413588b6125409a43d38b321bfa1e4c93911fa07cc3cb4183830615da1d4c41905ea0bdc482412184c604821c5c6c50bea00ca1bdc39f06f30dbc1de42db8fb607cc39640d781ae1614550410782760a5409d810707620b6a1b6c13b09f10d4e09d828c86a307840e4432f83e61f82074c3a901d10c4e01982ed0a86197427142e585f2208216ac35905760dea161c9730d7e0324152826d816207f40d0405980b214c212ac09305ea16f205ac377016908d6493839b046a0b1211dc23b062508a61dc84750c2d088e1f1844104f1083e1848982840b04a40d88c4d06a5073e266850f083e278a091c131024611120c1c18305ea0bdc3d241838ce60bcc338407581ca10d41c5403f891e2f0a003c195000e091c121803f096a110a01fc1950646066424983190961001e0ca83230332124c18c84b1096a06540f2800702de069c1ce4007800e01d414d8095027e32cc0df81b9007e007c0138aea800f06646ac8006827f2f8c570849d041d001e2d08195000e0ff40cc80bd86de354c3044007832a0c8c0cc84930eea0ac418c86030222168414d83fd012a0dbc258825103b202f414c8007037232cc01181bf007e2f945cb8be302ba2b8201fc03f174a2bb40778bfc807f00fc0e78c00807f109c009849f174600fc57540bd82de18ec1ce403b833204ec01b840705e60182019c88110f204fc241825510de102417287430266181410288571aa209bc43a855b0aae34c421980e7065e12fc2a485010b2a153c4168ce30b5e00cc41d8301108e00ec1e2836d06f209b2019c0e70866120c2048133049a02f466982c305920b540c18032840b21e409f82e50e86095443789ff189221841e08514827f220443f826f06a20b943a18879026611f40d885570ab21414263858d027e)) (q (ReplayFast.packedGroup 6 0x1ad204ac0010dd5021e00086ec80f30004378407380021a22037c0010d0d01b6000869280bb000438e405780021c3a026c0010de5011e0008716808b0004360403b80021c42016c0010cdd00ae00086dc804f000438a4007873a02d2000c001009a109401d802d059a00ac05a802700060abc02283e5008e109400380d6808f000c1f28425032a04ec0f08a97008e09c416380d6809b00ec016802b004e06540c28007033204ec23784f90ea6021c00183e5031a0474026846500ae052c12840578ea62f042d28159070900ee016803b029612d468587f1111100ee0ca802700ae001c01d4057832a009c02b803b83d200ea02bc02b032a009c09d819900060c8c20383e500ae109c6024057833204ec0ca840700060f9406b4045812a0bf41a1402d80560654013804503b2015c0168323027606641c3402d816a000c15781950276066404a802d00c2101c03783cd07ca001c02e8b39003a05b45d3405d816a04ec0ca890700ce06e406d8c8b0a71015e01381e9032a12d410a8155009a01cc07882de808b0654036802680570654013813b03320e740b7802b046a0854022402b832a05bc1ce80270276015c015811508da09c40d6818d034e238c109402b832a04ec1608093074a07dc0ff802b04fe06641e6816f073a241c21d843d0682156c2a48ce300ba052c1af405d8516085447040578b8206541ce814b032a0e740b78057004e00ac54b827110920fdc07682bb06be0a3c257405786b206bc0c68a528057065409d802b04fa11b42358a97022900ae0ca8199056208d2013c027000e066404a8001032a18bc04f802b0b420924299813e805706541b78007075a04ec0cc8067058e1cc413882e7124e1e1c098848908ee322a013c62f012a02ac03c802717da2e6457183630a3a007c0d0402790b201e431780ab004e0664019809b01c602740c6817300562b942288ac28057000404a814718662e2c015805700ba0d32055c0d9015601e65f7885900f102ae1f2810717d9009e0cc81950c5e00040558859004e056c01980d907ca041e0a38b9c81ff02c40d040f799c632c451740e3800202d45cb8003183a094a06ccae507ca2b9a06bc001012a000c05a8ba7040e2ffa03ccc6700f1032e0e08255045902f6004809e816b2bac1db8af3000602f457580b5158902f60018ae1084e2bc2050caab02ee2c1204fc96b014204ec3c580bd013e24b205ec1950143257c3ff80e712c61bec4b5886104ae08f41fa409f826211fc12c83b504ba14642af87ff0362258a016c13b03320c4c32d4001805a027c20a81d503ca00b420a85a100020654050818d01ae0132050c001032a01b609d8199008a0ba2016c195021606541238195005a0804121402d80ce00040ca813b0332086c12180bd022e12d403680a10196182401684310b8211bc23d83b102fe13b42d4844a819704ec04d8067032a086c0ab80d902f2032c276872b0a2e241c0b240d9827600b2065c15700ce04ec0cc817909da145c4b88781076206343a5846502fa1dea050c13b03321e1417587ad0e661dc450c81f50a261ebc27485c11a3205e2036c0bd096a045c0df809b00ce00040ca813b0332086c05082eb02c60634093806d02ae11940bc83c909ce13b42788517145605a4449406d832a00040b1813b00ce01b410d8609020e17040c880e70419028600081950332032c050833701ce24fc0f989008143032c07f81bf00ce00040ca806d0276066410d847b01b2036c050826f0286047a050c0a101b6039c17d80e302a103660658195000201b426c80d901ce066c071c3b110a607cc41b40d9834609ba065c195037e019c000806d0436036407b84d8817b06540df802900ce0004036821b05be038c31380bd0196036426c819101ef03dc137833703470ec40cdcb87157e2d9c15781a316a503de0cc812701ee132c26384ed0a2625c40cd883111ce0ec40bf419b824e03dc26584ed098a153c26784c70276066412680b9067a066c237893f152e16bc15982cf04e224d20cdc47b033605fc64f8852833711ec126822307ca07745b24191827606641758163024e03dc26584c709da144c0bf8169129a23ac1f28b6503b62d420b4c1f3191a243206cc0d9020e058e19787f8820f04ec1e182eb01b602b40a8816308ba0b640834163833225344a183e719aa041a06cc0db0332036408f80ad07ea041c25c815195ba2c1458481a506ca18da08fc26f0fea1f541d88add03b62b1a06cc0d908fe047c137833702870ec4645411f88fe32ba05ec13b033202f43c087ad0e5e15c43cf40bd827600b405e87850e6612243aa40bd827611ec1d8817f09da16a428b80bd09921df205ec47b0276241c12e402d84de1cfc39c85710e8d00060ca806d005a18bc00080ab97de2cb45718b9907562fb2016c195021601b404a802d17de2fd45cf856115cd00b60d0819900ce18bc0ca821b005a0f94297819503320ac4191831904fe02ac033821b082d02ae09d819912fa1e944a28123131500b65728bd117ee00b45f6407982b62fba036c19503320dbc68983bd073e09c400382c500da11fc493406d83320dbc68983bd073e09c409d80070f0e0e6c09382e707fa0eb410d80bd124e16840338c8a808f0134023832305d1011e0c6804d008e238c54b8270808f013409d804703920a541798150808f) (q (ReplayFast.packedGroup 6 0x7600e80b2818f031c0058ae6818f2b0c5728ae3105e061a031c4330851006e23983dd0122062417080cf04be03a403180c7003605341af81b310c902be00487f4814b120c253409f83fe048a03bc0d3045101961128394804f0a9c198400b804e002a027c29705e6037a01ac7fd00d6058a005c035009e002c18e831b0012027c0f6859100ca0b042ac858d0012027c10f82f902be0bac2c94065875a259c4ae87fd1aaa058a027c04f055618bc02782af00160c74004818301b62df2027c00b0c5e0c1c027806515ea0f5c1c780a507e20c0c29a84b280cb0aa4027c00b060e2bdc5818abd0c1e2c1a01ac00b063205da013c3190017002c10e836f02260df4005804f0646002c02780090eea08741b7811302220ac431a82e1033a00d410d802701f500d60048265091e0882008c23f04c60984008400b801216fc1b78d131ab20ef41cf80af02921dd401a8291057e01dc191822100160754032400b8646002c2118120815f0ac40cb800906de0ef41cf8d1305b9023617c872c806b00240ce80090b7e023401a8160811b0c8c00484930eea35642df808d02aa0c2a046c0090eea00241b78149011a0b5a03fc07f09b206840e28b6316963384559407f80fe0d740e1816b17423384574407f839607440b58ad719c22e42005c009064a0c8c005402780120eb40df804f043a08842df836f04360ef443482d500fe0b1c01380af04da04643a040af826221ea013c2c700120eb409a81c1050a0d042ac84c709d205fc124806b015e009a0e0c98f1316083c0be4135858e00241d6841d026a0704201876909b216a405884ed024e01ac0bf41c1930a1ea402e897f01ce07f4058806b04d104d61a081350ab2131c274817f00d6011c057818480ff01fc08380e301da0cb4036407f8012123400481c110261cb43e2880f102e202c12783c7086601fa0e0c009075a0a3c1f781358806114a07dc009009e0874158836f0506044c1be83ad0d8e14ac20e82b9058e04d4035817f09de157c266834101f6039c463413584260114200820c809f04d410e80091ab2013c2478a9717860dec6ab404f826a070413180090eea08741b783bd1a26354c08983a10622108402741c183a6002404f821f024a07b420181c104723004578800317d218345d441d380120494317838f03a20f5a09ac13503a6091c57941358012027c1d6812501ba0b9c244813503da0c6c193818303f2088c17c87fd087e256a111c0d906ae058a10fc96702e70be40b9421d8012095c004832506460b0a0c7c18f0c5d073e01e8b14832f002412b4177801207020b0cccd04ad04261e38967123211ec0844153912a0be40b2413384a607fc14a413190ee100444141198e8e100439f411380120ef4689861081bf0bd408a40dd8aea05da05cc1cf0b5501fe23c8409068e058201ec1130341001605c80050b36158c08f82fb023a017406e8185007a065c1c1807e81bb01740998d50817300142cd811f05f6088c08e821d0436013415182cf030a046428a82f10a02126c25f80b9026212142cd840b049a037406f83bf150610ac0a980a3005e007c1bb836507e6010425184f7043e0d240d2843704f10bc608c8515097e02e4098848519b20abc06f42a3800a166c2a6811f05f6047402e832502e600f415183cb063a015a002c11f05f6086c28d8005009a154c02e4197864a05ca03fc1970139001602e8005030a065c178809c800b047402e84c30a06047c17d89c70172334c24d813301ba00bc00f80a300da0e44109823f039203941ba8223043a062c0cb81a3013a01fc179800485f704740fb81f5030a01340cb809d00ba0bc619282f302e5032e0c581a28003000406541e38002078a0afc00102bd0bae00083d2830700040c14135800204d2174c001071507b600081ec85870004161405980020162114c00104510b9e00084a485bf00042b942db80020ea2105c00104150b660008332838300040e042d780020f6a167c001062d0b1e00083b8858b000416b42218002088215bc001056d0b06000835a8017000400541038002040a15cc00107d904960008124854b00041ef429780020ce20e9c00103a50a5600082a485270004404428f800211d202fc00100bd020e0008082851b000423840c980020322145c0010f190a06000853084fb000468e4271800216f2080c0010201097e0008d5e84bb000462a425980021c0a12bc00107f509560008cc284a700044b9424980021d8a03bc00100ed0676000819c846b0004339422d8002172a111c0010ba5087600085d084270004364420d80021b0a103c0010d5907ce000869683d3000435341e7800219820f2c0010d55078600086e083bb000436f41c980021b920dac0010db106be00086b0835b000433d41a780021a520d1c0010d6d066e00086b28333000436d419580021c220c8c0010e0d06360008704830b000433b417d80021c6a0bbc0010dcd05ce00086fe82db0004366416980021bda0b2c0010d5d058e00086f882b70004385415980021c320a8c0010e31051e00086ee82870004368413f80021a9209dc0010d45049e0008670823f000436b411d80021c8a08bc0010d050456000868e8217000434041078002197a078c0010cfd03b6000869081c7000434640d980021a1206bc0010e3d02ae00086d2813b0004390409b8002) (ReplayFast.packedGroup 6 0x604005802301b6010c5d382e9163500a6014800105620c6416c401b800204cc00d8102800300dc0078001071e109c317400180020224022803703aa052c01c862f0482063c5d581db058102260df80010316091a01cc155007202244324037801e10940c580370302031c00582e717ea2e7c2938bee806f060401b40018302003c21280010116062c01b408b95e6003c000818b0456011404582ab042a023c118823d0231023e05781f50365022e0c582f704e100060c5800d018e0004024c003055a2f8a01fc16f042a06a2007c00f0091005602e83b102a1003e007803f011e0034005825f07ae18bc1008209002a09040518449071e069427b85890115012612c800c807f003c0ce800d10d2096201ac23f008900561eb8241038618ba007c035011e123c217841104c200340c5800f008a00540248335021a302c041862f0016004426c82a1038a2c340ba8b568023074412d400f831600d4247842f082600fc0068203006a023c11f803f001a002c007808302ce00441334015802a0a72050c1890171023e00682fd15e5020600580a080fb071c040406785fe0ec40564035801a07040b582f501ad00be0ce818106ee15ba010c1d5008900360cb817305ce02f4006819d10d2055c01080dd05f208cc09c89f302d1008605e817308f60b9c4958163046605ec6ad400d85ce062c0b980bd02a60fe4006805300ce0422006c18b001a0b9c0058035059601f447180210b9e09dc0178b8f163e05c45d3402f8a5212b4010802f072e010404b8b44806b0b9c05e800b168200d45ff407d85ce02f400580b5155a00d601a82de801b0b9c0c58173017a003411f815302120fe4033c2f9036900360068173008a07b4201821b02e60b9c05e800b00fa16ac2d4850f09da05fc03382cb0566023c01ac2f90069023e0b485af01b1003613180b7029610bc01f800d0822104c15d808e816f091402982e7017a002c19380b705f200d415a8b16816f05cc17380d902c60bac1b040b381662d1a054c0df017102060eb8044802b005414f40538106014c014838080a7014c11f8051052609f424781450b822a5c0db821880a3014409e837d11fe014c11f80450052053c1a5834f0152038406280d30106080c03f4077821e02e406a80ee80a3020414d8053047e0114041829304360164675827d00520a040a7818b04c201541a580b7063203440ec82b105320b340648051017201dc07781a101fe0afc0988c65024503be05c81fd03ce048c06b82230956060a064c23f008a086c033826f041603f40fe825480a3112402881a1018e03bc06483b1016207aa077cbf5173e05745f74051821e07cc13a851f185601440e88baf01de2c22028cb5d00a22e120f9cb7f03a2304a040c053047e0a4c02c80290502053c13080550696312c04082c2821f0ec408741eb830a0bea0f3c0b903fa03a2087c0c903fa207400482f9023903260f382f080a70a4c13e80290502193412e8217195211a422f846b08761704132810f03d606ec1cc837104ca04f4005805303e60cac14d8101052a0a34064823d0372000c05a844f088e036c60e41f38632065a0f3c02d05f21ea4184879c831302340164185902e0be40984127902a049617c812282430c04022410785f200ca06fc2f9005902e60c480330452095c016806b024211f411e8cd4805b079c093800b030a041c0168235047a02e44bb4045808a00cc022821f024a1b1c02281f3054e0b5411e88af01bd07ce022824880eb04a403a412586460492022c303060e01141098433041a0ae41b081f2860f0c0c10983b103e50c0e17c88c70572233c184882a80872764017804285ff048c03580d685b3020c3a282d885fb013c11e82da85f704541d8806c85d30ba403582f18e660ec411442e9830a0ec411a42e782e60ec405e413382660ada172c181033905ce4b3817301790b6e16d82f505ee044a170c03305bb0b940d342db813a0b5e179805c83830bdc179817c801300240e040dd80120372099c0090265006e004801a8003002400042d580120ba20f6c00903d90b0e00482c28067002401942cf80120fa2160c00905b5082e004820a857f002426042b780120ada081c00902050ae600482b8824b002409242af80120f42027c009009d0a560048294850b0024142428d80120a32064c00901910aae00484668553002420e41018012040212fc00904bd0966004825884ab002412a419d8012067211ac00904690a9e00487ce83c300240f042a380121fa214bc00912390a46004874e831b00240c64283801225f213cc009102509ae004898084d30024482425780121e92129c00911350566004815882a300240a841478012051a08ac00902290936004894a84930024465422980121cba111c0091145035e00480d681570024055409d8012027204dc00901350886004888c843f0024469421d80122482107c009113d074e00487c68397002440341b380121f720c4c0090f3d061e0048886830700244c3416b8012262a0b0c0090c29057e0048612829b002449d413580122032098c0091035048e0048818824300243d6411980122532089c00913190446004892481f7002445240e98012264206fc0091191033e0048810815b220c1c6811c809b013442d806b0ff1007600f826b015a0072059cbcb02ea3062003c247000d)))) (q (q (ReplayFast.packedGroup 6 0x11401282f902be05841028220804b08fc1808051004a0be4111402585c20be4035823d16360a440c38b2b03b6277a011c2f9026e088c69884030522008c17a80bc80470c8412980a503e223fc0c3401f82ee0076000819c802f00cc43e82f9040d004e009829b032e04f41be826508c60b8c14d813d0182052407080bf095e312c1aa834b057a02fc20d4013827a0994231829b01c230b405f82590026312c1aa81bb00f9004e1be82e2802300cc32d82f900bd001e004819d000e06840638029064a0604005829b003e00440138093003a004c00b8b2f16322cc4599824303aa0d9426e8377075e0ec41008b270cb20a1a008c0c70046004200fc19d000e00a4212801d165e2c645998365005d005e004801d064a241c0ce80290536011400f815702f213ac27784ed097e133428b801700c20b3c0088a950fe5005e00b80270061007e0ce88690585004e00e819d0052001c59540118016031c5998b2f163200441b48b30802306740c0802f0086007c01e4009864a0c8c0018009050a0094008828f053601f40cf83410ab61404009802b060201140e680b50372036c050402b814200ac24d81b305f203c2015c12501d9004e142828f0682156c280805300fa067c0158237047a011418080a90026136401b803b1626073c42e8b10807701ac056849b023d00de0058288802708dc24c80f501b6004a018c2f90171004e0408aaf00262a92015c0b50372036c05440258012014c008800b004a062c3c140258016173a008c00306460024029800b0536086c11f8045002208242248025005600da012c285051e0d042ac84e9008a009401881d1031601dc1c44031808a062c03b8ab102ea2a62012c00b089207cc0bf802504f600c40e8814116a60e5c55f4031801602cc5d7839716110046004823f008a0c8c001828504360a3c029829b06821564274807f005607f400881ef02ae00c4033817880570a1407c803b065a049c152400980060c641928323051e0a1401f8009017200ac66480470546045409a81d3086a089c05d824b01d6033a023c23d0362155c2ac8505098e010403587e318b60a5a020c1e1194e026a015c02b0362156c2ab85590a92131c020815901ae07840c6840905a2338a020c06b18b60aba015c11505de072a004c00305f2000c192828f007e0ec41768323050a0c640168041199200ac08580ed00e606b421a800880570ec411e83c5080200aa020c199078a01ba01fc00306460a14192828f063200fc01d8041023a015c01681c9081202ec0728047032a0214065404786460a140e48cc9034610e4023404180060c8c14282f9007f04c404e811100d6089407283d8807706140364003864600ec001818b007e0894450805d022609cc4c2403f807e000c491403f8076000c18c8325058e062c4bf805d0226263c3d482a9017600fc02e88a100f6044c1e3806b00a6002c0208045060224240fb85cf1656055c05380f30341010611b81fd165500fe0358053001608fc02280b103fa283c1f28b308077205c001c00303161f1413c847b0632202c19283230e5a20540048433101d0026204804b0a960eea001c3250316000c107815106320a0c05c80bb095609aa001c0090632000c0c5819b02b61024192815b005a02ec23d82b104fe00ec031830e800700241d8823d063201ac192800b000600fc29d8b30807f09840c5800b01060a4c0298ce705020164122805503aa052c1d380d08007002c05a8ba717ce000c3068bfe80130c8c0044017802e00b2008c00b002213640e28b0d16ae05d45b340378016320c06380990bd900c60058449089a00c4012827b0a42308c01b8c19175e05745844037801607145c980cd17bd00c659481c51691009e00b82f9033a000418c8027049a053424180d3120e067400083c100e1009e19f80d30037006c0ce4017833a000400b8151028e0c8c06b8c490a2a152418c80d70776056200bc19d00020c8c013817d004e021c0ce8001002a017432a8016804f06740008323009a009c243819d00020c8c18c8079012a0adc666827f01ed009e0ce80010462286400e851305da13a401b83230aaa064200bc0d3120e0a6c043848906460c640be815b03fe02ec206809f0942041400b80310a2a007c02085490b2a128c254830d085a14fc2bf84b707e20d9401383051a5230e4169812a806f0674434815702f1007600e819d00020c9405c802d00d6023200ec19d00020a6c01b80c7007e01ac034808906460c640a88087045a05f40ad80bb013e005c018801c811300fc01b819d00020c8c18c833f00d6034c0ce81810016051c03c80950812350c1f282c4807f06740008037018e00fc1918097009b045c2aa80ec807f00dc063809701c500de003819c8047025c0164007805206040058023000e091c1f58003006e2ce458d80c3166900de01b8023048e0fac0018007008a00040c0803f076201340fc81fb05d20ca4056403f8016151201bc023048e0fac0018007008a00a40008037007e051c044806b015d0226000829b0302002c59c8b1b0766137201fc0030052000414d818103f207ec05c8343065215a417f8c2113b22c6a01bc11903f207ec05c832901d1008e0008325006e008c0008323007d008e01b800100060c9401181b8806f052c0ea803900020c941918102804702d401480010536) (ReplayFast.packedGroup 4 0x39c1b9828a802f000c01984810842048443680271089004601680010141001e19181768007000c192801e8007000c01c801f0016006400e802f002e09bc11d86448007007c003803905ca007c008800303c600cc0058019183a0be40494003805200ac00140118072006c01c801080070404001825080730c8c00f403783020102018c18100b500be0df86a0805706ac022402982960112001c0910005006600c81bf048d00661918045033a001c0a4801902020a4c0de4019808a06740ea814b0072001c019832509f200640f1401d800e0072013c409017601d200cc0c7012e0062000c007000100960c580028003000405e817305f20c244ae400185ea0004012802680030b6c17e82f505ee003c154800100060074035805304d6039c11781930806011411f830116562c6c0ef8268804f246417b821c804b0004001807b00d604a403284c518b5008e19280070415000e0ce8023004a20940d180fb00060bdc44c40258046009c0128425001e2092013c02300122092011c0290046066c0148027076211ec3e28d55113900a616e8027841e00cc011c023084a001c0074025804a008c17c80fa804b069c04d800705e60592011c023034e026c1d881ad025a08f420081ae8047008c17c81d28047067401182f905ea0c9405e40238046)) (q (ReplayFast.packedGroup 3 0x5dc0118005000e041c43d800b84da09ba002c003004a005c004800f084a0064008800d0026008401a803118ee0014005801d022a06c428680368017002c0a8801503ba0e0c108401180060024007842506560044210801b003a02ac0fb809d0006031c08a8009017a08f40d880490aae00d42828036803b0bcc006401b801e002c0b1814302a207dc1c1801517e90066001801700030024000801905f2013c05e40198ffa0bdc13c4017800600941278033078e001c0bb802301a6005c0f481e503c60a3c210813b040e1024164813e802f00cc17c8023025e01ec0038033078e093c43d848110e621f413780170866) (q (ReplayFast.packedGroup 2 0x40058151000e003c0058001000a0454136802d001a344404e400d80060014003800b0002003c0f888ff0155002e000800b05ae05ca005c007001e001411c84030762002c08d83830019002e0018007001e000400281fd03e200b447f82c102d900060018001000f004400381e5000a05dc00580228023) (ReplayFast.packedGroup 0 0x180070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17958 : (runProg 6 (evenMask 217) (s17958,get4 s17958 0) p17958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h82 h84 h86 h88 h102 h104 h106 h108 h110
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s17958 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5155 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1447,(R Z6164 u74 74),Z1447,Z1447⟩,⟨Z2976,(R (R Z7696 u98 98) u122 122),Z2976,Z2976⟩,(R Z4292 u86 86)⟩,⟨⟨(R u15 Z315 15),(R (R Z5416 u86 86) u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1788,(R (R Z6663 u105 105) u116 116),Z1788,Z1788⟩,(R u63 Z3269 63),(R Z4756 u78 78)⟩,⟨⟨(R u15 Z730 15),(R Z5644 u109 109),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2104 u42 42),(R (R Z6855 u68 68) u122 122),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3575,(R Z4878 u109 109)⟩,⟨⟨Z1129,(R (R Z5863 u109 109) u112 112),Z1129,Z1129⟩,⟨Z2658,(R (R (R Z7136 u74 74) u98 98) u122 122),Z2658,Z2658⟩,Z3828,Z5009⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5323 u86 86) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1504,(R (R Z6292 u83 83) u122 122),Z1504,Z1504⟩,(R u127 Z3063 127),(R Z4456 u112 112)⟩,⟨⟨(R u1 Z411 1),(R (R Z5505 u112 112) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1822,(R (R Z6719 u68 68) u92 92),Z1822,Z1822⟩,Z3328,(R Z4791 u86 86)⟩,⟨⟨(R u79 Z753 79),(R Z5702 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 Z2277 108),(R Z6934 u92 92),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3633,(R Z4902 u126 126)⟩,⟨⟨Z1256,(R Z5970 u68 68),Z1256,Z1256⟩,⟨(R u113 Z2733 113),(R (R (R Z7342 u83 83) u92 92) u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3873,(R Z5049 u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5352 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z6454 u92 92) u98 98),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,Z3182,(R Z4588 u126 126)⟩,⟨⟨(R u79 Z543 79),(R Z5550 u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1923 u109 109),(R (R (R Z6747 u68 68) u74 74) u122 122),(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3437,(R Z4821 u109 109)⟩,⟨⟨(R (R Z810 u78 78) u112 112),(R Z5745 u109 109),(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6999 u98 98),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3703,(R (R Z4948 u86 86) u112 112)⟩,⟨⟨Z1289,(R Z6022 u68 68),Z1289,Z1289⟩,⟨(R u63 Z2808 63),Z7442,(R u63 Z2808 63),(R u63 Z2808 63)⟩,(R Z3988 u86 86),(R (R Z5086 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5379 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1646 88),(R Z6532 u122 122),(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u127 Z3249 127),(R Z4735 u86 86)⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u92 92),Z5602,(R (R (R Z612 u68 68) u74 74) u92 92),(R (R (R Z612 u68 68) u74 74) u92 92)⟩,⟨(R Z2027 u104 104),(R (R Z6818 u68 68) u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3505,Z4846⟩,⟨⟨Z1046,(R Z5781 u109 109),Z1046,Z1046⟩,⟨Z2541,(R Z7096 u74 74),Z2541,Z2541⟩,Z3763,Z4979⟩,⟨⟨Z1364,(R Z6090 u116 116),Z1364,Z1364⟩,⟨Z2860,(R (R Z7631 u116 116) u122 122),Z2860,Z2860⟩,(R Z4104 u109 109),(R (R Z5126 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5171 u78 78) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1478,(R Z6242 u83 83),Z1478,Z1478⟩,⟨(R u63 Z3024 63),(R (R Z7738 u98 98) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4304 u86 86)⟩,⟨⟨(R u79 Z340 79),Z5441,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1799,(R (R Z6670 u105 105) u122 122),Z1799,Z1799⟩,(R u63 Z3273 63),(R Z4762 u78 78)⟩,⟨⟨(R u15 Z738 15),(R (R Z5649 u112 112) u126 126),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2203,(R (R Z6883 u68 68) u122 122),Z2203,Z2203⟩,Z3593,(R Z4882 u126 126)⟩,⟨⟨(R Z1181 u83 83),(R (R Z5868 u109 109) u126 126),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2670 u20 20),(R (R (R Z7171 u74 74) u116 116) u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3842,(R Z5017 u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5334 u86 86),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1510,(R Z6311 u98 98),Z1510,Z1510⟩,Z3093,(R Z4496 u109 109)⟩,⟨⟨(R u65 Z449 65),Z5511,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u40 Z1830 40),(R (R Z6725 u68 68) u105 105),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z3355,(R Z4796 u86 86)⟩,⟨⟨(R u15 Z760 15),(R Z5712 u109 109),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z2288 108),Z6969,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3641,(R Z4909 u78 78)⟩,⟨⟨Z1264,(R (R Z5984 u68 68) u92 92),Z1264,Z1264⟩,⟨(R u113 Z2745 113),(R (R Z7352 u83 83) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3877,(R (R Z5053 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5361 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6472 u92 92) u105 105),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z3200 u46 46),(R Z4676 u109 109)⟩,⟨⟨(R u79 Z551 79),(R Z5578 u109 109),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R Z6781 u68 68) u92 92),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,Z3454,(R Z4825 u126 126)⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R (R Z5749 u112 112) u126 126),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u49 Z2524 49),(R Z7036 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3719,Z4953⟩,⟨⟨Z1295,(R (R Z6028 u68 68) u122 122),Z1295,Z1295⟩,⟨(R u63 Z2821 63),(R Z7486 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z4012,(R Z5104 u78 78)⟩⟩,⟨⟨⟨Z255,(R Z5394 u86 86),Z255,Z255⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6547 u98 98) u105 105),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3253 127),Z4741⟩,⟨⟨(R u15 Z633 15),Z5606,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u40 Z2036 40),(R (R (R Z6828 u68 68) u92 92) u122 122),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3528,Z4851⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z5786,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u49 Z2546 49),(R (R Z7107 u74 74) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3793,(R Z4986 u109 109)⟩,⟨⟨(R Z1390 u92 92),(R (R Z6106 u74 74) u83 83),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2881 u24 24),(R (R Z7642 u92 92) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R Z4140 u78 78),(R Z5135 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5184 u78 78) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1494,(R (R Z6255 u83 83) u98 98),Z1494,Z1494⟩,⟨(R u127 Z3045 127),(R (R (R Z7767 u98 98) u116 116) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4356 u112 112)⟩,⟨⟨(R u79 Z346 79),Z5462,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1812,(R (R Z6706 u116 116) u122 122),Z1812,Z1812⟩,(R u127 Z3299 127),(R Z4766 u78 78)⟩,⟨⟨(R u79 Z744 79),(R Z5659 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2215,(R (R Z6891 u74 74) u98 98),Z2215,Z2215⟩,Z3614,(R (R Z4894 u109 109) u112 112)⟩,⟨⟨(R u88 Z1216 88),(R Z5872 u126 126),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u49 Z2701 49),(R (R Z7320 u83 83) u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3854,(R Z5032 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5341 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1514,(R Z6402 u92 92),Z1514,Z1514⟩,Z3124,(R Z4540 u112 112)⟩,⟨⟨Z471,Z5532,Z471,Z471⟩,⟨(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),(R (R Z6733 u68 68) u74 74),(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116)⟩,Z3375,(R Z4808 u109 109)⟩,⟨⟨(R u15 Z764 15),(R Z5716 u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2319 u46 46),(R Z6980 u92 92),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3661,(R Z4919 u78 78)⟩,⟨⟨Z1273,(R (R Z5991 u68 68) u98 98),Z1273,Z1273⟩,⟨Z2768,(R Z7411 u92 92),Z2768,Z2768⟩,Z3881,(R (R Z5074 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5367 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6488 u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z3232 63),(R Z4704 u109 109)⟩,⟨⟨Z562,Z5584,Z562,Z562⟩,⟨(R u40 Z1983 40),(R (R Z6790 u68 68) u116 116),(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z3460,(R Z4834 u112 112)⟩,⟨⟨Z935,(R Z5763 u109 109),Z935,Z935⟩,⟨(R u113 Z2528 113),(R (R (R Z7065 u74 74) u83 83) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3735,Z4964⟩,⟨⟨Z1304,(R Z6038 u83 83),Z1304,Z1304⟩,⟨(R u127 Z2834 127),(R (R Z7575 u92 92) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4045 u126 126),(R Z5113 u78 78)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5407 u86 86) u126 126),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6562 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3259 127),(R Z4747 u112 112)⟩,⟨⟨(R (R Z669 u78 78) u109 109),Z5614,(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R u40 Z2040 40),(R (R Z6838 u68 68) u122 122),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3536,Z4857⟩,⟨⟨Z1084,(R Z5832 u112 112),Z1084,Z1084⟩,⟨Z2594,(R (R Z7116 u74 74) u92 92),Z2594,Z2594⟩,Z3799,(R Z4990 u126 126)⟩,⟨⟨Z1398,(R (R Z6124 u74 74) u92 92),Z1398,Z1398⟩,⟨(R u49 Z2920 49),(R (R (R Z7651 u92 92) u98 98) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4185 u78 78) u126 126),(R Z5140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5190 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1499,(R (R Z6284 u83 83) u116 116),Z1499,Z1499⟩,⟨(R u127 Z3056 127),(R (R Z7852 u116 116) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4428⟩,⟨⟨(R u40 Z371 40),(R Z5472 u126 126),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1817,(R (R Z6713 u68 68) u74 74),Z1817,Z1817⟩,Z3319,(R Z4786 u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z5668 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6920 u83 83) u92 92),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3618,(R Z4898 u112 112)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5958 u68 68) u74 74),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u49 Z2719 49),(R (R (R Z7333 u83 83) u92 92) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3863,Z5044⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z5348 u86 86) u112 112),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1518,Z6442,Z1518,Z1518⟩,(R u63 Z3140 63),Z4560⟩,⟨⟨(R u15 Z518 15),(R Z5541 u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1894 u38 38),(R (R (R Z6738 u68 68) u74 74) u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3418,Z4814⟩,⟨⟨(R u15 Z768 15),(R Z5731 u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6990,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3691,(R Z4941 u86 86)⟩,⟨⟨(R Z1283 u81 81),(R (R Z6008 u68 68) u105 105),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u102 Z2782 102),(R Z7432 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3886,(R (R Z5080 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5371 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1606,(R Z6494 u98 98),Z1606,Z1606⟩,(R u63 Z3241 63),(R (R Z4719 u112 112) u126 126)⟩,⟨⟨Z577,Z5595,Z577,Z577⟩,⟨Z1993,(R (R Z6808 u68 68) u98 98),Z1993,Z1993⟩,Z3465,Z4839⟩,⟨⟨Z1025,(R Z5767 u126 126),Z1025,Z1025⟩,⟨(R u113 Z2534 113),(R (R Z7070 u74 74) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3759,Z4969⟩,⟨⟨Z1341,(R Z6062 u98 98),Z1341,Z1341⟩,⟨(R u127 Z2849 127),(R (R Z7594 u98 98) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4060 u86 86),(R Z5121 u78 78)⟩⟩,⟨⟨⟨Z300,(R (R Z5412 u86 86) u112 112),Z300,Z300⟩,⟨(R Z1735 u38 38),(R (R Z6568 u98 98) u122 122),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u63 Z3265 63),(R (R Z4752 u78 78) u86 86)⟩,⟨⟨(R Z694 u46 46),Z5629,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u40 Z2050 40),(R (R Z6846 u68 68) u98 98),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3559,(R Z4864 u112 112)⟩,⟨⟨(R (R Z1097 u18 18) u24 24),(R Z5836 u126 126),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u49 Z2606 49),(R (R Z7127 u74 74) u122 122),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3813,Z5002⟩,⟨⟨Z1406,(R (R Z6146 u74 74) u105 105),Z1406,Z1406⟩,⟨(R u113 Z2953 113),(R (R Z7687 u92 92) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4269 u86 86),(R (R Z5147 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5156 u78 78) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1452,(R (R Z6166 u74 74) u122 122),Z1452,Z1452⟩,⟨Z2978,(R Z7730 u116 116),Z2978,Z2978⟩,(R (R Z4296 u86 86) u109 109)⟩,⟨⟨(R u15 Z318 15),(R (R Z5417 u86 86) u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1796,(R (R Z6664 u105 105) u116 116),Z1796,Z1796⟩,(R u63 Z3270 63),(R Z4757 u78 78)⟩,⟨⟨(R u15 Z731 15),(R (R Z5646 u109 109) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2107 u42 42),(R (R (R Z6871 u68 68) u105 105) u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3579,(R Z4879 u112 112)⟩,⟨⟨Z1148,(R (R Z5864 u109 109) u112 112),Z1148,Z1148⟩,⟨Z2664,(R (R Z7142 u74 74) u116 116),Z2664,Z2664⟩,Z3829,Z5010⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5324 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1506,(R Z6302 u92 92),Z1506,Z1506⟩,Z3068,Z4460⟩,⟨⟨(R u1 Z414 1),Z5506,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u40 Z1824 40),(R Z6720 u68 68),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z3351,(R Z4793 u86 86)⟩,⟨⟨(R u79 Z754 79),(R (R Z5704 u112 112) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6936 u98 98),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3635,(R Z4903 u126 126)⟩,⟨⟨Z1259,(R Z5978 u68 68),Z1259,Z1259⟩,⟨(R u113 Z2738 113),(R (R Z7343 u83 83) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3874,(R (R Z5050 u109 109) u126 126)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5353 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R Z6456 u92 92) u98 98),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,Z3188,(R Z4636 u112 112)⟩,⟨⟨(R u79 Z544 79),(R Z5562 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,Z3439,(R Z4822 u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5746 u109 109) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 Z2509 49),(R Z7006 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3704,(R Z4949 u86 86)⟩,⟨⟨Z1291,(R Z6024 u68 68),Z1291,Z1291⟩,⟨(R u63 Z2811 63),(R Z7444 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3993,(R (R (R Z5087 u78 78) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5380 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1647 88),(R Z6538 u98 98),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u127 Z3250 127),Z4737⟩,⟨⟨Z618,(R Z5603 u109 109),Z618,Z618⟩,⟨(R Z2028 u104 104),(R (R (R Z6819 u68 68) u92 92) u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3506,Z4847⟩,⟨⟨Z1048,(R Z5783 u112 112),Z1048,Z1048⟩,⟨(R u49 Z2542 49),(R (R Z7097 u74 74) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3764,Z4980⟩,⟨⟨Z1366,(R Z6092 u116 116),Z1366,Z1366⟩,⟨(R u40 Z2862 40),(R (R Z7633 u92 92) u98 98),(R u40 Z2862 40),(R u40 Z2862 40)⟩,(R Z4108 u112 112),(R Z5127 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5179 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1479,(R (R Z6246 u83 83) u92 92),Z1479,Z1479⟩,⟨(R u63 Z3025 63),(R Z7739 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4308 u86 86)⟩,⟨⟨(R u79 Z341 79),(R Z5442 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1808,(R (R Z6672 u105 105) u122 122),Z1808,Z1808⟩,(R u63 Z3274 63),(R (R Z4763 u78 78) u109 109)⟩,⟨⟨(R u15 Z741 15),Z5650,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2204,(R (R Z6885 u74 74) u83 83),Z2204,Z2204⟩,Z3595,(R Z4890 u112 112)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R Z5869 u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2671 u20 20),(R (R Z7295 u83 83) u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3843,Z5018⟩⟩,⟨⟨⟨Z88,(R (R Z5336 u86 86) u112 112),Z88,Z88⟩,⟨Z1511,(R Z6326 u105 105),Z1511,Z1511⟩,(R Z3094 u44 44),Z4524⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R Z5517 u112 112),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R u40 Z1831 40),(R (R Z6728 u68 68) u116 116),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3357,(R Z4797 u86 86)⟩,⟨⟨(R u15 Z761 15),(R Z5713 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z6971 u92 92),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,Z3642,(R Z4910 u78 78)⟩,⟨⟨Z1265,(R Z5986 u68 68),Z1265,Z1265⟩,⟨Z2750,(R (R (R Z7359 u83 83) u98 98) u116 116),Z2750,Z2750⟩,Z3878,Z5054⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5362 u86 86) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6482 u92 92) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z3201 u46 46),(R Z4680 u112 112)⟩,⟨⟨(R u79 Z555 79),(R Z5581 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z6782 u68 68),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,Z3455,Z4827⟩,⟨⟨(R u84 (R u82 Z905 82) 84),Z5750,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u113 Z2525 113),(R (R Z7055 u74 74) u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3722,Z4955⟩,⟨⟨Z1298,(R Z6030 u74 74),Z1298,Z1298⟩,⟨(R u63 Z2824 63),(R (R Z7487 u116 116) u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,(R Z4033 u112 112),(R Z5105 u78 78)⟩⟩,⟨⟨⟨Z261,(R Z5395 u86 86),Z261,Z261⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6558 u98 98) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3254 127),Z4743⟩,⟨⟨(R u15 Z634 15),(R Z5607 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u40 Z2037 40),(R (R Z6829 u68 68) u98 98),(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3530,Z4853⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z5787 u126 126),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u49 Z2547 49),(R (R (R Z7108 u74 74) u92 92) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3794,(R Z4987 u112 112)⟩,⟨⟨(R (R Z1392 u83 83) u92 92),(R (R Z6108 u74 74) u83 83),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u88 Z2889 88),(R (R Z7643 u92 92) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R Z4148 u78 78),(R Z5136 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5187 u78 78) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1495,(R (R Z6256 u83 83) u98 98),Z1495,Z1495⟩,⟨(R u127 Z3049 127),(R (R Z7768 u98 98) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4357⟩,⟨⟨Z349,(R Z5463 u126 126),Z349,Z349⟩,⟨Z1813,(R (R Z6707 u116 116) u122 122),Z1813,Z1813⟩,(R (R Z3316 u112 112) u126 126),(R (R Z4767 u78 78) u126 126)⟩,⟨⟨(R u79 Z745 79),Z5660,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 Z2223 108),(R (R Z6895 u74 74) u105 105),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3615,(R Z4895 u109 109)⟩,⟨⟨(R u88 Z1218 88),(R Z5942 u116 116),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u49 Z2706 49),(R Z7330 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3858,Z5033⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5342 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1515,(R Z6404 u92 92),Z1515,Z1515⟩,(R u63 Z3127 63),Z4544⟩,⟨⟨(R Z483 u42 42),(R Z5538 u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1871,(R (R Z6735 u68 68) u74 74),Z1871,Z1871⟩,Z3380,(R Z4809 u112 112)⟩,⟨⟨(R u15 Z765 15),(R Z5728 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2401,(R (R Z6981 u92 92) u122 122),Z2401,Z2401⟩,Z3666,(R (R Z4920 u78 78) u126 126)⟩,⟨⟨Z1274,(R (R Z5992 u68 68) u98 98),Z1274,Z1274⟩,⟨Z2771,(R Z7423 u92 92),Z2771,Z2771⟩,Z3882,(R (R Z5075 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5368 u86 86) u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6490 u92 92) u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z3235 63),(R (R Z4708 u109 109) u126 126)⟩,⟨⟨Z565,(R Z5585 u126 126),Z565,Z565⟩,⟨(R u40 Z1984 40),(R Z6791 u68 68),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3462,Z4835⟩,⟨⟨(R Z940 u20 20),(R Z5764 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u113 Z2530 113),(R (R Z7066 u74 74) u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3739,Z4966⟩,⟨⟨Z1307,(R Z6054 u92 92),Z1307,Z1307⟩,⟨(R u127 Z2840 127),(R Z7576 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4047 u126 126),(R (R Z5114 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u102 Z277 102),(R (R (R Z5408 u86 86) u109 109) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6563 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3261 127),Z4748⟩,⟨⟨Z677,Z5615,Z677,Z677⟩,⟨(R u40 Z2047 40),(R (R Z6839 u68 68) u98 98),(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3538,(R Z4858 u126 126)⟩,⟨⟨Z1085,(R Z5833 u112 112),Z1085,Z1085⟩,⟨(R u49 Z2595 49),(R (R (R Z7117 u74 74) u92 92) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3800,Z4991⟩,⟨⟨Z1400,(R Z6126 u74 74),Z1400,Z1400⟩,⟨(R u49 Z2921 49),(R (R Z7657 u92 92) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4188 u78 78) u126 126),(R (R Z5144 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z5191 u78 78) u126 126),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1500,(R Z6286 u83 83),Z1500,Z1500⟩,(R u127 Z3057 127),Z4432⟩,⟨⟨(R u88 Z382 88),Z5496,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1818,(R (R Z6715 u68 68) u83 83),Z1818,Z1818⟩,Z3320,(R Z4787 u86 86)⟩,⟨⟨(R u79 Z749 79),Z5684,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6921 u83 83),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3619,(R Z4899 u112 112)⟩,⟨⟨(R u88 Z1228 88),(R (R Z5960 u68 68) u74 74),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u113 Z2727 113),(R (R Z7334 u83 83) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3864,Z5045⟩⟩,⟨⟨⟨Z150,(R Z5349 u86 86),Z150,Z150⟩,⟨Z1519,(R Z6448 u122 122),Z1519,Z1519⟩,(R u127 Z3163 127),(R Z4572 u109 109)⟩,⟨⟨(R u15 Z519 15),Z5543,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z1900 102),(R (R Z6739 u68 68) u74 74),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3420,Z4815⟩,⟨⟨(R u79 Z789 79),Z5740,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6991 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3694,(R Z4942 u86 86)⟩,⟨⟨(R Z1285 u81 81),(R (R Z6018 u68 68) u116 116),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u102 Z2791 102),(R (R Z7433 u92 92) u122 122),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3922,(R (R Z5082 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5372 u86 86) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1629,(R Z6510 u105 105),Z1629,Z1629⟩,(R u63 Z3242 63),(R (R Z4720 u112 112) u126 126)⟩,⟨⟨Z579,Z5596,Z579,Z579⟩,⟨Z2016,(R (R Z6815 u68 68) u116 116),Z2016,Z2016⟩,Z3467,Z4841⟩,⟨⟨Z1026,(R Z5775 u112 112),Z1026,Z1026⟩,⟨(R u113 Z2535 113),(R (R Z7079 u74 74) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3760,(R Z4975 u112 112)⟩,⟨⟨Z1343,(R Z6063 u98 98),Z1343,Z1343⟩,⟨(R u127 Z2850 127),(R Z7595 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4072,(R (R Z5123 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5413 u86 86) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1736 u42 42),(R Z6607 u105 105),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u63 Z3266 63),(R Z4753 u78 78)⟩,⟨⟨(R Z695 u46 46),Z5630,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R (R (R Z6847 u68 68) u98 98) u122 122),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,Z3560,Z4865⟩,⟨⟨(R (R Z1098 u18 18) u24 24),(R (R Z5853 u109 109) u112 112),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u49 Z2610 49),(R (R Z7128 u74 74) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3814,Z5004⟩,⟨⟨Z1407,(R (R Z6158 u74 74) u116 116),Z1407,Z1407⟩,⟨(R u113 Z2956 113),(R (R Z7691 u98 98) u105 105),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4271 u86 86),(R Z5149 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5168 u78 78) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1470,(R (R Z6168 u74 74) u122 122),Z1470,Z1470⟩,⟨(R Z2989 u42 42),(R Z7732 u122 122),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4301 u86 86)⟩,⟨⟨(R u15 Z320 15),Z5432,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1797,(R Z6666 u105 105),Z1797,Z1797⟩,(R u63 Z3271 63),(R Z4758 u78 78)⟩,⟨⟨(R u15 Z732 15),(R Z5647 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2108 u42 42),(R (R Z6881 u68 68) u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3589,Z4880⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z5865 u109 109) u112 112) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2668,(R Z7150 u74 74),Z2668,Z2668⟩,Z3830,(R Z5011 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5326 u86 86) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1508,(R Z6304 u92 92),Z1508,Z1508⟩,Z3071,Z4464⟩,⟨⟨(R u1 Z415 1),(R Z5507 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u40 Z1825 40),(R (R Z6721 u68 68) u98 98),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z3352,(R (R Z4794 u86 86) u109 109)⟩,⟨⟨(R u79 Z757 79),(R Z5706 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6943 u116 116),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3637,(R (R Z4905 u78 78) u86 86)⟩,⟨⟨Z1260,(R Z5980 u68 68),Z1260,Z1260⟩,⟨(R u113 Z2739 113),(R (R Z7350 u83 83) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3875,(R Z5051 u112 112)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5359 u86 86) u112 112),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R Z6464 u92 92),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,Z3195,Z4640⟩,⟨⟨(R u79 Z545 79),Z5563,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z6768 u68 68) u83 83),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z3451,Z4823⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5747 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 Z2514 49),(R Z7034 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3716,(R Z4950 u86 86)⟩,⟨⟨Z1292,(R (R Z6026 u68 68) u122 122),Z1292,Z1292⟩,⟨(R u63 Z2814 63),(R (R Z7450 u98 98) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4000,(R (R Z5098 u78 78) u112 112)⟩⟩,⟨⟨⟨Z244,(R (R Z5381 u86 86) u126 126),Z244,Z244⟩,⟨(R Z1655 u92 92),(R Z6539 u98 98),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u127 Z3251 127),Z4738⟩,⟨⟨(R u15 Z621 15),(R Z5604 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2029,(R (R (R Z6826 u68 68) u92 92) u116 116),Z2029,Z2029⟩,Z3517,(R Z4848 u126 126)⟩,⟨⟨Z1065,(R Z5784 u112 112),Z1065,Z1065⟩,⟨(R u49 Z2543 49),(R (R Z7104 u74 74) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3765,Z4981⟩,⟨⟨(R (R Z1388 u83 83) u92 92),Z6094,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u40 Z2871 40),(R (R Z7640 u92 92) u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z4116,(R Z5128 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5180 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1481,(R (R Z6248 u83 83) u92 92),Z1481,Z1481⟩,⟨(R u63 Z3036 63),(R (R Z7740 u98 98) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4328⟩,⟨⟨(R u79 Z343 79),Z5451,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1809,(R Z6702 u116 116),Z1809,Z1809⟩,(R u127 Z3295 127),(R (R Z4764 u78 78) u112 112)⟩,⟨⟨(R u79 Z742 79),(R Z5651 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2212 u44 44),(R Z6888 u74 74),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3596,Z4891⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5870 u112 112) u126 126),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2672 u20 20),(R Z7296 u83 83),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3847,Z5019⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5337 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1512,(R Z6338 u116 116),Z1512,Z1512⟩,(R Z3096 u44 44),Z4532⟩,⟨⟨Z460,Z5518,Z460,Z460⟩,⟨Z1834,(R Z6729 u68 68),Z1834,Z1834⟩,Z3359,(R (R Z4798 u86 86) u126 126)⟩,⟨⟨(R u15 Z762 15),Z5714,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2313,(R (R Z6972 u92 92) u98 98),Z2313,Z2313⟩,Z3649,(R (R Z4917 u78 78) u112 112)⟩,⟨⟨Z1267,(R Z5988 u68 68),Z1267,Z1267⟩,⟨Z2753,(R (R Z7360 u83 83) u98 98),Z2753,Z2753⟩,Z3879,(R Z5055 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5363 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6484 u92 92) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z3202 u46 46),(R Z4692 u126 126)⟩,⟨⟨(R u79 Z556 79),(R Z5582 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1977,(R (R Z6783 u68 68) u98 98),Z1977,Z1977⟩,Z3456,Z4828⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R Z5751 u126 126),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u113 Z2526 113),(R (R (R Z7056 u74 74) u83 83) u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3724,Z4956⟩,⟨⟨Z1300,(R Z6031 u74 74),Z1300,Z1300⟩,⟨(R u63 Z2826 63),(R Z7567 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4036 u112 112),(R (R Z5111 u78 78) u112 112)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5404 u86 86) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6559 u98 98) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3257 127),Z4745⟩,⟨⟨(R u79 Z656 79),Z5609,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z2038 40),(R (R Z6836 u68 68) u116 116),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3531,(R Z4855 u112 112)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z5788 u126 126),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u49 Z2549 49),(R (R Z7110 u74 74) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3795,Z4988⟩,⟨⟨Z1395,(R Z6110 u74 74),Z1395,Z1395⟩,⟨(R u88 Z2900 88),(R (R (R Z7649 u92 92) u98 98) u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R (R Z4176 u78 78) u112 112),(R (R Z5137 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5188 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1496,(R (R Z6272 u83 83) u105 105),Z1496,Z1496⟩,⟨(R u127 Z3050 127),(R Z7794 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4359⟩,⟨⟨Z353,(R Z5469 u112 112),Z353,Z353⟩,⟨Z1814,(R (R Z6708 u116 116) u122 122),Z1814,Z1814⟩,Z3317,(R Z4784 u86 86)⟩,⟨⟨(R u79 Z746 79),Z5661,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 Z2224 108),(R (R Z6898 u74 74) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3616,(R Z4896 u109 109)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),(R Z5954 u68 68),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u49 Z2707 49),(R (R Z7331 u83 83) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3860,Z5034⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5346 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1516,(R Z6410 u98 98),Z1516,Z1516⟩,(R u63 Z3128 63),Z4548⟩,⟨⟨(R Z484 u42 42),Z5539,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1892 u38 38),(R (R (R Z6736 u68 68) u74 74) u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3412,Z4810⟩,⟨⟨(R u15 Z766 15),Z5729,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6982 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3689,(R Z4938 u86 86)⟩,⟨⟨Z1280,(R (R Z6006 u68 68) u105 105),Z1280,Z1280⟩,⟨(R Z2774 u38 38),(R (R Z7424 u92 92) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3883,(R (R Z5077 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5369 u86 86) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6491 u92 92) u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z3237 63),(R Z4712 u112 112)⟩,⟨⟨Z573,(R Z5586 u126 126),Z573,Z573⟩,⟨Z1989,(R (R Z6792 u68 68) u122 122),Z1989,Z1989⟩,Z3463,Z4836⟩,⟨⟨(R Z941 u20 20),Z5765,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u113 Z2531 113),(R (R (R Z7067 u74 74) u83 83) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3756,Z4967⟩,⟨⟨(R u82 Z1319 82),(R Z6056 u92 92),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u127 Z2846 127),(R (R Z7577 u92 92) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4048 u126 126),(R Z5116 u78 78)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R Z5409 u86 86) u109 109),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z6566 u98 98) u122 122),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u127 Z3263 127),Z4749⟩,⟨⟨Z688,(R Z5616 u126 126),Z688,Z688⟩,⟨(R u40 Z2048 40),(R (R (R Z6842 u68 68) u98 98) u105 105),(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z3540,Z4860⟩,⟨⟨Z1086,(R (R Z5834 u112 112) u126 126),Z1086,Z1086⟩,⟨(R u49 Z2597 49),(R (R Z7118 u74 74) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3810,Z5000⟩,⟨⟨Z1401,(R (R Z6130 u74 74) u98 98),Z1401,Z1401⟩,⟨(R u49 Z2926 49),(R (R Z7685 u92 92) u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4256 u86 86),(R Z5145 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5192 u78 78) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1502,(R (R Z6290 u83 83) u122 122),Z1502,Z1502⟩,(R u127 Z3061 127),Z4448⟩,⟨⟨(R u88 Z393 88),(R (R Z5499 u109 109) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u40 Z1819 40),(R Z6716 u68 68),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z3324,(R Z4788 u86 86)⟩,⟨⟨(R u79 Z751 79),(R Z5699 u109 109),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6929 u83 83) u116 116),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3620,(R (R Z4900 u112 112) u126 126)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5966 u68 68) u83 83),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u113 Z2731 113),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3866,(R (R Z5047 u109 109) u112 112)⟩⟩,⟨⟨⟨Z159,(R Z5350 u86 86),Z159,Z159⟩,⟨Z1520,(R Z6450 u92 92),Z1520,Z1520⟩,(R u127 Z3165 127),(R Z4576 u112 112)⟩,⟨⟨(R u15 Z531 15),(R Z5547 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1901 102),(R (R (R Z6745 u68 68) u74 74) u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3433,Z4816⟩,⟨⟨(R u79 Z790 79),(R (R Z5743 u109 109) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6992 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3696,(R Z4944 u86 86)⟩,⟨⟨(R Z1286 u81 81),(R (R Z6019 u68 68) u116 116),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z7434 u98 98),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,(R Z3958 u112 112),(R (R (R Z5084 u78 78) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5374 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1630 u24 24),(R Z6522 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z3247 63),(R Z4732 u126 126)⟩,⟨⟨(R Z588 u44 44),Z5598,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z2024 u104 104),(R Z6816 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3498,(R Z4844 u109 109)⟩,⟨⟨Z1038,(R (R Z5779 u109 109) u112 112),Z1038,Z1038⟩,⟨(R u113 Z2537 113),(R Z7080 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3761,Z4976⟩,⟨⟨Z1345,(R Z6078 u105 105),Z1345,Z1345⟩,⟨(R u127 Z2852 127),(R (R Z7596 u98 98) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4080,(R Z5124 u78 78)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R Z5414 u86 86) u112 112) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6620 u116 116),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u63 Z3267 63),(R Z4754 u78 78)⟩,⟨⟨(R Z697 u46 46),(R Z5631 u126 126),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R (R Z6853 u68 68) u116 116),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,Z3561,Z4866⟩,⟨⟨(R Z1100 u24 24),(R Z5857 u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u113 Z2632 113),(R (R (R Z7134 u74 74) u98 98) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3820,(R Z5007 u109 109)⟩,⟨⟨Z1410,(R (R Z6160 u74 74) u116 116),Z1410,Z1410⟩,⟨(R (R Z2961 u105 105) u122 122),(R (R Z7694 u98 98) u116 116),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩,(R Z4272 u86 86),(R (R Z5153 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5169 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1471,(R Z6234 u83 83),Z1471,Z1471⟩,⟨(R Z2990 u42 42),(R (R Z7735 u98 98) u105 105),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4303 u86 86)⟩,⟨⟨(R u79 Z335 79),Z5440,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1798,(R Z6667 u105 105),Z1798,Z1798⟩,(R u63 Z3272 63),(R Z4760 u78 78)⟩,⟨⟨(R u15 Z737 15),(R Z5648 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2189,(R (R (R Z6882 u68 68) u116 116) u122 122),Z2189,Z2189⟩,Z3591,Z4881⟩,⟨⟨(R u88 Z1158 88),(R Z5866 u109 109),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2669 u20 20),(R (R Z7170 u74 74) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3832,Z5013⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5329 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1509,(R Z6310 u98 98),Z1509,Z1509⟩,Z3086,(R Z4468 u126 126)⟩,⟨⟨(R u65 Z446 65),Z5510,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1828,(R Z6722 u68 68),Z1828,Z1828⟩,Z3353,(R (R Z4795 u86 86) u112 112)⟩,⟨⟨(R u15 Z759 15),Z5709,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6959 u92 92),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3639,(R Z4908 u78 78)⟩,⟨⟨Z1262,(R (R Z5982 u68 68) u92 92),Z1262,Z1262⟩,⟨(R u113 Z2744 113),(R Z7351 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3876,(R Z5052 u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5360 u86 86),Z194,Z194⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R Z6470 u92 92) u105 105),(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,Z3199,(R Z4648 u126 126)⟩,⟨⟨(R u79 Z550 79),(R (R Z5577 u109 109) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1960 102),(R (R Z6777 u68 68) u83 83),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3452,Z4824⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5748 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z7035 u116 116) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3718,(R (R Z4951 u86 86) u126 126)⟩,⟨⟨Z1294,(R (R Z6027 u68 68) u122 122),Z1294,Z1294⟩,⟨(R u63 Z2815 63),(R Z7458 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4008,(R Z5099 u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5393 u86 86) u112 112),Z247,Z247⟩,⟨Z1659,(R (R Z6546 u98 98) u105 105),Z1659,Z1659⟩,(R u127 Z3252 127),Z4740⟩,⟨⟨(R u15 Z622 15),Z5605,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z2035 40),(R (R Z6827 u68 68) u92 92),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3527,Z4849⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z5785 u112 112) u126 126),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u49 Z2544 49),(R Z7105 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3774,Z4983⟩,⟨⟨(R (R Z1389 u83 83) u92 92),(R Z6098 u122 122),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u40 Z2873 40),(R Z7641 u92 92),(R u40 Z2873 40),(R u40 Z2873 40)⟩,(R Z4120 u126 126),(R (R Z5134 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5183 u78 78) u109 109) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1482,(R Z6250 u83 83),Z1482,Z1482⟩,⟨(R u63 Z3037 63),(R (R Z7766 u98 98) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4352 u109 109)⟩,⟨⟨(R u79 Z344 79),Z5454,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1810,(R Z6704 u116 116),Z1810,Z1810⟩,(R u127 Z3297 127),(R Z4765 u78 78)⟩,⟨⟨(R u79 Z743 79),Z5653,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2214 u44 44),(R (R Z6889 u74 74) u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3613,(R Z4893 u126 126)⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5871 u112 112) u126 126),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2673 u20 20),(R Z7305 u83 83),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3848,(R Z5020 u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5339 u86 86) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1513,(R Z6340 u116 116),Z1513,Z1513⟩,(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z4536 u109 109)⟩,⟨⟨Z470,Z5519,Z470,Z470⟩,⟨(R u40 Z1837 40),(R (R Z6730 u68 68) u122 122),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z3372,Z4803⟩,⟨⟨(R u15 Z763 15),Z5715,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2318 u46 46),(R (R Z6979 u92 92) u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3651,(R Z4918 u78 78)⟩,⟨⟨Z1268,(R (R Z5990 u68 68) u98 98),Z1268,Z1268⟩,⟨Z2757,(R (R Z7397 u83 83) u122 122),Z2757,Z2757⟩,Z3880,(R Z5056 u126 126)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5365 u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6486 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z3203 u46 46),(R (R Z4696 u109 109) u112 112)⟩,⟨⟨(R u79 Z557 79),(R (R Z5583 u112 112) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u40 Z1981 40),(R Z6784 u68 68),(R u40 Z1981 40),(R u40 Z1981 40)⟩,Z3458,Z4832⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5752 u126 126),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u113 Z2527 113),(R (R Z7057 u74 74) u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3733,Z4963⟩,⟨⟨Z1301,(R Z6032 u74 74),Z1301,Z1301⟩,⟨Z2829,(R (R Z7568 u92 92) u98 98),Z2829,Z2829⟩,Z4040,(R Z5112 u78 78)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5405 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6560 u98 98) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3258 127),(R Z4746 u109 109)⟩,⟨⟨(R u79 Z658 79),(R Z5613 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z2039 40),(R Z6837 u68 68),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3533,Z4856⟩,⟨⟨(R Z1075 u81 81),(R (R Z5828 u109 109) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R (R Z7115 u74 74) u92 92) u116 116),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3797,Z4989⟩,⟨⟨Z1397,(R (R Z6122 u74 74) u92 92),Z1397,Z1397⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7650 u92 92) u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R Z4184 u78 78),(R Z5138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5189 u78 78) u112 112) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1497,(R (R Z6282 u83 83) u116 116),Z1497,Z1497⟩,⟨(R u127 Z3051 127),(R (R Z7795 u116 116) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4368 u126 126)⟩,⟨⟨(R u40 Z366 40),Z5471,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1815,(R Z6710 u122 122),Z1815,Z1815⟩,Z3318,(R Z4785 u86 86)⟩,⟨⟨(R u79 Z747 79),(R Z5662 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2241 u105 105),(R Z6899 u74 74),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3617,(R (R Z4897 u109 109) u126 126)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R Z5956 u68 68),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u49 Z2712 49),(R (R Z7332 u83 83) u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3861,(R Z5035 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5347 u86 86) u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1517,(R Z6438 u116 116),Z1517,Z1517⟩,(R u63 Z3139 63),(R Z4552 u126 126)⟩,⟨⟨Z512,Z5540,Z512,Z512⟩,⟨(R Z1893 u38 38),(R (R Z6737 u68 68) u74 74),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3417,(R Z4812 u126 126)⟩,⟨⟨(R u15 Z767 15),Z5730,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6989 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3690,(R Z4939 u86 86)⟩,⟨⟨(R Z1282 u81 81),(R (R Z6007 u68 68) u105 105),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2776 u38 38),(R (R Z7431 u92 92) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3885,(R (R Z5078 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5370 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6492 u92 92) u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3238 63),(R Z4716 u112 112)⟩,⟨⟨Z576,Z5587,Z576,Z576⟩,⟨Z1990,(R (R Z6806 u68 68) u92 92),Z1990,Z1990⟩,Z3464,(R Z4837 u126 126)⟩,⟨⟨Z1023,Z5766,Z1023,Z1023⟩,⟨(R u113 Z2532 113),(R Z7069 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3758,Z4968⟩,⟨⟨(R (R (R Z1337 u74 74) u92 92) u122 122),Z6058,(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,⟨(R u127 Z2847 127),(R Z7587 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4052 u78 78),(R Z5117 u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5410 u86 86) u109 109),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z6567 u98 98) u122 122),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z3264,(R Z4750 u126 126)⟩,⟨⟨Z692,(R Z5628 u112 112),Z692,Z692⟩,⟨(R u40 Z2049 40),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3553,(R Z4863 u109 109)⟩,⟨⟨Z1096,Z5835,Z1096,Z1096⟩,⟨(R u49 Z2598 49),(R (R Z7125 u74 74) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3811,(R Z5001 u126 126)⟩,⟨⟨Z1404,(R (R Z6132 u74 74) u98 98),Z1404,Z1404⟩,⟨(R u49 Z2932 49),(R (R (R Z7686 u92 92) u116 116) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4264 u86 86),(R Z5146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5317 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1503,(R (R Z6291 u83 83) u122 122),Z1503,Z1503⟩,(R u127 Z3062 127),(R Z4452 u109 109)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5503 u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1821,(R Z6718 u68 68),Z1821,Z1821⟩,Z3326,(R Z4789 u86 86)⟩,⟨⟨(R u79 Z752 79),(R Z5700 u109 109),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 Z2276 108),(R Z6930 u83 83),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3632,Z4901⟩,⟨⟨Z1235,(R (R Z5968 u68 68) u83 83),Z1235,Z1235⟩,⟨(R u113 Z2732 113),(R (R Z7341 u83 83) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3868,(R Z5048 u109 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5351 u86 86) u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1527,(R Z6452 u92 92),Z1527,Z1527⟩,(R (R Z3175 u109 109) u126 126),Z4580⟩,⟨⟨(R u79 Z539 79),Z5548,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1913,(R (R Z6746 u68 68) u74 74),Z1913,Z1913⟩,Z3434,Z4818⟩,⟨⟨(R u79 Z792 79),(R Z5744 u109 109),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6998 u98 98) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3697,(R (R Z4947 u86 86) u109 109)⟩,⟨⟨Z1288,(R (R Z6020 u68 68) u116 116),Z1288,Z1288⟩,⟨Z2806,(R Z7441 u116 116),Z2806,Z2806⟩,Z3976,(R (R Z5085 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5378 u86 86) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1631 u24 24),Z6526,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z3248 127),(R Z4733 u78 78)⟩,⟨⟨(R Z590 u44 44),Z5600,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z2025 u104 104),(R (R Z6817 u68 68) u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3503,(R Z4845 u112 112)⟩,⟨⟨Z1039,(R Z5780 u109 109),Z1039,Z1039⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7095 u74 74) u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3762,Z4977⟩,⟨⟨Z1349,(R Z6079 u105 105),Z1349,Z1349⟩,⟨Z2859,(R Z7630 u116 116),Z2859,Z2859⟩,Z4084,(R Z5125 u78 78)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z5415 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1765,(R (R Z6662 u105 105) u116 116),Z1765,Z1765⟩,(R u63 Z3268 63),(R Z4755 u78 78)⟩,⟨⟨(R u15 Z726 15),(R (R Z5643 u109 109) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 (R Z2056 u38 38) 40),(R Z6854 u68 68),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,Z3572,(R Z4867 u126 126)⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R (R Z5859 u112 112) u126 126),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z7135 u74 74) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3823,(R Z5008 u112 112)⟩,⟨⟨Z1413,(R Z6162 u74 74),Z1413,Z1413⟩,⟨Z2966,(R Z7695 u98 98),Z2966,Z2966⟩,(R Z4276 u86 86),(R Z5154 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17958 ok17958)
