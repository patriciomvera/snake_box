import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s17535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100059182432272) (lf 57349) (lf 57349)) (node (lf 31339638579221) (lf 882810541734133802) (lf 31339638579221) (lf 31339638579221)) (lf 135804116164807) (lf 68726792364093)) (node (node (lf 11745222795) (lf 9150512887853136592924) (lf 11745222795) (lf 11745222795)) (node (lf 35738221977629) (lf 1004423676470984774) (lf 35738221977629) (lf 35738221977629)) (lf 1990887) (lf 3391773)) (node (node (lf 1286173) (lf 1080969471201902644) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 97867675353126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15772246187) (lf 3244397)) (node (node (lf 100616656707719) (lf 981902372551442508) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302231057) (lf 16375513176) (lf 5302231057) (lf 5302231057)) (lf 112434676557187077582389332) (lf 138546787147828))) (node (node (node (lf 4630683653) (lf 981894675969933328) (lf 4630683653) (lf 4630683653)) (node (lf 135802102669491) (lf 13154902084) (lf 135802102669491) (lf 135802102669491)) (lf 12765696388745191309338) (lf 14093889000144529899582)) (node (node (lf 14161207443) (lf 9298023796645367906344) (lf 14161207443) (lf 14161207443)) (node (lf 139100905906333) (lf 134155384815704) (lf 139100905906333) (lf 139100905906333)) (lf 1908965) (lf 3162419)) (node (node (lf 121508719730837) (lf 9150449851752004452406) (lf 121508719730837) (lf 121508719730837)) (node (lf 7047028805) (lf 828755795830571050) (lf 7047028805) (lf 7047028805)) (lf 1135037413930598572) (lf 3416479)) (node (node (lf 1515689) (lf 9298239993616737894484) (lf 1515689) (lf 1515689)) (node (lf 50033618214931) (lf 8707746009480191049784) (lf 50033618214931) (lf 50033618214931)) (lf 8121147479) (lf 1135014320964337722))) (node (node (node (lf 1138699) (lf 981902372551442448) (lf 1138699) (lf 1138699)) (node (lf 66524816023605) (lf 16376127604) (lf 66524816023605) (lf 66524816023605)) (lf 6241820701) (lf 9445859000902036996286)) (node (node (lf 1237015) (lf 9298275998224501112872) (lf 1237015) (lf 1237015)) (node (lf 96718788228421268288241696) (lf 129751768203276) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16577798375) (lf 3178821)) (node (node (lf 1269903) (lf 9150566947541339553850) (lf 1269903) (lf 1269903)) (node (lf 5167996997) (lf 134152767569976) (lf 5167996997) (lf 5167996997)) (lf 62129856946281) (lf 109964249595920)) (node (node (lf 59926403964941) (lf 1004393986301149204) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 8560280149878373056580) (lf 46734814781461) (lf 46734814781461)) (lf 66528305946681) (lf 117660831105100))) (node (node (node (lf 42333143965709) (lf 7379562406379015110684) (lf 42333143965709) (lf 42333143965709)) (node (lf 103916399648939) (lf 1099000916973879352) (lf 103916399648939) (lf 103916399648939)) (lf 1827023) (lf 1157563659344281792)) (node (node (lf 1515681) (lf 9150512897748741242926) (lf 1515681) (lf 1515681)) (node (lf 1630403) (lf 103364025614356) (lf 1630403) (lf 1630403)) (lf 108807751456828358694338600) (lf 3178841)) (node (node (lf 1581217) (lf 9150539933640156676168) (lf 1581217) (lf 1581217)) (node (lf 59929625468997) (lf 134153572876356) (lf 59929625468997) (lf 59929625468997)) (lf 16846332147) (lf 1116999920441557020)) (node (node (lf 1071961176664227982) (lf 1004400584578973734) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 117112149942421) (lf 8389615675) (lf 1117010368419266646)))) (node (node (node (node (lf 155655) (lf 131948911951888) (lf 155655) (lf 155655)) (node (lf 64324987412501) (lf 945860936517435434) (lf 64324987412501) (lf 64324987412501)) (lf 1108007568553853078) (lf 141304224719069)) (node (node (lf 13892968591) (lf 8043744272225569259548) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311901) (lf 122609103208522) (lf 68723839311901) (lf 68723839311901)) (lf 1990851) (lf 3359007)) (node (node (lf 51131384569869) (lf 1135017065582231604) (lf 51131384569869) (lf 51131384569869)) (node (lf 7896134315035445444742) (lf 127554489745446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 68727060930637) (lf 3285391)) (node (node (lf 1035923583082487942) (lf 1117012562409111628) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 647185) (lf 129757942218856) (lf 647185) (lf 647185)) (lf 112434676543674628493180980) (lf 107214598144054))) (node (node (node (lf 1237127) (lf 116553870311440) (lf 1237127) (lf 1237127)) (node (lf 7010591510958326464662) (lf 14966931530) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 120410684874907) (lf 2105567)) (node (node (lf 7748434236364146507923) (lf 9150485872852442087464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135011022429847708) (lf 1099008066416705644) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16443547845) (lf 3424567)) (node (node (lf 8117414157133615939732) (lf 954863182198439990) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15638012101) (lf 101167015591986) (lf 15638012101) (lf 15638012101)) (lf 7449731119) (lf 3359103)) (node (node (lf 90068884532266470469812234) (lf 122608700391487) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056162730178) (lf 9003074058645175894072) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16712130791) (lf 1080971125838446656))) (node (node (node (lf 9597722763) (lf 7084306414808068325404) (lf 9597722763) (lf 9597722763)) (node (lf 12953526455) (lf 1004411580500721714) (lf 12953526455) (lf 12953526455)) (lf 68725718556701) (lf 8658067521)) (node (node (lf 1499287) (lf 9298059827641410191404) (lf 1499287) (lf 1499287)) (node (lf 141300197728441) (lf 8117396131735627300876) (lf 141300197728441) (lf 141300197728441)) (lf 16040911015) (lf 3293509)) (node (node (lf 1564823) (lf 954868679756578880) (lf 1564823) (lf 1564823)) (node (lf 51132458688581) (lf 12617187388) (lf 51132458688581) (lf 51132458688581)) (lf 141303419347177) (lf 117660831105040)) (node (node (lf 15906218155) (lf 1004400583371014164) (lf 15906218155) (lf 15906218155)) (node (lf 51133264076821) (lf 9003074065242245660740) (lf 51133264076821) (lf 51133264076821)) (lf 113643749955258445950812216) (lf 138551552344140))) (node (node (node (lf 81000834017453136398098442) (lf 9298023790048298139676) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 138001260109995) (lf 1004411581708681284) (lf 138001260109995) (lf 138001260109995)) (lf 1056857) (lf 3285391)) (node (node (lf 6107144219) (lf 9298276001523035996206) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115943860034904130) (lf 115458653700116) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 136905372803301) (lf 3514795)) (node (node (lf 1409192) (lf 9298276015816687157320) (lf 1409192) (lf 1409192)) (node (lf 5302214727) (lf 129755660517446) (lf 5302214727) (lf 5302214727)) (lf 16577880243) (lf 1116999921246863400)) (node (node (lf 63225878454323) (lf 1004411579695415334) (lf 63225878454323) (lf 63225878454323)) (lf 134705007206549) (lf 16980599003) (lf 1117024662070427760)))) (node (node (node (node (lf 1204359) (lf 954865381221548048) (lf 1204359) (lf 1204359)) (node (lf 64325524299797) (lf 1062972119015325738) (lf 64325524299797) (lf 64325524299797)) (lf 5973385289) (lf 139104664395965)) (node (node (lf 3422724115) (lf 92364077432872) (lf 3422724115) (lf 3422724115)) (node (lf 106115557187741) (lf 115461539430482) (lf 106115557187741) (lf 106115557187741)) (lf 7852597349) (lf 3375401)) (node (node (lf 121506572230805) (lf 131948912148532) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 846767995316830246) (lf 1646665) (lf 1646665)) (lf 110016382146554406048989228) (lf 3252619)) (node (node (lf 57728185999399) (lf 7896161339924160348238) (lf 57728185999399) (lf 57728185999399)) (node (lf 925773) (lf 8117459203021131530290) (lf 925773) (lf 925773)) (lf 139104933028053) (lf 1116999922186387510))) (node (node (node (lf 13355835527) (lf 138546787221520) (lf 13355835527) (lf 13355835527)) (node (lf 1515577) (lf 1564760) (lf 1515577) (lf 1515577)) (lf 9224371956382669815962) (lf 2056415)) (node (node (lf 10182981059645553156114) (lf 1116985074618302504) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 516151) (lf 101164465455116) (lf 516151) (lf 516151)) (lf 7449944167) (lf 3440955)) (node (node (lf 221207) (lf 1135007169977614390) (lf 221207) (lf 221207)) (node (lf 58829979639883) (lf 127555295051826) (lf 58829979639883) (lf 58829979639883)) (lf 16175194287) (lf 3506559)) (node (node (lf 102815948431499) (lf 1004403881369075724) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 891816086218522684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577880247) (lf 963880284506996808))) (node (node (node (lf 11476787339) (lf 864776894657495068) (lf 11476787339) (lf 11476787339)) (node (lf 12953526441) (lf 1004423675128807474) (lf 12953526441) (lf 12953526441)) (lf 138553297944788) (lf 8657969217)) (node (node (lf 12282159239) (lf 8855256906177794457646) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231151776) (lf 7453367388276404027404) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1908841) (lf 3260743)) (node (node (lf 8191210140627507527822) (lf 927851479636213832) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688525) (lf 134153036005436) (lf 51132458688525) (lf 51132458688525)) (lf 140753663541484) (lf 138551552344080)) (node (node (lf 15906218125) (lf 1004418175557320724) (lf 15906218125) (lf 15906218125)) (node (lf 64327672045637) (lf 1044950569250914386) (lf 64327672045637) (lf 64327672045637)) (lf 9445854497302812360888) (lf 1117005970372755534))) (node (node (node (lf 94568470126730) (lf 9298059818845317169180) (lf 94568470126730) (lf 94568470126730)) (node (lf 9224227823600260169882) (lf 1004423676336767044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 942187) (lf 3260685)) (node (node (lf 12550643867) (lf 1080963973643681844) (lf 12550643867) (lf 12550643867)) (node (lf 1026937276696404162) (lf 129752305074196) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9150634525732254580904) (lf 3309923)) (node (node (lf 1867948) (lf 1080977167783411788) (lf 1867948) (lf 1867948)) (node (lf 131405532717199) (lf 129755928952906) (lf 131405532717199) (lf 131405532717199)) (lf 2007157) (lf 107214597963828)) (node (node (lf 102816619585683) (lf 1062972118746890278) (lf 102816619585683) (lf 102816619585683)) (lf 1098995421161226388) (lf 16846119099) (lf 900805692213133328)))) (node (node (node (node (lf 1597587) (lf 1116998268757737488) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 12819300408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1794139) (lf 9445872513900345000124)) (node (node (lf 10403094675) (lf 819747496258879528) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021021) (lf 1099000918718709842) (lf 139100906021021) (lf 139100906021021)) (lf 7852564549) (lf 3309867)) (node (node (lf 121506840682637) (lf 963886874261880884) (lf 121506840682637) (lf 121506840682637)) (node (lf 5973286983) (lf 111062083518506) (lf 5973286983) (lf 5973286983)) (lf 139104396091565) (lf 3539321)) (node (node (lf 1384615) (lf 9150666037728258162766) (lf 1384615) (lf 1384615)) (node (lf 598033) (lf 7748479288848530505784) (lf 598033) (lf 598033)) (lf 1135041812513980628) (lf 963877535123947578))) (node (node (node (lf 1384583) (lf 1117005965339246608) (lf 1384583) (lf 1384583)) (node (lf 35737953558569) (lf 15570821224) (lf 35737953558569) (lf 35737953558569)) (lf 8389369947) (lf 2023615)) (node (node (lf 10537312403) (lf 8855392010868080934952) (lf 10537312403) (lf 10537312403)) (node (lf 1564855) (lf 115458116829196) (lf 1564855) (lf 1564855)) (lf 7449927751) (lf 3408193)) (node (node (lf 1319055) (lf 9298023806540972556346) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 107764488110136) (lf 981897982089117834) (lf 981897982089117834)) (lf 16040911023) (lf 13086654480)) (node (node (lf 1053944578930204810) (lf 122604942458892) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327403610195) (lf 891820484265033796) (lf 64327403610195) (lf 64327403610195)) (lf 9150697582724241866934) (lf 1135017070347386952))) (node (node (node (lf 13624500363) (lf 1134992876326256668) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 1004410481391730744) (lf 1531963) (lf 1531963)) (lf 1135028616763703452) (lf 17249050817)) (node (node (lf 12416376981) (lf 900815588086579246) (lf 12416376981) (lf 12416376981)) (node (lf 581699) (lf 91269397528596) (lf 581699) (lf 581699)) (lf 62129453998121) (lf 3293515)) (node (node (lf 4362346513) (lf 1117002666804346952) (lf 4362346513) (lf 4362346513)) (node (lf 5167947789) (lf 13154058308) (lf 5167947789) (lf 5167947789)) (lf 7852679251) (lf 107212853313564)) (node (node (lf 131403384938639) (lf 1099000914557960212) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785989) (lf 1099005860212703320) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410180968632) (lf 1080980471888609364))) (node (node (node (lf 11544002701) (lf 981870486714155036) (lf 11544002701) (lf 11544002701)) (node (lf 68723839311931) (lf 1099000917779185732) (lf 68723839311931) (lf 68723839311931)) (lf 1925349) (lf 3277077)) (node (node (lf 12550627467) (lf 1080966172666970164) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 882786896731209748) (lf 56630687948871) (lf 56630687948871)) (lf 7181262891) (lf 3228009)) (node (node (lf 88859811120682653817520134) (lf 981901273039798348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998018190) (lf 134154512400466) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 68727597867093) (lf 113262784528436)) (node (node (lf 133053122240658) (lf 1004400584847409194) (lf 133053122240658) (lf 133053122240658)) (lf 65426915254343) (lf 70926889492573) (lf 927833887449874448))))) (node (node (node (node (node (lf 90117) (lf 105557411659792) (lf 90117) (lf 90117)) (node (lf 64325255864371) (lf 1004410480452206634) (lf 64325255864371) (lf 64325255864371)) (lf 1108007568553951430) (lf 114852675792889672658288700)) (node (node (lf 13892706443) (lf 8043735265026314502172) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311925) (lf 1062972120894373958) (lf 68723839311925) (lf 68723839311925)) (lf 1892547) (lf 3440925)) (node (node (lf 33537050976269) (lf 1135012667535654964) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393167559) (lf 103365233573926) (lf 118211393167559) (lf 118211393167559)) (lf 9224444023324234301610) (lf 3260781)) (node (node (lf 127005875364007) (lf 1117010363385823308) (lf 127005875364007) (lf 127005875364007)) (node (lf 647241) (lf 127558113624156) (lf 647241) (lf 647241)) (lf 112434676557187077582389300) (lf 138551552344116))) (node (node (node (lf 1105927) (lf 1080973869248479248) (lf 1105927) (lf 1105927)) (node (lf 101717107859607) (lf 14966882372) (lf 101717107859607) (lf 101717107859607)) (lf 121510733439179) (lf 2105595)) (node (node (lf 12013756563) (lf 900812289551695912) (lf 12013756563) (lf 12013756563)) (node (lf 864795044787617948) (lf 1062972122370768988) (lf 864795044787617948) (lf 864795044787617948)) (lf 16443613413) (lf 3309875)) (node (node (lf 121508719730829) (lf 900819986133090358) (lf 121508719730829) (lf 121508719730829)) (node (lf 57730333745221) (lf 891806190613872682) (lf 57730333745221) (lf 57730333745221)) (lf 7584211023) (lf 3441021)) (node (node (lf 15637881001) (lf 9298276022413756923988) (lf 15637881001) (lf 15637881001)) (node (lf 102158438002440724053245970) (lf 8117513249515194957880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8121147447) (lf 900827140743299136))) (node (node (node (lf 2885787659) (lf 1080981565829988368) (lf 2885787659) (lf 2885787659)) (node (lf 66524279119913) (lf 16376389748) (lf 66524279119913) (lf 66524279119913)) (lf 8389369933) (lf 8658067577)) (node (node (lf 5838921751) (lf 7379562415175108132908) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601568) (lf 134149814779916) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 15638257863) (lf 3195205)) (node (node (lf 1564827) (lf 7822320312737077985344) (lf 1564827) (lf 1564827)) (node (lf 6241755211) (lf 107764756545596) (lf 6241755211) (lf 6241755211)) (lf 70926084186217) (lf 13086851088)) (node (node (lf 59927477723149) (lf 1004396185324437524) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158293) (lf 8707854102468317904964) (lf 64327135158293) (lf 64327135158293)) (lf 66527500640313) (lf 119859854393420))) (node (node (node (lf 42334217707533) (lf 864776895462899740) (lf 42334217707533) (lf 42334217707533)) (node (lf 103916399648923) (lf 1004411581171810364) (lf 103916399648923) (lf 103916399648923)) (lf 761945) (lf 3162371)) (node (node (lf 101165808402580) (lf 9150566940944269787182) (lf 101165808402580) (lf 101165808402580)) (node (lf 1663171) (lf 107762072190996) (lf 1663171) (lf 1663171)) (lf 108807751488355205487591464) (lf 3277145)) (node (node (lf 319523) (lf 9298113886230101524552) (lf 319523) (lf 319523)) (node (lf 51132458639373) (lf 13288276038) (lf 51132458639373) (lf 51132458639373)) (lf 16443662547) (lf 878304193193394216)) (node (node (lf 1466419) (lf 1004403883113906214) (lf 1466419) (lf 1466419)) (lf 134704470319253) (lf 8255135803) (lf 1135024766928781398)))) (node (node (node (node (lf 155659) (lf 136347495333904) (lf 155659) (lf 155659)) (node (lf 33538930286613) (lf 1004418177033715754) (lf 33538930286613) (lf 33538930286613)) (lf 5973401685) (lf 141304224522429)) (node (node (lf 927837190347636870) (lf 9298140883638609985564) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 68723570810909) (lf 1004423676739420234) (lf 68723570810909) (lf 68723570810909)) (lf 1089999768121016514) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 113254932774964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486430125394151096454) (lf 129753513033766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 68727060930605) (lf 3178869)) (node (node (lf 1035927981128999046) (lf 1135026961187029068) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7583948817) (lf 134155988795496) (lf 7583948817) (lf 7583948817)) (lf 112434676557187076642734132) (lf 954870335600754742))) (node (node (node (lf 1368199) (lf 117653516156944) (lf 1368199) (lf 1368199)) (node (lf 9076653869361651925142) (lf 14094426194) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9224371956933029675210) (lf 2105535)) (node (node (lf 1220629) (lf 927833887450169384) (lf 1220629) (lf 1220629)) (node (lf 1135012671898615964) (lf 81373255860236) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 2007269) (lf 3506487)) (node (node (lf 8117414157133615939724) (lf 981884780365316150) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127556839325892) (lf 103366038880306) (lf 127556839325892) (lf 127556839325892)) (lf 16175194347) (lf 3383707)) (node (node (lf 102816082665643) (lf 12818939916) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043744303020015894674) (lf 7305793462074738245692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130775) (lf 109964249628744))) (node (node (node (lf 10403029131) (lf 9297915703657241051164) (lf 10403029131) (lf 10403029131)) (node (lf 12416639145) (lf 1004413779524010034) (lf 12416639145) (lf 12416639145)) (lf 121510733455517) (lf 8658034801)) (node (node (lf 1761431) (lf 954857684640301100) (lf 1761431) (lf 1761431)) (node (lf 869299194305118368) (lf 8707691942095406694412) (lf 869299194305118368) (lf 869299194305118368)) (lf 16577781959) (lf 3342661)) (node (node (lf 1826967) (lf 981890277923455040) (lf 1826967) (lf 1826967)) (node (lf 59928551710789) (lf 120958896275516) (lf 59928551710789) (lf 59928551710789)) (lf 1153054011731837160) (lf 119859854393360)) (node (node (lf 130304812884139) (lf 1004410478975811604) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327403610181) (lf 945864779305205830) (lf 64327403610181) (lf 64327403610181)) (lf 113643749955258445145505848) (lf 963883583041880142))) (node (node (node (lf 81000834017453136196747268) (lf 900805692481929244) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9224227824150620029098) (lf 1004413780731969604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 843877) (lf 3318163)) (node (node (lf 6107389979) (lf 837769590141796404) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 9932832788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905372803273) (lf 3162467)) (node (node (lf 15302230184) (lf 954876376337989708) (lf 15302230184) (lf 15302230184)) (node (lf 61028197556295) (lf 134153707094086) (lf 61028197556295) (lf 61028197556295)) (lf 16846315731) (lf 1135014319756378152)) (node (node (lf 63225878470707) (lf 1004418176765280294) (lf 63225878470707) (lf 63225878470707)) (lf 134704470204565) (lf 16980598971) (lf 1135039060579942512)))) (node (node (node (node (lf 1597575) (lf 1116994970222805008) (lf 1597575) (lf 1597575)) (node (lf 11363716799950966136882) (lf 1099000916034355242) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 8120901717) (lf 139104127525053)) (node (node (lf 5570207763) (lf 954855485616848936) (lf 5570207763) (lf 5570207763)) (node (lf 139101174472891) (lf 122609640079442) (lf 139101174472891) (lf 139101174472891)) (lf 7047258181) (lf 3424553)) (node (node (lf 121506572230797) (lf 136347495530548) (lf 121506572230797) (lf 121506572230797)) (node (lf 4899528773) (lf 97867943788586) (lf 4899528773) (lf 4899528773)) (lf 110016824868412175078228012) (lf 3375481)) (node (node (lf 162731479343142) (lf 9150539936938691559502) (lf 162731479343142) (lf 162731479343142)) (node (lf 630801) (lf 8117477217419641045042) (lf 630801) (lf 630801)) (lf 1135043461982863588) (lf 1135014320695902262))) (node (node (node (lf 11208417415) (lf 954876376337989648) (lf 11208417415) (lf 11208417415)) (node (lf 35737953558581) (lf 1826904) (lf 35737953558581) (lf 35737953558581)) (lf 1810525) (lf 2056383)) (node (node (lf 10182981059645083369476) (lf 1134999473396219944) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516143) (lf 103363488743436) (lf 516143) (lf 516143)) (lf 7986815079) (lf 3506491)) (node (node (lf 10551816850932691550222) (lf 9150566945342316298294) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 99740291179273090748661770) (lf 129754318340146) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040943823) (lf 3539327)) (node (node (lf 129205167038635) (lf 882810539720867852) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 8560181066288524214332) (lf 1744981) (lf 1744981)) (lf 16577781975) (lf 981894683016511560))) (node (node (node (lf 13624270987) (lf 85767007666204) (lf 13624270987) (lf 13624270987)) (node (lf 16711688377) (lf 1062972119552196658) (lf 16711688377) (lf 16711688377)) (lf 121510666338460) (lf 1056833)) (node (node (lf 14429642887) (lf 9150404811357684154414) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231119008) (lf 8707745985290935238668) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 66528037642343) (lf 3293511)) (node (node (lf 2214830097) (lf 954873077803089992) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710733) (lf 108864805060676) (lf 59928551710733) (lf 59928551710733)) (lf 140753663541480) (lf 878294296783290396)) (node (node (lf 1062952877763674252) (lf 122605479329812) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132995510293) (lf 8560280157574954451026) (lf 51132995510293) (lf 51132995510293)) (lf 1153058410315284664) (lf 1135020368882270286))) (node (node (node (lf 10470137994) (lf 927827290380402716) (lf 10470137994) (lf 10470137994)) (node (lf 1548349) (lf 1062957277017636932) (lf 1548349) (lf 1548349)) (lf 942147) (lf 3293453)) (node (node (lf 14698127515) (lf 1135007169977434164) (lf 14698127515) (lf 14698127515)) (node (lf 116561655931074) (lf 134150351650836) (lf 116561655931074) (lf 116561655931074)) (lf 1925227) (lf 3342691)) (node (node (lf 1368103) (lf 1117005965339246668) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 134153975529546) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 68727597867123) (lf 107214866432052)) (node (node (lf 133603213631667) (lf 1099000915765919782) (lf 133603213631667) (lf 133603213631667)) (lf 1098999269653250196) (lf 9298289549712696230074) (lf 954848888546885648)))) (node (node (node (node (lf 106662426919046) (lf 109956263641104) (lf 106662426919046) (lf 106662426919046)) (node (lf 93696104730989123407757334) (lf 14966784056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 51133398278219) (lf 9445872513899808129212)) (node (node (lf 12013707411) (lf 9150404808059149271080) (lf 12013707411) (lf 12013707411)) (node (lf 106115557073053) (lf 122610311200856) (lf 106115557073053) (lf 106115557073053)) (lf 15906709733) (lf 3326251)) (node (node (lf 121508719763613) (lf 1135023662652096564) (lf 121508719763613) (lf 121508719763613)) (node (lf 7047028807) (lf 11409227818) (lf 7047028807) (lf 7047028807)) (lf 1135039063399416036) (lf 3187075)) (node (node (lf 12416524455) (lf 9150548947436481200212) (lf 12416524455) (lf 12416524455)) (node (lf 925713) (lf 8560136028093227171896) (lf 925713) (lf 925713)) (lf 1135043461982748884) (lf 981891933633462330))) (node (node (node (lf 1646727) (lf 1080980466318344208) (lf 1646727) (lf 1646727)) (node (lf 66524816023607) (lf 15571083368) (lf 66524816023607) (lf 66524816023607)) (lf 6241869853) (lf 1958111)) (node (node (lf 14295408787) (lf 9150539916047970631720) (lf 14295408787) (lf 14295408787)) (node (lf 1564847) (lf 9395961868) (lf 1564847) (lf 1564847)) (lf 7986798663) (lf 3440961)) (node (node (lf 1564833) (lf 9298059835337991585850) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 12348751928) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16040714415) (lf 107214597963792)) (node (node (lf 1053944579064422538) (lf 1062972117002059788) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 48933972369429) (lf 8707773037675025088580) (lf 48933972369429) (lf 48933972369429)) (lf 2039929) (lf 113262784528460))) (node (node (node (lf 7453250302387237781643) (lf 7084387479601361141788) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064487979) (lf 1004411580903374904) (lf 33539064487979) (lf 33539064487979)) (lf 138553297895580) (lf 17249018097)) (node (node (lf 1515671) (lf 7896107279136445759534) (lf 1515671) (lf 1515671)) (node (lf 614467) (lf 93468420816916) (lf 614467) (lf 614467)) (lf 66527500509225) (lf 3162451)) (node (node (lf 532513) (lf 9150512912042392404040) (lf 532513) (lf 532513)) (node (lf 7315628109) (lf 120959433146436) (lf 7315628109) (lf 7315628109)) (lf 7852679219) (lf 927848736091652124)) (node (node (lf 855780147877691534) (lf 1004396186532397094) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206611) (lf 1099008059235991640) (lf 134705007206611) (lf 134705007206611)) (lf 2056315) (lf 1117009268907638868))) (node (node (node (lf 3154255887) (lf 1080949679992700956) (lf 3154255887) (lf 3154255887)) (node (lf 33539064504349) (lf 1004413780866187334) (lf 33539064504349) (lf 33539064504349)) (lf 1990885) (lf 3293461)) (node (node (lf 14698111115) (lf 1135009369000722484) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 8117450179329202356244) (lf 47834057990151) (lf 47834057990151)) (lf 15906726091) (lf 3260777)) (node (node (lf 88859811120685952352403462) (lf 1080980466318344268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092016033906830) (lf 14764703832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867061) (lf 116561319460916)) (node (node (lf 133053390676114) (lf 1004403883382341674) (lf 133053390676114) (lf 133053390676114)) (lf 48934106488855) (lf 68727329366109) (lf 1080956277062172688))))) (node (node (node (node (node (lf 155653) (lf 5100699664) (lf 155653) (lf 155653)) (node (lf 33538661834773) (lf 1004411579963850794) (lf 33538661834773) (lf 33538661834773)) (lf 999917328870719638) (lf 114852675792889672121417788)) (node (node (lf 11745222791) (lf 9150539909450900865052) (lf 11745222791) (lf 11745222791)) (node (lf 35738221912093) (lf 1099000917913403462) (lf 35738221912093) (lf 35738221912093)) (lf 1990891) (lf 3490077)) (node (node (lf 51129237020685) (lf 954873077803057204) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 107763280150566) (lf 127008023060679) (lf 127008023060679)) (lf 1941613) (lf 3309933)) (node (node (lf 819750800968704134) (lf 1135024762163740748) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7583948873) (lf 129757136912476) (lf 7583948873) (lf 7583948873)) (lf 112434676557187077582258228) (lf 878304194132918326))) (node (node (node (lf 4765048839) (lf 1135017065582231568) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669479) (lf 13289119814) (lf 135802102669479) (lf 135802102669479)) (lf 121510733439131) (lf 2105591)) (node (node (lf 14161240211) (lf 7822320299542938452008) (lf 14161240211) (lf 14161240211)) (node (lf 1135012671898730668) (lf 1099000919389798492) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 15906676933) (lf 3375413)) (node (node (lf 6936696433977169445004) (lf 7896107283534492270646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490512069) (lf 1044928579018358826) (lf 13490512069) (lf 13490512069)) (lf 7584210991) (lf 3506557)) (node (node (lf 1908905) (lf 9150566962934502342742) (lf 1908905) (lf 1908905)) (node (lf 102158438020455122562727954) (lf 8707854095871248138296) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 7986667575) (lf 107215269232704))) (node (node (node (lf 5033271307) (lf 1117024657037197328) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023593) (lf 882810542271004722) (lf 66524816023593) (lf 66524816023593)) (lf 6241755165) (lf 8658067569)) (node (node (lf 1237139) (lf 900814488574951468) (lf 1237139) (lf 1237139)) (node (lf 11806492703664705568800) (lf 6936804511016068513804) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 15638257831) (lf 3227973)) (node (node (lf 1826971) (lf 9150485886046581620800) (lf 1826971) (lf 1826971)) (node (lf 7315497035) (lf 108864268189756) (lf 7315497035) (lf 7315497035)) (lf 7584194665) (lf 113262784528400)) (node (node (lf 12684992683) (lf 12819005460) (lf 12684992683) (lf 12684992683)) (node (lf 51133264076869) (lf 8707908145663846449220) (lf 51133264076869) (lf 51133264076869)) (lf 113643749955258445950943320) (lf 131954482479180))) (node (node (node (lf 42334217805837) (lf 7822284264148849655836) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001394393267) (lf 122608163684412) (lf 138001394393267) (lf 138001394393267)) (lf 8657805401) (lf 3187075)) (node (node (lf 1269787) (lf 9150666020136072118318) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 108861583835156) (lf 1728707) (lf 1728707)) (lf 108807751488355205353373736) (lf 3391835)) (node (node (lf 352291) (lf 9150548940839411433544) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 120959567364166) (lf 59928551661581) (lf 59928551661581)) (lf 16443662515) (lf 107213658619944)) (node (node (lf 32439284441139) (lf 1004406082137194534) (lf 32439284441139) (lf 32439284441139)) (lf 134705007206597) (lf 16980599027) (lf 1080983770423492698)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791188308672528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524332597) (lf 122606955724842) (lf 64325524332597) (lf 64325524332597)) (lf 5973401673) (lf 139104664527069)) (node (node (lf 2214731789) (lf 819747494782468136) (lf 2214731789) (lf 2214731789)) (node (lf 68723570745373) (lf 1062972121162809418) (lf 68723570745373) (lf 68723570745373)) (lf 1876069) (lf 3522847)) (node (node (lf 85837127663781805736280076) (lf 116553870311476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466154191170060422) (lf 134151559610406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129722466349) (lf 3277173)) (node (node (lf 1035927981531652230) (lf 1117024657037197388) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 630857) (lf 134156257230956) (lf 630857) (lf 630857)) (lf 139104933028083) (lf 963877534855512118))) (node (node (node (lf 1630343) (lf 131948912148496) (lf 1630343) (lf 1630343)) (node (lf 9076653869361651826838) (lf 14966997074) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8191345281055680184474) (lf 2056439)) (node (node (lf 46732801187861) (lf 954855485617045544) (lf 46732801187861) (lf 46732801187861)) (node (lf 532543) (lf 91268860657676) (lf 532543) (lf 532543)) (lf 1876165) (lf 3359035)) (node (node (lf 8117414155484147122316) (lf 1080963973643862070) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 107764085456946) (lf 1663051) (lf 1663051)) (lf 16175194343) (lf 3408255)) (node (node (lf 96218878664843) (lf 14966423564) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929188018558074372242) (lf 7748515319844572790844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16712130743) (lf 927851487487967304))) (node (node (node (lf 11476770955) (lf 7379472334386467536924) (lf 11476770955) (lf 11476770955)) (node (lf 136901614297257) (lf 1004418177570586674) (lf 136901614297257) (lf 136901614297257)) (lf 139103053766813) (lf 1056889)) (node (node (lf 12282159251) (lf 1080959575597154350) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151800) (lf 7305757406889440149516) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577781927) (lf 3162439)) (node (node (lf 1564815) (lf 1135012667535753280) (lf 1564815) (lf 1564815)) (node (lf 42336231399437) (lf 127555966140476) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011731837160) (lf 131954482479120)) (node (node (lf 12684992653) (lf 1004411578487455764) (lf 12684992653) (lf 12684992653)) (node (lf 48933972254741) (lf 1098987168514900038) (lf 48933972254741) (lf 48933972254741)) (lf 136905641238713) (lf 1080977167783411747))) (node (node (node (lf 81000834017453136398098436) (lf 7822320292945868685340) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 9224227824150620029082) (lf 1004418178778546244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 942181) (lf 3326211)) (node (node (lf 10537361555) (lf 864791188308672564) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115941660810297348) (lf 120956211920916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136905372803241) (lf 3195235)) (node (node (lf 15302230184) (lf 963883575726948428) (lf 15302230184) (lf 15302230184)) (node (lf 43435743043599) (lf 13556711498) (lf 43435743043599) (lf 43435743043599)) (lf 16846315699) (lf 927848737165393964)) (node (node (lf 92487031301390908245950482) (lf 122606687289382) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1098999269653364932) (lf 16846315739) (lf 1135043453861691459)))) (node (node (node (node (lf 1204363) (lf 900825483422728208) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 12819251250) (lf 1499191) (lf 1499191)) (lf 8120901705) (lf 9445872513900345131228)) (node (node (lf 5570453523) (lf 1134999473396023336) (lf 5570453523) (lf 5570453523)) (node (lf 103916399599773) (lf 1004423677276291154) (lf 103916399599773) (lf 103916399599773)) (lf 7852630117) (lf 3162411)) (node (node (lf 121508719730843) (lf 138546787221556) (lf 121508719730843) (lf 121508719730843)) (node (lf 48933166964805) (lf 101166478721066) (lf 48933166964805) (lf 48933166964805)) (lf 132507057873069) (lf 3424633)) (node (node (lf 162734700691497) (lf 8855401038958056620110) (lf 162734700691497) (lf 162734700691497)) (node (lf 7583932433) (lf 7231970454783723536440) (lf 7583932433) (lf 7583932433)) (lf 1135043461982863572) (lf 927848738104918074))) (node (node (node (lf 13355901063) (lf 963883575726948368) (lf 13355901063) (lf 13355901063)) (node (lf 31339772813353) (lf 14765514844) (lf 31339772813353) (lf 31339772813353)) (lf 6241869909) (lf 2023663)) (node (node (lf 83418980840616371454885892) (lf 8855364989270316662824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1581247) (lf 107761535320076) (lf 1581247) (lf 1581247)) (lf 7047274567) (lf 3350935)) (node (node (lf 1319067) (lf 7379562422871689527354) (lf 1319067) (lf 1319067)) (node (lf 99740291233316286277107722) (lf 134152364916786) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16040943791) (lf 107212852920336)) (node (node (lf 837765199746654346) (lf 1004410478438940684) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51133264076883) (lf 7748542341442337062972) (lf 51133264076883) (lf 51133264076883)) (lf 16577781943) (lf 1080973874818842696))) (node (node (node (lf 11476885643) (lf 954848888547082268) (lf 11476885643) (lf 11476885643)) (node (lf 16711622825) (lf 1099000916571226162) (lf 16711622825) (lf 16711622825)) (lf 1135028616763703452) (lf 17249050873)) (node (node (lf 14429905047) (lf 8855274920576303972398) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 8707773006888699510796) (lf 1597507) (lf 1597507)) (lf 66528037642313) (lf 3162443)) (node (node (lf 4362346525) (lf 963880277192048712) (lf 4362346525) (lf 4362346525)) (node (lf 6241755205) (lf 111063828348996) (lf 6241755205) (lf 6241755205)) (lf 140753663525096) (lf 878301993364799516)) (node (node (lf 1433647) (lf 1004423673115541524) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 1044956066809086040) (lf 64327672045589) (lf 64327672045589)) (lf 1121531563521933496) (lf 963886881576763476))) (node (node (node (lf 11543879818) (lf 954848888547278876) (lf 11543879818) (lf 11543879818)) (node (lf 35738222026805) (lf 1062972120760156228) (lf 35738222026805) (lf 35738222026805)) (lf 106994141370981130044981282) (lf 3326221)) (node (node (lf 12550627475) (lf 864793387331960884) (lf 12550627475) (lf 12550627475)) (node (lf 125357748953282) (lf 846758099712180244) (lf 125357748953282) (lf 125357748953282)) (lf 7315742795) (lf 3178857)) (node (node (lf 30239724216359) (lf 1135020364117164108) (lf 30239724216359) (lf 30239724216359)) (node (lf 999912930287337614) (lf 14093582418) (lf 999912930287337614) (lf 999912930287337614)) (lf 68727329415221) (lf 109964249595956)) (node (node (lf 102266796662930) (lf 12819185706) (lf 102266796662930) (lf 102266796662930)) (lf 1761367) (lf 2072701) (lf 1116978477548142608)))) (node (node (node (node (lf 1409392645) (lf 927851479636181008) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957927) (lf 12819333180) (lf 101717107957927) (lf 101717107957927)) (lf 67626206978123) (lf 9335178535360133824700)) (node (node (lf 14161191059) (lf 837761894768394280) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472877) (lf 127550328864831) (lf 139101174472877) (lf 139101174472877)) (lf 16443580645) (lf 3359023)) (node (node (lf 103914386137229) (lf 1135039055815114804) (lf 103914386137229) (lf 103914386137229)) (node (lf 57730333745223) (lf 127554758180906) (lf 57730333745223) (lf 57730333745223)) (lf 9298240007368016167084) (lf 3375485)) (node (node (lf 128105521160359) (lf 9150566961834990714964) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 7305793459875714990136) (lf 1728595) (lf 1728595)) (lf 2023543) (lf 1080971125435793466))) (node (node (node (lf 1646761) (lf 1117009263874179088) (lf 1646761) (lf 1646761)) (node (lf 66524279136297) (lf 15839256684) (lf 66524279136297) (lf 66524279136297)) (lf 68725718605853) (lf 1958079)) (node (node (lf 14295474325) (lf 9298113868637915480104) (lf 14295474325) (lf 14295474325)) (node (lf 1581121) (lf 120955675049996) (lf 1581121) (lf 1581121)) (lf 6912794663) (lf 3522881)) (node (node (lf 1826977) (lf 981886979388571706) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 127555697705016) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8855513644349823500462) (lf 107214866432016)) (node (node (lf 1417261) (lf 1098983321835044876) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 945863679793578052) (lf 51132995625029) (lf 51132995625029)) (lf 66528306077785) (lf 116553870311459))) (node (node (node (lf 1155085) (lf 8855274910680699322396) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 122607895248952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1827035) (lf 17249018049)) (node (node (lf 1319061) (lf 9150485876150976970798) (lf 1319061) (lf 1319061)) (node (lf 680003) (lf 97866467393556) (lf 680003) (lf 680003)) (lf 108807751488355205487820872) (lf 3277139)) (node (node (lf 1319069) (lf 7896161336625625464904) (lf 1319069) (lf 1319069)) (node (lf 6241755149) (lf 127556503011396) (lf 6241755149) (lf 6241755149)) (lf 7718199347) (lf 963877533110681628)) (node (node (lf 1071961176664260774) (lf 12819152934) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785941) (lf 9003056064037875679324) (lf 121510330785941) (lf 121510330785941)) (lf 8389615731) (lf 1135023667417153620))) (node (node (node (lf 5301739535) (lf 1116978477548535836) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860085) (lf 1004418178912763974) (lf 68723570860085) (lf 68723570860085)) (lf 1876163) (lf 3326229)) (node (node (lf 14698373275) (lf 900825483422728244) (lf 14698373275) (lf 14698373275)) (node (lf 56630151012359) (lf 945837291514511380) (lf 56630151012359) (lf 56630151012359)) (lf 16040943819) (lf 3309929)) (node (node (lf 100617059377319) (lf 1117009263874179148) (lf 100617059377319) (lf 100617059377319)) (node (lf 647245) (lf 15570108504) (lf 647245) (lf 647245)) (lf 66528305913909) (lf 117660831105076)) (node (node (lf 1089973376620322962) (lf 860290894329774122) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 65426781003847) (lf 68727329366077) (lf 1116985074618007568))))) (node (node (node (node (node (lf 90119) (lf 113254932578320) (lf 90119) (lf 90119)) (node (lf 64325524299827) (lf 1004413778987139114) (lf 64325524299827) (lf 64325524299827)) (lf 1108007568553951382) (lf 139105067049149)) (node (node (lf 13892706439) (lf 9298113862040845713436) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311917) (lf 1004418179181199434) (lf 68723839311917) (lf 68723839311917)) (lf 1925315) (lf 3522845)) (node (node (lf 51131384569877) (lf 963880277192015924) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489772093634) (lf 11140792358) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 68727060930667) (lf 3342701)) (node (node (lf 1035927981531660455) (lf 1080983764853276748) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 925775) (lf 134155183489116) (lf 925775) (lf 925775)) (lf 112434528969722038816768052) (lf 900827140072210486))) (node (node (node (lf 1171591) (lf 113254932774928) (lf 1171591) (lf 1171591)) (node (lf 100617327796375) (lf 14966898758) (lf 100617327796375) (lf 100617327796375)) (lf 138003542139083) (lf 2105583)) (node (node (lf 14161436819) (lf 7896107275837910876200) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898730652) (lf 1099008064269221996) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1941733) (lf 3359031)) (node (node (lf 8117288054694580748428) (lf 9150485880549023481910) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638012103) (lf 1098971775352111146) (lf 15638012103) (lf 15638012103)) (lf 7449927759) (lf 3539325)) (node (node (lf 90068884478223274941366282) (lf 9298276025712291807322) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092909203) (lf 8707908139066776682552) (lf 133605092909203) (lf 133605092909203)) (lf 16712130803) (lf 927848738507571264))) (node (node (node (lf 5033517067) (lf 756690502795198492) (lf 5033517067) (lf 5033517067)) (node (lf 106115288719529) (lf 1004410480989077554) (lf 106115288719529) (lf 106115288719529)) (lf 8389369885) (lf 1056893)) (node (node (lf 1237127) (lf 8043681230626878980140) (lf 1237127) (lf 1237127)) (node (lf 106115557171361) (lf 7231952416195958210572) (lf 106115557171361) (lf 106115557171361)) (lf 16040911047) (lf 3260741)) (node (node (lf 1237135) (lf 9298059838636526469184) (lf 1237135) (lf 1237135)) (node (lf 5167996941) (lf 111063291478076) (lf 5167996941) (lf 5167996941)) (lf 132507192107241) (lf 116561319460880)) (node (node (lf 11611234445) (lf 14966489108) (lf 11611234445) (lf 11611234445)) (node (lf 64327672078421) (lf 9003056050843736145988) (lf 64327672078421) (lf 64327672078421)) (lf 113643749955258445950943288) (lf 136352529055820))) (node (node (node (lf 81000834017446539126980612) (lf 8855301932278463594524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816351084699) (lf 990896933999181884) (lf 102816351084699) (lf 102816351084699)) (lf 6241853473) (lf 3219847)) (node (node (lf 3959660571) (lf 9298239972726016966702) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 111060607123476) (lf 1613893) (lf 1613893)) (lf 136905372803303) (lf 3318163)) (node (node (lf 417827) (lf 9150566955237920948296) (lf 417827) (lf 417827)) (node (lf 59929625468941) (lf 127556637229126) (lf 59929625468941) (lf 59929625468941)) (lf 16577880275) (lf 963877533915988008)) (node (node (lf 32439150206995) (lf 1004410480183771174) (lf 32439150206995) (lf 32439150206995)) (lf 121510330671253) (lf 16980599019) (lf 1117012567442522202)))) (node (node (node (node (lf 1138823) (lf 1116992771199516688) (lf 1138823) (lf 1138823)) (node (lf 64325255864341) (lf 1004423674591936554) (lf 64325255864341) (lf 64325255864341)) (lf 8120901719) (lf 139104664527037)) (node (node (lf 1204243) (lf 864783491727261736) (lf 1204243) (lf 1204243)) (node (lf 106115557187757) (lf 1099000918181838922) (lf 106115557187757) (lf 106115557187757)) (lf 7315726437) (lf 3162407)) (node (node (lf 86322065875085) (lf 119852807847988) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 6936804525309719674918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 110016824881924623630630988) (lf 3309941)) (node (node (lf 1384489) (lf 1135043453861691468) (lf 1384489) (lf 1384489)) (node (lf 7583932489) (lf 6936804531906789441586) (lf 7583932489) (lf 7583932489)) (lf 139104933028069) (lf 1080971125167358006))) (node (node (node (lf 11208351879) (lf 136347495530512) (lf 11208351879) (lf 11208351879)) (node (lf 9076653868811560468630) (lf 720959) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9224371956933029675162) (lf 2056431)) (node (node (lf 10182981046450943836164) (lf 1080956277062467624) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516155) (lf 97865930522636) (lf 516155) (lf 516155)) (lf 1892455) (lf 3391803)) (node (node (lf 8117414157133615890572) (lf 1116992771199696950) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 50033081294923) (lf 11946098738) (lf 50033081294923) (lf 50033081294923)) (lf 16175194319) (lf 3441023)) (node (node (lf 129204361732267) (lf 860288693293219852) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206032956583854226) (lf 7453376421863937851452) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577880279) (lf 954873085252239432))) (node (node (node (lf 13624254603) (lf 837755296490618908) (lf 13624254603) (lf 13624254603)) (node (lf 16711622839) (lf 122607492595762) (lf 16711622839) (lf 16711622839)) (lf 139103053717661) (lf 8658034753)) (node (node (lf 14429642899) (lf 1135002771930906670) (lf 14429642899) (lf 14429642899)) (node (lf 9445602264933595545760) (lf 7748479264659274694668) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15503777959) (lf 3211591)) (node (node (lf 1826959) (lf 9298113881832055013440) (lf 1826959) (lf 1826959)) (node (lf 59929625469003) (lf 129754989428796) (lf 59929625469003) (lf 59929625469003)) (lf 132507124990184) (lf 136352529055760)) (node (node (lf 15906349229) (lf 1004413777510744084) (lf 15906349229) (lf 15906349229)) (node (lf 64327403610133) (lf 1044946171204403274) (lf 64327403610133) (lf 64327403610133)) (lf 1153058410315284712) (lf 1080977173353726030))) (node (node (node (lf 95118293049483) (lf 8043681221830785957916) (lf 95118293049483) (lf 95118293049483)) (node (lf 9224227824150619963546) (lf 122608700555332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 942183) (lf 3244301)) (node (node (lf 10537361547) (lf 900819985864507444) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115943859833552900) (lf 127553281785876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9150666052579048063144) (lf 3228003)) (node (node (lf 1867944) (lf 981897974504865868) (lf 1867944) (lf 1867944)) (node (lf 113813078204559) (lf 120959835799626) (lf 113813078204559) (lf 113813078204559)) (lf 16309182643) (lf 1116999921649516590)) (node (node (lf 92487031319405306755432466) (lf 1004423674323501094) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 990909030104334484) (lf 16846250203) (lf 1135043458626453624)))) (node (node (node (node (lf 1597579) (lf 954868679756480528) (lf 1597579) (lf 1597579)) (node (lf 31339772796967) (lf 14966734898) (lf 31339772796967) (lf 31339772796967)) (lf 12691900403601495457864) (lf 9445872513900345131196)) (node (node (lf 10134659219) (lf 7084369471799921393704) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021037) (lf 1062972121699680338) (lf 139100906021037) (lf 139100906021037)) (lf 7315693637) (lf 3244331)) (node (node (lf 121506840682645) (lf 1080977167783411764) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259987013) (lf 107763548586026) (lf 57729259987013) (lf 57729259987013)) (lf 132507057823917) (lf 3449251)) (node (node (lf 12416524455) (lf 9150548944137946316878) (lf 12416524455) (lf 12416524455)) (node (lf 925769) (lf 7305757431078695960632) (lf 925769) (lf 925769)) (lf 1117027414004498644) (lf 954870335869190202))) (node (node (node (lf 13356032135) (lf 1080977167783411728) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136309) (lf 14967079004) (lf 66524279136309) (lf 66524279136309)) (lf 6241869901) (lf 2023647)) (node (node (lf 10182981059645553156100) (lf 7896161319033439420456) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1564859) (lf 111060070252556) (lf 1564859) (lf 1564859)) (lf 7047274535) (lf 3375425)) (node (node (lf 1319063) (lf 8855301948771138011194) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 103366441533496) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16040911055) (lf 107213658325008)) (node (node (lf 1053944579064430763) (lf 1004418175020449804) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 48933972369477) (lf 945859281747066940) (lf 48933972369477) (lf 48933972369477)) (lf 16577650871) (lf 1117002671837872200))) (node (node (node (lf 13624369291) (lf 1080949679992504348) (lf 13624369291) (lf 13624369291)) (node (lf 1116998273120780456) (lf 860290895269298232) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 138553297944732) (lf 17249050865)) (node (node (lf 1237141) (lf 9150422825756193669166) (lf 1237141) (lf 1237141)) (node (lf 565315) (lf 990868890010189836) (lf 565315) (lf 565315)) (lf 66528037642281) (lf 3260747)) (node (node (lf 270365) (lf 1080973869248512072) (lf 270365) (lf 270365)) (node (lf 7315497029) (lf 115461874925636) (lf 7315497029) (lf 7315497029)) (lf 1990771) (lf 900827138327379996)) (node (node (lf 11142328850567594819598) (lf 1062972117538930708) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135043605) (lf 1062977062656868440) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315186360) (lf 981901280086278228))) (node (node (node (lf 94568470126730) (lf 963856087936237596) (lf 94568470126730) (lf 94568470126730)) (node (lf 35738222026781) (lf 1098986074036666436) (lf 35738222026781) (lf 35738222026781)) (lf 1892581) (lf 3178773)) (node (node (lf 14698111123) (lf 900822184887795764) (lf 14698111123) (lf 14698111123)) (node (lf 125358554259650) (lf 7748515297854340235284) (lf 125358554259650) (lf 125358554259650)) (lf 7315742763) (lf 3211625)) (node (node (lf 56628540203047) (lf 963886874261880908) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998050958) (lf 129756465823826) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 68727597867109) (lf 13086851124)) (node (node (lf 133053390700723) (lf 14966669354) (lf 133053390700723) (lf 133053390700723)) (lf 48934106587207) (lf 68727732019293) (lf 92364077334544)))) (node (node (node (node (lf 4630618117) (lf 954873077803057168) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957911) (lf 14966816828) (lf 101717107957911) (lf 101717107957911)) (lf 51133398212635) (lf 9445872510601273245884)) (node (node (lf 12013723795) (lf 9150449844055423057960) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472861) (lf 129757338239064) (lf 139101174472861) (lf 139101174472861)) (lf 15638241477) (lf 3522863)) (node (node (lf 121506572181645) (lf 7379562420672666271798) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973286981) (lf 134151828045866) (lf 5973286981) (lf 5973286981)) (lf 1080994218402152620) (lf 3391869)) (node (node (lf 15637749927) (lf 9150666041026793046100) (lf 15637749927) (lf 15637749927)) (node (lf 63228026216531) (lf 8117450199120411656248) (lf 63228026216531) (lf 63228026216531)) (lf 8121147507) (lf 1116999922454822970))) (node (node (node (lf 13423149190) (lf 1135023662652096528) (lf 13423149190) (lf 13423149190)) (node (lf 35737953542185) (lf 15839518828) (lf 35737953542185) (lf 35737953542185)) (lf 8389369941) (lf 1827007)) (node (node (lf 116558702747794) (lf 9150548923247225389096) (lf 116558702747794) (lf 116558702747794)) (node (lf 11806492703664705601592) (lf 127552744914956) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040927463) (lf 3547567)) (node (node (lf 1269911) (lf 1135009369000869946) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 129754720993336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1974385) (lf 107215269134352)) (node (node (lf 59927477723179) (lf 1099000914021089292) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 8117513256112264724548) (lf 64327135158341) (lf 64327135158341)) (lf 66528306077753) (lf 116561319460940))) (node (node (node (lf 24740957921293) (lf 9297996768450533867548) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550600218) (lf 1062972119954849848) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1827031) (lf 17248952513)) (node (node (lf 1515669) (lf 1080959575597350958) (lf 1515669) (lf 1515669)) (node (lf 1614019) (lf 101165002326036) (lf 1614019) (lf 1614019)) (lf 108807456308923179341512744) (lf 3293523)) (node (node (lf 12953329821) (lf 8855392028460266979400) (lf 12953329821) (lf 12953329821)) (node (lf 7315496973) (lf 129755526299716) (lf 7315496973) (lf 7315496973)) (lf 16577896691) (lf 1080971123422527516)) (node (node (lf 1071961176664260750) (lf 14966636582) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319301) (lf 9003074085033454960744) (lf 134704470319301) (lf 134704470319301)) (lf 8389615707) (lf 981902379597906006))) (node (node (node (lf 5301985295) (lf 1134992876326453276) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860061) (lf 122608834773062) (lf 68723570860061) (lf 68723570860061)) (lf 1925351) (lf 3375389)) (node (node (lf 8043618171440365453450) (lf 954868679756480564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 8117513229723985657876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16846250187) (lf 3178861)) (node (node (lf 96218610196615) (lf 1135023662652096588) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583948877) (lf 15838576728) (lf 7583948877) (lf 7583948877)) (lf 68727329169461) (lf 131954482479156)) (node (node (lf 33538930286643) (lf 1004406082405629994) (lf 33538930286643) (lf 33538930286643)) (lf 47834326425623) (lf 68727329235005) (lf 900814488306286608))))))
set_option maxRecDepth 524288 in
private def p17535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba2177c2d705dd0e8e16e83a285ff0b6417f46898d7e1a2235ac6bf0d791a7e35f869e82671ba409946858dd21a12006c6b5001919d635a86748ce71b9c33946df8dce1b7a386c7210e3d1b9639086e48d5f1c8435746ed8e561bb2336c72b0cd91ab639586ac8d4f1cac35347098e121c32371c7090dc519be388866e8d1b1c6c34646638e36198a36dc71b0db5188639986208e531cb431046f18e621882377c72f0c411bb6394862088eb1bbc23a46eb8dda11d2346c6eb08e91a2e378847482671a2c09946898d1a04ca336c68902650036336800c8cc7198c0064c8787ce0bda12ec2af04b9097e157825e866b0b6c19a43a585ba0e9257fc3cd15fd31ce16f8c728a5b0adc2964bf788ba2fda167c2b5059d312622f8c4898c30adc6304c1d8ca63072621c4f9188530961718c24984f15bc6134c2185c63082602c2d7180903ae15780ea897b0b6425e4bf985762fe20eec2bb03b90dee230837a85eb0b7c17a442b88ba10aa179c2df05e50bde16f82f685e30b7c178433f85c60cfa19cc2e306710cde171833686eb11841ba437388c20dca1bcc46106f108b615c822c845f0ae41174271856e09c2135c2b704d50ec617283b087570b941d5430d85c20c32204c45f0811101e22f840684530ae4114422b857208aa44dc2b711350c3e170830e86170b84185430785c20c1a184c2e106110cee171833a867b0b8c19e43af85ca0eba201c45f0805101622f8404859b0ad416642cb856a0b2a218c45d086110be22e842e885b11742164c7185c231c25dec24f177931962538c6487530b941d44c85895605ba14fc15f053d2ff622f8bfc98170ae4605471780420bb2349c7170d251aa638b86a8990714c42a64c8181e204920c3c18708ee05ba63fc58718fb0bb4364870e8d3b024461b46918d3a1a4263dc15f05a131e60b082d098ef19ec3874c75805e31bc0c44c73894a0bda0ecc64103b20542638c037099e0c3a637c0850102006a176c2d705d931b623e816c9847120c0098188977b0ae42d680c904552bf61c88c2295f32bb45a58103157914ae295854a95ef2be41dc83cf07962bda57ccafd07860efc57c4afd95fa0f5c5de43ad85ca0eb2182c0cb060931ae24d84f08d0f1afc343452d8bd609aa295c52d0a56122a634c2b9019208a238ac7170e2930de16b8021016630dc17643ad8ade0eb2633c2e505be0fc2037c0ef00de0492182c45f0b660c142044b7996c22bcc1e08b78875b029c1d64c6583a205b2379c4830026062a136c2b704d91a6e27b804308ea069c37986b50d35318e015818a8753117422f83a889931334264864083db059c0f64c618bd609b2167c659059d317e064822c80f701ec0eb426f856e09ba62ec2b70bd609ba62dc6430af6180a0f0c2bb03c1316615a815f0595315e255817098ab124c2704c538a7214d42454c5187ee105a462c165008606a2435c81b10d6017c4624c3d838230f2627c19704560632626c62d0c46175a625c6450c0531260658406988f0adc2b0856504e12f0e1a8834d1785311600f8c3e9887059402381a8988307340b84c3f892e0bba61ec365092e13dc16b81650086007c0d4869505dd1b2637386c8987712b40b74c398956164a33dc6e70cf530de365867d8d6a19f22f9c47908f617ca44fc4cf113d30d6056810a853f0a7c32c82d0986719241604c3185ae0d5c24b82ea985f12542fe8512985b156c1e78091016607b435086768bcb179432a864098570b84230845f061d30a602381a68d431c6c350451b8916163428d4c27814e0ec210cc2b1043130761568c1c984b013c19c4c2387360e1c413469d8e561a72340c7210d0117962f385e509150b4e15a82d29843013c19e4c1f889a0a8430e4c1d82b60b12075c5e301d60972097c56f014e07e2096c12d026a04ba60cc4751832144a25ec4bd004a0c022ecc39d07d917562ec86250ba9306e2fd83670a25306637f871b0dd5305e27a8510982b13dc0e08510982705840714c1182ba038a607c2eb0a26303636287018e221c02604c5fd0b111a566048694981716dc06a822a98131c6c3604c0781ba035c0a84c05893200841eb82ee980715242a38640980315b42f881fa97ff0f0c04980b497fb16dc06a84068cf31c2433c4bfb827204dc0f0863504592fe629881e097ef17a42174bf5894205aa36ac2e30da9088e11185558066062a2a7c54f0c4e15525f9c4f5069e144a36ac50100b20cea04bc099012e054230fc6a10e361c2a0efc2bb03bd187630e86230c3d0dde23083768da71b9c36946cd8e361b52332c6650d991a5e16f869697e31c6c34a46dd869e2d6a334c6690db91bde27086678cce1bda5f7c4e108de1602367c6670d9d24862de8ac28db312b40b8469789520fac17b41db8576076a335c66b0db11a3e38d868e81a71c4434b40d1896e1382067c0cf01a6006a066c0d1019a006a063c0c7018a006a168c2b505a1227e01b818a91370a440af82d0912f1ab4395871c85870ab4161459b813607e22cac59b08f61652121c243048208cc11f889a8487090c4908235113d090e11b8243112d2fb604d856503f12fae31586290222045c0a84be9827205040954be78c56188c078826c97cb2d3c2a28b4c97c32f841c8839717c70e6c40d4be197c220b41cc895697c30e34411c39310452bfe1db83c515fd) (ReplayFast.packedGroup 6 0x13ec19b4d4d8622352e01683088c9317c407e826e858719242ef82c29a9313d46a0c4971a81351e0b0825305a5322601b8c889a8b196c2eb424b849608b26a1c91309bd34de2e1819109c134be02283511a6d349e12c81fa9a17130c1854aa7873a10cc5534c098bd210aa553c42b08360d444bc4a738a020cf252bc35f0a8a1442504c45108b603cc2184a0189ea1514697467b84223024081870f0cf62ffa4fec4f7038223124dec21d031526ce10e81f8935f032c20248fb86ca0baa479c02d061d233e13f85888f0302542ae83a483df002c0f7471989f6148235ac6b50e31160e33e80b282ef1b2460240b59a4e290415b82b903ee11ec05a8c41135502d669e8d27137a0ae415b81f7090a0aec0fa8015037623ec4e28557011e14144d981fd0c6618ac30b81771402282405a89fc82ef083c27b81770bfa28720bbc9dd02c60ae415d82b5119e240c479878102ee08ec346870b0b0523ee69e89c5056e0ae40fa81f708f6023c68589bd1a4e26cc0fe8a21135e310447d8a2a935f06844d748fb8a0a18cc3158617016a068452b40b587ae008415b82b5042217f460488fb12061c3c13b80b4937b26f451e4a45838e06d24decd15135526ce4de8499092a26cc68a8a72937b0adc15c8a45092e345c4de8d15154d35061778c0d0a2104ee118813a95230f341e08a909a7f023c61b4c09878615646044a4583c6291269ec2b70572337a69dc5bf0b0d34e600a80728e2313dc3884d3788360cd269ac4b50a8a34d221ec06b087a2fca69ac31b09bd340e34c867310a1277668189dc9a6716fc6874d038332340a34ec3d70d3929de2df880a948b0adc15c8a771a2e2912698c04300cd34be1a2851099a333442704d2d89ee1a3205ac67b016934ae27c83329a53065c0b74d27856e0ae468b4d198922082468c46d186020e8c33486d09a4b124427086fb0e12110c2c04d198ab63462691c4eb0b9d348627d8c209a3f003c0394d1d8846308268dc02d061934662de83cf0b0d12a625483e505ed07f615b82b9014e15bc0fe41b5856e0aec0da4d178aca07da68ac4a703a205c242cc27711f52146021806a909f013c039427990a2213c13c88589a2716f440541b5809a06d2178c4a905e1344631586390bad343e18b84b518a934362ae80950745342e15b82b903ee342623d816e9a0b341412b432986520bd2683c55b0b0d04ee0a4813b01c5341631586390b9d340e15c82bb030d0ab614182ac926b0abc2f086ec91ef24d447e827911ed24d613e82831269340613c80c30b4a07941198219055a1a9c35b44ed8cb613b42a64cb58ada32d2302c5e10c09334e00d8c6f19a533fe0b082ca99fb0c8c62a4cfb81ce178412e4cf9852e317267bc29b05a1086e2d280c304351abe357872899eb10e44c44ba9819e10225d3cba9174e17045ef4ba98b7a170c5d44cf38b421722678c0ed0249028605280a102a1222e2218445086e222a41cc39306fa20e2677c2b701e205424c9c0f104dd20f64c98389107933ae4c6839b070e20e265dc53b01120de24ccc299197520761be8393071a20724c6c98d06fa2662422cceb108a0e444174ced81e23182675c39307362632407c233101d33a62b2859699cf02ec00d4cd98a763362672c0bd0251335666a810a980318b4600822a99c707940754ce183ca097266fc09b03e9337606a840899b731bc0f0442d85ca0b8c2164cd9811207824a0c5e10bbe2502667c24705a618943138cce99af32540864cd58d0a1aca669c1ad03bd2f0e0658bc299a3199c3754ccf82fa07840a3822c99330a3c64c4529811214a2666c6750d95244e33386c29017202c1c98912999700a400d4cc988f212142cb4cc183623302663c4a702e133160ae812a995705740924c99993206ac1688135027232aa661c13905a133060f8801a84bf039c12f4cbf81da03bc00d4cbd8196102212fc27f04bd32ee0788c5c997302f40714cb78b5e190265ac5690c8132ce32f82d09963007c0354c8d85123232657c65f18f132b632c8c78993306ac311862704de050464c4cab993218bc137425f8bc2097a654c65f0aa50b0e16186050e1b1c3435c4ca78172006a652c17d045a051c5fc41af835e140a651c0cd0459328632f8c96993f17c42184c9782c2325a64ec5170915326e064822a993306ac0ef4c9784a20b4a64ac6870e4d324e0158188992313140c44c8f894a0bc2646c6490585322e253816a9913133c1864c7f81d210f4210c5df0841317e0ae80bd024d313e06480e2988b2d6c1ac8abc80ef013c03b4c3f86ae2ad2619c0250cc61b02616c029007d30a629881de8a5314ec0ef41d78a52075a5bcc02d007d2bde57b8b78983707340b44c0f851e07ea345c6c90d152fee250816e8053009c01481508de304cc3784bef893231fa5e1c30308111cce053856f03f51cc600880be8e5f180c24a860483b30aec0ec469b82ca1a6a396cc4f0311146e251851a8e570b5c607472189222fba38fc2b918bd1c6e0b38c2c8e23125460d46e986a62f0a159c365188901ee159807a855b0ab461946e785ae30fa35fc4f918511af609d8bfa858b0ab416241a982ca06a20d3c165034d0c0616c830084370ac410d417982c605e20bdc16302f5075e15981d686670b6c19941ef82ce07ba160c2ad05810afe15682be85d70b5c17542e985ae)) (q (ReplayFast.packedGroup 6 0x37c52e42fb803e124c2ec89950d86199c21e82fa8cd7117c23089ed18e229fa307ca3b0c1e12dc25a832e8c1f28ec550801f092617644ca86c30cce18dc31485cf05f6170c06f8a608bb30f441e28aa0887b007c249845d08de12dc25a832f087a0f441f68995133a1b1c21c8d62887b007c22f846107560ecc4ca86c70e1216042fd85ff087a31c45318d53150510f64f88d5313c90cbe22f846113e631c454242fb86c6007c24982d708be117417d8a8f15420f144ca86c10d9a0cbc21e82e5184e0eac52a81670d1a2624198c461066210ec05e8880887b11741f68a99083626721cfc45f08ba357a197c45f08ba11c42ab8d2f1abe2a6217dc01f092618c4314845d07a22654363870905f60fb44ce8439087616044d188850aae156c2ac86190532281c52642fb87a2124c22f845d013a0ec42ab847b0b0217ec2ff816f02e2063c67e8a65039e2a7a000c00d1476117c22e8a8b154a124409582fb076600041978a71069a0bbc3618667073e2a5404e8a9b076216f467e847b0743063c0b7439f9516003417d85d9065f28ec55286290c6e35cc54a85cf153616f434c845f08ba11844d28997065e260a000c3b302560004002801f14e235cc6bd8a9515362a042ac83f7063a1b4217dcaa515160eac54a82fb003e29c421e8a9a85f72a941d58a950ab228ec2488a8b008a183c1cf8c7314e20efc1a6845f08ba11844bb897912d60bbc1d0833105f61b02307c3ab152a2a8c1a98aa5147618a431b85cf15360ee42de897c887b0ee436b439f82ca283c25381c902e104ae22f8461096e12d44f78c711501003651d800d0cd61a5c374812b073e29c217dc6cd05b60bec199439f869a007c51d84931aba2a5402282db08be1174230843d12ee25e44b587bd05de0e7c1d083310d820bee331868d00460bec6c9443d9aba2a541db8a9a82571ba4318812b09261e0421e8d5d078a2a4a21ec3511aba017421e860f152d1e061de8aa682570d446ae805d0c6204f40a2845d14da106c553843f0882262c43c812b0542315a374cd5d00ba2a1c5458a6b06c60ef43748a8d0c1f04f40a2845d12f210e421d897f0c1e21d2374cd5d150e2a2c53583bd06c618c4314845d0a0a362c4bc88cb087210ec4bf8ce310e91b5e22f84611af62644540469987ee35ec540460f8c1e04aa335cd5d00ba04f40a2845d13aa273c09389d1083619ac44183b513a519ae4e789d51aba27443188441154d003600689c689f3199c26e400d8766017451d814f028a0fac1f186e900b627e40068d89038213dc27c8d8f04b2231461e869914da29ac538866b1a5d13e627b848f008605941f183eb076628dc1b384f9150e29ac525855d003e0bbc36086cb0db629ea27cc43d14da106c69786d70cd21e04523443d86ce007c17786c10d961b1436686750e0210f2006ca3b07660fac1f186e913f2010c0b28d8d15362a545458a7105ba13e4249801f069a0bbc36086cb0db6361c6c78a51012a15741d1800d0d1a0fdc0118d93895e30ac5404d8d94760ecc1f583e30dd227e4021816500ba05140a7805b0c62364c5438a8914d6124c00f836305de1b0436586db1b2a11c453d8d8d149529ee1f18a8705ba2a241d98095074600341fb802314f60b846734d958db60b7402181651b0e363c52580950aba0e8c006868d07ee008c2578c2b14f5361e31881451b0d364e318814509f2364c536841b1a5e1b5c33487811b1a291a6c9c4f906a2124c00f82ef0d821b346978a2c9b23096c6214d8f8aca281e04d81fa93f318c40a28a03140e282c5078493003e0d3420d8d750d821b2c36286cd0db619d43808781087a27e45088d8d8aca026c0fd8d879aa609ba374c3e307d60ecc314845f0c6e11746c38d891b1a29bc5368a6b14e2106c37484f5130234bc20786d7131219a42eb824f0f022fb45234d8d946e0b5c15986c50e021b2c33a86c10d9a0d9400f8a3b091e28a421ec04509ea0cd421e8d8b837a315a21ec0450879362651d862908be18dc22e8a8d15462a7c54b8a75069a106c249801f13020bbc20786c113121b6c2eb824f0f022fb45294d878392315a6c2c1a102dd360e4288ccd0dcd1bbe22e8461184917162e287150ddd26461fb83691321092e0cc824a9b03073462b4d7f805a30aa1d4c3a908f60bda6bdc45f08c235ea429c8530876243a6bec3bd12f135ee0168325061135e6306845d07d211426bbc4a5190d35d61a682ee9ae70f841d54d71839e05c2388c1c10e2135be22f845d08c20ce419b8015090a0ec22c1c5830d9535b60f4868c9ad717d42c94d6983a6315a6b3c45d08c20164280833e8c23184422a43ff8aca07ea1fec3ff07fa0db41b586f09a9b117c2308d4c9acb1174230833708f20bda6b1c7090b01358622f845d1ab531de22f845d08c20c1c184847f001e0cfa4cac36305dd26160598c770b1125b622f845d130210e44c2484388be11846b089950712210a41ac4a505e920ae22f846112da20ac1be883492db117c2308389072625b2671c2a10c351abe2f186af19c5358622f8461070e0e6c41a470d82b6194c2ef843905060ab438686029abf02741d846fb8e121bea1d5c45f08ba0eaa4dbc3b307ae0f044df89b71abb158c1d443ab813a0eaa6adc2e5184d3566253816e9aaf048422a4d55839e322a6a9c1cf198d354622e84611a9f) (ReplayFast.packedGroup 6 0x343c25b8a0518e2276a1cfc5fb0b010d4e501801f141e0d9c247846f0aae0cfc1cf818f141632142ac8a4280f71a5c1b68a3b091e059403d847308de155c1cf86d1148632140c783bd14de29b41a986f509c20c4418e8c7714d10ef62ab839f08de123c00f8365067e2a4c2ae8a4f1b1e2a6c1de825918790cfe1918cfd12260baa03dc69706da28ec24786310c5218dc03d86150b9e0cfc224843d0255112616b84f702ca11243468aa515361b041e582b2867f13dc0e08165091e0bec5388a7906ce17ec3f68c1880f713dc0b2848f190a063c19f839f00f629b417d86d705ba0d4c63b86f50622138203dc4f70382010c247801f06ca1c4425884b3096e12d4095866b06460f14175872b187a1b0436585f90bee0abc5f886750c42069c698869f00f50cfe0c784f702ca123c6b3863f0c76053c0a5863708ba118424084850ac6159419f800f18561b5c38884b7096a11d2388c2d709ee059424786eb0892199c67e8a9a8daf29b417d8a6f14d20b74375831d0ded11d64f481df0e5911261b2801f05ae13dc0e0816508ea1a3460c866f0d82214422482b28da313dc0b2848f0dae0b5c368812b152a0efc2ac868b05651b5e27b81c102ca123c53682fb0dae29c234bc36d0d2d1b5e16e83670bf6156460c46979ace28ec34b85bd141a29bc54d86d185ae0f443888c0d05651a5e6b38a3b0d2e28345378aa10382007c1b286d106220c5c63b8a7e8da313dc2dd848f0e5610742fa855718711a5e2dd8a3b091e359c3688a0f14e22a940e084f7003e0d9419184ab0e561a5c6b546d19476170c6b38a43190a1b440d089fa8da332143688c57037a12ac1b38a3b0b76123c0b284f70d2e0e7c2cb8593076617d428986ff0e0a1b241748a6d05f60b741a946d19476170c188831d064631dc0d08b9c8d2f155c511801f0646107627b8165091e0b5c17586c10d8a1a3438084d30a210db602e8a3b0c5218dc25686971aca0f9c2e786d1154a0d9c20e8d8506d910765528145083a317c20f46d18c6e1a5c3148d650b9e18c41f386151ace28ec3688a0f141a0d9c2fd85bd131d1b4634b8d6507ce12b46b98a3b0dae16f43688a928daf18dc34b86290b9e18ec2a6846119d51b462ac82dd09ee07040b2848f0b7a0db454d8d2906ce17ec4f684b718311a5e1f58d648c23000451d89d71ade2a5c30884930d2e29d2308ca3b0002275c6b78a971ace2844368861100ba1174230833709e611e434b8a75003e1b5c36082eb05da0d8c1df8aa315521c1e3078d688daf059436b81bd02e11a5e22e84610672003c19b847f18562a0c23c8a3b0da2184431886291aca1a5c64383b3155218545518c3b153e15640c785bd07ee34944b646f1802a02fa308c45f08c212dc25a86108daf0b745f8868d118a15742ac825914a6363c55446d1862231dc541831d153d0fee6a6831713990d4e27b8bf10d1a27f42ae855904b2291c6c78a78800300044e3835307f6007c51143fb87ce1ba21a9c353147e0fec0de8cc687f700044e38d7707f6288c1ee8a3b092228a45168045069a15641df8d5305de287c36086cb0d8e2fc433a870900d6331c0e489f7188609ec467446588ba114422b83b302020bbc666806a87f70d4c4e38001147e35e45214353938e000451d835307f60fa452143fb891e28a45218c57037a1ba436b8a2308ca28ca1a9c001138e0fec368835314511ba625682f686a728ec247845d09ea0d4c37486750e0e144c61785f51aae287a374c353008a1174035810108a51b5e1a984f5008a1a6622e86cb0d8a19d434c46d187f6271c000845d0386287c090845287f715c451d848f0002271c1ee83b307ce1b440de8a23145228cc51683fb0b7a0c8c2ac86c70d8605a43848667031e160428584e489f313e436146d1945200044e383e7076628ec51183530a8a352234cc70100d6144c22ac1010bea1152233c49308cd18465418c7113e1183e090845d07d218422ecc21713cd119e19082ea87bb0f741d543fb87f611961a6832305d50fee5378a8915422a4c1df8d7486633334175416782ce1a342ae855b13a20f6c4ec400d87f20f944ec89d30ab216f4668400180ba04f40a2800d000227544e7812706610fe622f8461096e12d44e08c7113990cc61a889d9147618a431b89d30b9e16f420f841c85b70c746bd89cc8003003400082db06620fe41a88d730c5218dc22e85cf07f61194233841b076a2672233ca99078e25f2232c41d017a107e21d887c883b11744c443fb86a21174549841b13110fe60068a3b01be0db61b685bf0b7a29721b6caa10b862982198c46315110bee22f8461096e12d44f38c7114d10b6e000800d147618a422f863708c2173c17d8a6b14f229bc1e385bd06da279c198841b05b629b4188831d073e29a424083068663279c0a5845f0c6e11744ce87e707da309c523822f01be24cc10b8a5885b712dc0b185bd09220b6c20d8a6d07560e7c198855708f60fea1b6ca7914de16f41e3849105b626a422f845d08c231c453484b5063a0db41fc841b14da0b9461383ab073e291c198855708f6059c1fdc6eb0cce0e8427043f98296117c31b845d133a1f9c1f68c27073e120406f803d0456318a1b6c45f08ba11844ad896712ca0db41b5846708ca107c20e83fb07f21bc217dc637001a18a42e780011476183c17d85bf0b7a))) (q (q (ReplayFast.packedGroup 6 0x1af245ec08b02a115f62be857b117925a64b489630afa24224cac5df01d2180c64a810a932315fc40548938af615e444949818d5208624b3c73307e1256e030884c92830054008808a92670354117469f87261a7a357c2b10d5d0dd60168374922f0c0c29e48cf81aa08b2465cbf10d31098e0518262918b1b9435c48b598aa244c174480d922e0e244044803901a08dc4014885910a22d245bc0db02a122260278074910b0df44574883806e062241bc83706fa20b22e5c2c10d6a172a131c26303f522060f2863e90fb189c31a85d68b93190c2bd85c88aeb15d434546958d321a541594877852607ea413c5bf17b501b6091807880d3189c31a85ce800701b400180688fdb1a2c60247bd864e00b4685469d84121a723c0c02d06151cb605181f88e27350c1754437812210da076c7130b9102a607680a88d37070434d472b892e1caa38dc4911a750e7e24a839e843b008410e467b892a19ea38bc48f14ad1c46104871a8c23125c3084707803e35d21fcc49307f11bae2478d348daf123c500469983821a62368c65f05a511d61d984748d9f09fc67d415582aa3232159c2d705651afe0b286be857f194c15f400d8156003234fc38911551a6602184f7034d1a5e211833c8d0f025c05f44bf8b6e337224fc4bf09821902194c49f065119ae0af8cf68c7f168c10c461186960ba2307c1a517e917e65e78bd508362f42184c035061100c601881508bef0e341cc8383104d0e5e1cc8397071a20b22abc1a517f5150e65a81fa8a6714cc24544b18caa173a23fc65d1a8d11d61dd83cf079a29e46ae8a6c8893055c0854445868a0da44b843a995360f641d4443d951e359c50944378ab607b21fcc3170e2d0f961f2845f08ba111421d898087cb117c22e8877086e22221efc3f71a190f6e1a789de8783092407143bd881e22da1d5c199007d0bde17b83ab077a29e41e78a6e877b0f5c1e68aa087570eac17b83b31aba29b41e68a9287570bdc1e083bb14dd0bde25683b305ed0db604d80be865f289c230845f18e2277a17dc20f14ed08761e08d74825713442578d7f063a12dc25a812b095e27a40cc816f069e11ec197820f042208241de821d05f50d3e0cc8c84843b18ec0a789e914c608740fc81f7002209840ef818c85f7117c23083e4825712d425b866b096e12d409583ab065d04ae09584b5096e11ac22f845d06da0f6c1a78d5d07be158c1fc82fb07620c8c69f436d86da10f425a84b71af627a40cd8c3a86db0bec191812b087a11241b644658e02143a224c46b012630da1dac11f08a504ae25a84b7076604ac1978d5d076a0f6c1db82fa825712d425b83b9078e0f3c1ed812b07ba271a1dac3b3096a12dc6ae83db076a12a4095443d89a2107618e83fb829604f405580e287cb292463889e087b7117c23089eb18e229f21d5c571096a12dc314863709a20eaa1dec45f08c2296c63889e28757173c689866a86db037c4e3434f87c60eaa19fc21d03ed0c764e3800d863a3454006831d023e18c4314845d08a6115c1f48617039a01e218ec0011359059e0b2848f1a59003600086310c5200340b386150c3612ac62089ac82cf271c006800102ce26b418e8629039a047460d8c9705550c7651f8a1f0c0228da16dc1f904e1059e00680011476059c0de845d08c226b451f8a37039a071c2478a1f13ee0b6c6128a2885b713dc1a78bf3008e1bfc5f886cd18860cd412d841b142e358451641678c5228ec31b845d18ae01ec2e88a371486286c2df89a7086e263a03dc1a102d100360008d15135900060008d5100f6274c03d8611000228ec31886290c6e0c744ec85cf0b7a00344ea861506ce17ec4c7400d93b2359c4e184f702ca0fe424782e3067e059c1ec82db13a20b74006818f1875059e1d9845f08ba272c1f882d70566309c360816713910cfe6b389c3091e35944e5801f07f60cfc1e582ec863b00046b3807b138628ec308848f063a0d4c4e8836d1aca272c00f83fb076e0cfc176436d9ace270c27b81c10086123c1f289cb003e0d941fd844886a70f6c6ae431d80f6118c4ea407b9476184424780011ace1174230836d00f60f741de843d06a6280c17d8a6d02ca070427b82dd0dd61a6c36781d506720cdc007847f185629a418e83f7097a279c0cc818886a728ec000861106da01ec21e83bd07ba359c20e8353076e282a1a9cd6706a6119450944738a0e1372232c48f003e0d9419182eb0d8e1c246b3845d0b7a16042fe85f513fe048422b441d94761844247801f06ca00041b6807b077a0c8c17586c50e021b2c33a86c117e20b5c21e84331ace18a431b845d02ca010c0e084f706a610744fe80670e562144288868d0b9e0abc12c894101ce09fc0a985410a8612cc08586870c4110f61de83dd091e359c2388557087a007c1b2832305d61b045f884650ab215741a98a551426026c69389fc88cb123c00f83651ace282c02181c108931cac2fa8464877b0f741de8a931ace15641a98aa0887b0f74318814514da15642ae8a79148e183c1378d8e877b29bc6b38a0d05ae0f742478d6702ca13dc549835315420efc15986c10d1a12dc25a866a86a70174383433f89ee07040218365003e1a6203dc36d1476359c34b807b141a280c00f8a0f06ce123c22f846106460f1417586c70d861c243338353073e284c642818f067e) (ReplayFast.packedGroup 6 0xb9420785a10bf22a742e289a30e952a0622084350e6a29c43a543858e9a02243a283850e811486290819c94f7022453b450d8a1a1f220cecc83033a158253bc38907361f3a4d1c5db08551eee00b84870c5e17ac0dc81de85a70e4c3dd414f8032004c00b8487090615840dc80ff031630a409c814f028e0b4c11281d8932f0b8c1728c088f7702241c487ba8f4b1964149899718c10e0639f80890f4e0e043d2460584fe181235ec5911345022629d82e105c602241bd45ab8b561af24d7c2e105ca26ba539c52f06e529c6079842c8fb31f641c887be94cb2f9c63d4a63849e313a42fc28904f1216613c885f10b129860b0865f04920b4a52ec5510aa6130c6354a5b852a320252bcc07024d219e07c8866917b012c45e4a558c4a0b4a2dbc5b7014e2ff22ebc5d70caa1662528c29b18b120261c98808904f209c5eb4a4f8272038a49cc28b127122fe209840b117d29360e2807a949700f46424a0186b2007c175445783423212211c42308ad24ce21183f091db00540454713892612dc38941ef8c4a18d42a941a984b607bc0d4423d847a23b22aac0c90aa900262ad8203001116de2db893293f3340c4fe495b971a2b0c0e08b1e8fff12dc69b44ff92b61ffa213c4ff084e0cf2274c4e90b4d0ce64f28529067127862d689e084a3094467f410d81ce09fc086485b8cba27e21a8c479140109e613c885f1006216a084c04502120d4403545838042160a509c45f196d2846101880a940b057c5024a0f87e61a5c1f84a0b894635c21e4c3c9078e2bca36ec34b0db90b3632f82cc93d70a744f5427d84fa084a449c893112927b604a89ec92cb13ec19e46f5892e124c24c8bde8c7f18fc5dc44ef890611f427741ed803a040c035417989ee144a083c9651556041c5594009896e085c0c884e10dea1a3c3508179001207b2352c1c91915198e0b280430cc518fe5e683bf17950e962ac83a4842708dc0f285e10af618fc35282128d4f0944609463f8d4e1ab431f4539857614e432040fb89860c1a07bc0fb01ed281614d8cb2940312142cc49ff99ae180a07ec0fd0be209b24fcc25305990e561ca883281ef03dc00d49f38986346a201c4050806051c31a83788e37050421845ef81fa327a2f6c5ed0bde122a2d7c0570679130626085af09151b86107871a8db71b6c37042f5895a0bd2027c049009e0dda4f8c09d003527be2d58c4893db15740f649eb8cb20b3219ac4f5066925460b7847719250eae01583aa871b0e3440e838912a127a628a8c9c93cb01645394991806e26424adc06312b52646267830a881316cc20445618a622fe42b081dc92d332d40fb457992d215e4482857b12c115e62bc89908ad715ac2b38640810302040ef49e387b2323a2b0c0810371157e2b0855f0c8109c6255859883af17ac138407f80fe075a2d3c5a90b4e122a4f0c24f0e3d275e2d585ce93ab13ac6a248a58b5610222bfc3651b050f165c08b87078a2d8226ac4d5114915f62be857e93a7068461d493b91ee24ea077c0b9057631bc0a880ef194d230600d8c6f005607822bfc80b117615fc460493b928e09d449d49a793aa274c4d343d387a62d6c5c383d715d922e601f8027005a0de23a1c0c501921d0a26ac8bb09aa22e210cc4ff066d04c635d86b70d521ab4098821892cf0a7465640b78c4618b42e740b1819208ba002c0b7000a02c24b2c10502122b824aecb8316ca0c5c5ad467b803a19ea467c5b7119d220e267888285330a6467648a792ba275c2058964868f259c4534345868e0d5c1af834515a1262660682e8883f107c4c449db903617042e18b8a93af104c4aec961081e25724eac9a707960f34579499f8d261aea27ec4fd066d0d1e4cf834706b22eea4cfcad306822b52455c5bd115510a602b842901fd22ae24c802107ae31f42c54885910a136e1c884da87a70f4c57983d115c50f4e1ea83d316c1136e1c388aa89b3136c26c899e808f011c69549d397020f5c57549a796c22d641e78ae2915315642c448a79152103c4534967882a269a49bc4f51631245e01083d717dd0ebe2b783ae92030d141ab8b5486370c6c5ae831316cd21a621d89788ca303a421d8448858b1944162431b86360c845a9481b96762df42df8b80901f029c1f844c7898e245a396c26f0e5a09aa3a1c1f90912031a31fc63f026304c412e46b58e8a0df43a145c98d6a1722401c27b04fa21a2400c57b0c86056412082ad0d6a33ca181c303097d0ebe05383ae8f5b1eb440188188f5b1eb4120823b10011eb6407880a871b20742fb881a87070e0c3d6838d0f75219e0d8805a87ff0ffc4b3419b8456066c117485d8876252a327c85d120224dc13d88668b97193c2e549d1802a07ea29ec4770a79273e35e8ba890bf09d4140828310bd243e2b2890e9387270c4e6c415081e1ec24e4c241124d236e20a840f11b5270e3f0840d0f6d14f623c853c87070e0c1be87aa90bb217442b827711f12176140827510b9270613882a68f471e8c3ab82810ee91fe62b28c388097012c02481508d3f1a7c3fc837d0fed269e20688be934b07ec11749a385ca0b7c1f6490f848e0fc2221c4430872243a479c8f3065526760ba821a932f04d41684935926a178413f871d0c0514de367827f01ce3352299c5370a651af617282e10805091e172856f091505f61238ccf02fa)) (q (ReplayFast.packedGroup 6 0x25604a824b08fa05bc4d7833510b600f4038821d07020cd420687750eae113c3d587b905060422125c0950702122423e82df05ca1d84227859305a5025623e816f135e025418b8489003207e423e816f002e16b43a1824a812b11f40b789af066a0254199885b177a01c401e8251081a0b543be42518eea08cc3c3409588fa05bc4d7831704a211f40b8816f135e0e0419a827b012a1f8c206803d0f71025619a8381076611f40b8825104f60c541458094862b1e0c112809484f719542c8852d0bd6072430b409588fa05bc12a809484a30e041d9833504f611f40b7885b04aa01c404a828104a1025616f82e105ca2e545c78b9717320c5462883f7012a157436d83a284f726bc19a87e110161e7c13d81090f8d0e061c08385135e0ac21c2c40b081e1f6a1c0c5ab01d30d3c1b5840b01d10dae3ea84110f610d3e23e834d807a05ba19ac47d02e2073c199847d02de095401e855710fa13b45f0433388fa05bc4d78317807a270a18ac323062a155c5d9422584e60a24112415f82be1f2a16ac2330f190b4e05e83f085631f5420987e085271d6422787c88523102c3ee415389d60caa0a7c4ef06550426084814f069a054a10ec7c107261d220afc37d0f81054e16f82e105ca2eb41fb8baa829f0b841728acd07ee2b3a084c2e105c60b945d783f7176903a620687ae8127054c29b407d828a1902033c067037a01f2033c2df16b2019c1718b6c80cf024c074806702be122400c847d05c205bc0b88557031e06840e781c91692042436086c317e2199c0a78c4304b2096c0fd8b2e829f2c8c5928b211a662c9a084c34d003e1c1c14882ea8127019c5058b490126155c23e816f08ae019c50580e902be01141a6801f00320b7c170814f0d9619d40358109020202fc01e8cff07d225743d1414f869a007c16f82e10439024e033834f0aae282c074815f069a007c16f82e10126053c10ec31b05d5053e02286cb0cea07b45754093808a007c16a82e105ca2edc5d88af5162208740498163186503a6249814f034a2df2033c067092e124c149406785be0b845bf8067029e069418d406789ea057c022834d003e11f4175872b0d821b2c36286650d9a19d43808333066a019c0358c170bbe03a40a9864502de0b84172819916c62dd45178b0707fa12f2149c55717ad057e23e816f052600f40cc81a10eea0ac467f807102be2cea158c47d18822aea149c1a505be0b8418d429185be0b84172863f062e2f441df8bd884bf02f41f7425184ee1dca112c85b00e1084e42f885883d711fc03841cb850232b4038415f846609043c389e10f6d042e31686230ba50306316861680e31cfc1cd83890f521e9c030c2e105c629ca009c08907020e1403080710026042c060877907161dfa060c38502be030464c829b053e19ac32e81cb04a21daa0e5c1cb04fa09443b141cb87361fa20cec29114c9030623e8089002e121c28f80750181057e0c7814f88fa05ba085c38500261d7c044838b0eb5004e10a8013021632843a9410b8cbe11f4243815f053e281444d86d10ac2148437940138cbe004c2438483031e062c1b5838501120e243ad407180c201c41c040c185be0b8c1a28afd0f8901c61c2807102160302099c2250315042e23e8171140a0e6c124878e8183294403ec47d02e101c623e875502fa05ba030c38105a6053c0388c99070a0224060807d0fa61e5423f80610ef209f43e840c180e232641c28433018201860a984330912006423f81fb021604343c887930ee21e14321857b0bc209fc4ff80610f1104360b0824901922954115410b80320b8c17280e501d2039c3cd8785086209240648c008183022464c801309060b8c17282150562030407280e901ce1e6c3d08795086211fc2ed86230c5e1dcc3cf8c9718f20a2c32185a318b608dc2bd818b0e461c740ee87150dda072c2e3852309a2320c3ce40c19932054c044819d08fe042c06080c3021a0a4c23f827f0266084c1c4877882670e243e8410d85c20b9420287988217122423e8593056219b4099867f0d561acc08687a10ee60a2c61a810b0f2e02ac633410d821a1e0c3f782371101043639382b10112075416a85e104fe043412f86cf03ca07ac3bc880b0c86168c302872f0c42149c34d419d856232640a986890182030c149847f033a1df43cc827d0fc10a4e4d787e2833b0b84172840480e30e14038808907121db2038cc6d19420e1402f8101002e01c4044847d090e14740ce8ac10a1614320cec3890f9d053e1c082d30b8a0e140808a7b002e121c0a786d1059a04e414981b91851053e32c84890032005c243814f02fa07e43d281b9033a30a43098cc2829f196400b848705c60b942fc82d10526181c0dc814f0e3630a22fcc531057604e409e87bb17f2190411286f28b8b259c1c0438581121ad21b5ca0511361582169c38105a60e14530873b0b8a11fc3a785a3070a193404487450912006417082e3053e265c39a874b087632bc139887705261ce439e81e50d5e2e441b58b928b8b0e1432f8c790ea211fc3a7847d0b8a32640b845c584e61cec39e82130e710e1623f83850b8a13be01e84ee8b8b1d3c1c2874d0b8a135c01e87368b8b1d3c2e28747091211f416f82e515022f4c5e083bf0b2e2f722e2c74d0c9602243a2852305be0b941f685710b8a26bc3a445c585c6) (ReplayFast.packedGroup 6 0x271c2ab800c8703155c118841c86b707042bf434f94b2052c31b822b148e04242ec89ec826302440984343842e27b219cc45f08c2130c18742ef83460032160c4710e550ab6168825684830fdc25e41e588c220320adc45f08ba294c6ad8a96828b124c01082ee8263160c60240eb88c6117419c814507da04c431880eb0c5210cc30d8519071905160ad80eb086604f40a28ce482b71174230863101d618a421981310c36353c30c83391aba31cc1f78a931afa29ba098c0eb067210cc09e814508ba0e14672838e81d70fb419c845d04820ab414a829b05420eec1c7896d0706056c075898b127a3404495814b027a02f412780e281d70fb415682a1071e052c09e80eb046232e2075c43907da0ab4150833904e6117414d83bb12da0e0c0ad8653052a24fc2f181311262090416086b70d5a03ac0f18bbc8263169411981e502620b02156c24107da0ce421986310c5211741a1834f0716164430a851906b5090613983ed06721174156838b053a0ff420f815b07020f941c5834307da0ce431d862908ba103c2d082410b9613441ad85190a950ab61f6833908ba118414d82a1077625b41c183bd02b6103c2d082ad12ea0e2441843fd90ba218a1f7ca8908362a4a1f6c169007a11840f543bd99ea263a1ddc94b087225321d1c00f007d0e3e19c845d071e10fc21a898a871f25fc21c8978871b0d6c1a1438b867211741c2c38510fe10e443c43858876111c4c5438386721174221891487030ce422e885286d724441c3890a86b70e1c43d843b130d0d3e19c845d069e1104434434f90f210d443a434386721174230896f087621ca19cc339068628a219ccd5106710d362ac855b14da3584523433988ba1184612835b06ba26ea19ac05501c222da0d1c4a1034506a62ad84950bfa13dc2c4870b17e21a840d443338106021c12e43178b7a0c8c17486c70d861c243338720806b241c2058904806300d40184127857e049a180c0870035068e0d1816e85ff177c18082ff09720da439486e5084105de24c8587122e1c3c1c78176862b18d431385d085cb0a8409642e389ca11ac27142ad8482172415640138026336a170c01309d10b7e00985ec85ab004c26042d3802614aa07bc01301ed0b3e00988c0857f004c65f42bd8026169a077c01301dd0ac60098ca28527004c4f442918026330213dc0130a6509d60098cd284bf004c653425d8026339a129c01318a509460098cca8497004c63a42398026179211ac0130a35033600980cc818f004c06340cf8026033a00dc01300350896009848a81031b5419c84fd01010876317855280fb050c03e415788f6055a109c2bd042507ae2fb838c83af056416241cb833225420afc01318dd055e240890e82a708c44ed414f84ea200a08fc0cb1149042e0eb82a2821313140cf8c62820f104c1de40e982c612dc239868c81cb2bac1e48aec8187041c57c409584fe240a044c013028e020c04389f101c501c603882830502221a038c91b05122152033c49905d9018632d8d228027004c03340198aee15cc3f64017970a1b745b74013935e01840448017091211f416f82e50816103c04a87db13861d841f683ef0156202c2c989970fce004c13981ca8027194434086b900260afc11f803d0ed1004e34186a900e2196464b807102c2004c3b7848900321da461180c30f220324124822910ee0b3a061c23513390256030840d011211f404a834d0ead0256030840b012a09cc112885b00e20a043c180c30ef50256030840d002e0b7c172809501ca03a41f683ef0ae202ac08487b9012a005c17282df01d20fb42b883ef0156042407282e10216054c3f5410b87361d42084c43b02ae191c4ca40e980c2103420587af043a1f62072c0e90187005c35e409582ae030c04a865303d5030e030840b002e0b7c17182e507da1f5c2f7899708561e5c148810b04a6093c038877b1a021e2a04ac0610816005c04a89970b221f5a04ac061081a005c244847d05be0b8c172859907de04242f7842d085602546c780e50bb6111c5de87b90f061e843c9803d03ca030c2d2876b04ba08d44c086b08213018420687b305be0b8419584eb0fca0e6c3a54095815615c417182e50bde10b42158d8f01ca176c5de84490cfe1a1435687250c061e0c3d08ce10f250186044801705be0b8c172875d02121f541f683ef0ae202ac3be815700c216443f184470c8e0a2c4ca87df0bde1e646c78537177a07943c6406193860254030815e82130ecc044875d0032110405f801705be0b9411c4089802e0b7c1728a710212047c0a787df0faa10d4044823995fe2bec1dd8bbe8113047c0848017029e0dac01e8a710fbe1f5421a80890f1a1d9c3be823501be005c16f82e517460edc5cf4089807a093c2d689e113aa308c0448a770e91053e2058109081a1ebc0a7821d85be0b840a9414f82121f6208fc109070a0ac2084c01705be0b9412f40178212005c0308382821326bc00b821d081a1ed41cd8740812b0b7c170814e802f092c00b874d07261f1200bc9af043a103c2058095002e0e443e387bf007a1d9412887770eb20a4c091811f0212112c42d8c670f121f0c038857104721c32128c10100e5092e16f82e102a6092c4d7821d081e1f1a125c9af043a0b7c1708061065613ac20788388213047c08c8a62812b26bc04a834f1399)))) (q (q (q (ReplayFast.packedGroup 6 0x19403187f0877300f40b440098b7e12440044133899a04ca1dac6550c2d0a3600882ce850f050409c8128850b0a141468860850b0a1c142887087530464089812a847308e4112428d851a251a1cec0e101b6012a1c6c0e101b604aa1c3c4931a86280217fc05105fd01d60258074857b35142ea84a305790e1615f812a870717ec3008b5086eb009c1ba4369818e304202bc05702550d4e07b842e869f03fc095434d96922aec5c08b7f0cf62dd21a1c05700a607620cdc19b03f10d0610b8710866b04f430a82b7054d03d607c80f50035043e06b80dd00960cd4039810f00510ce64808b7106822d7a19bc2b9019204aa19ac04b04be01ca019c033005e04aa197c0a70ade26ca068c49101a10c2e02a812a8063090c446880b0476223a000c00100610bfe000833485fb00044b442f9800222f217bc00114ad0b76000853885b300042a140ef800203ba025c00100950946000856a847300042af41ed800230b20f2c0010d0d07660008c06833f000424f419b800232d20bbc00119dd028600080a082db00041284029800200a20b3c00103b1056e00084c882a3000411c414b8002300a04bc001012d04f60008640825700040a840f3917e22ea075c2a101e611346624061800200c418540478922161c37d84e08033222c1c2400d8902159c117819b192500060068557008e00040108a3b092603ac23386cb0d8e1b1433e87090e0200641968d671aa21bbc09e8191029615c41eb80610255052e000849302b6059c0a58aa908ae297a0b3c9b108ae26fa0adc43d08ae27ea09ec0190dde35441968001004228ec07584670d8a1c0424983db027a2aa44df843d0297151460a413d94760bdc1ed832f00321bbc6a88d670002008407584670d8a1c042498047027a04ae09584d70b7a2a7c5068c15137104ae00c8d510002008451d80eb08ce1b0c33384930256052c16e84dd02ee15142ad815a803328a40b3863b0c52152c0008021147603ac23386c50e021b0c33384930256011c0c7814b05ae118451f85450dae13d428784dd037a05b423b84ab1afe290c513801906d21f320b3c001004228ec07584670d9619d4023818f1452319464589ad037a073c02281ed143d03ae0008341145200041ac83571aa21bbc4dd40478296000401080eb146e11740238c3102ce28ec249846714020bb41a089b707660f5c22886ef151a18345474167834a059a023c04702ce00f4230881c82cf118434f40478aae059c02386c30cce1b04350814b000228ec095849309be28ec2a285bb05ba03ac51b819f0342066451f8a431436277c30683530ff228b41a18a16833f118426d41678d86199c0a5800102ce28ec0958c5482cf059c0d288b082cf052c0d288a309d6118444240478aae052c3618667033e059c0008a3b0256315437585bf0d821b3451f845d08c2353c5148a1b06d2068402386a513ed067e00084991afe00b419c84af147613842de8a3282cf000424c85710d8e1c24365867d0296018453e8d61071629220a5c00108be11841888313063e352c53f413d80020efc24983f90d961b1c33e870900c300041eb802101560b9c16e80eb146e11741ce8bff11520fc422a40038056067c6484001946618a4000863700060ca42e78a3b08c220ac03085bd107225cc1c4882e80c303ac51b800300c231cc1ec8d7b000204f4542406180c2000c1948629000218dc2e7863b0a9628ec230814b0a8a2aa42de8cea8297018400183290c52000431b85cf0c76152c51d8d7b08c226342de8a85155211145478d6f108604f61fb8a9880c3000c1948a3b025618ec314854b1af60004075845d08c20ea45508a7f15262a7c16c85590a8a11145448d670dde0cdc50689b909e607040304003800629ba030c1670dfe1c5a001c45f08c2000c1888d4b063229a2001c00305ba117c030840f120d039e20788db02ea2492030c00105ba18a431b880b0aae173a001c001071a18a431b846101ce173c03087bd077a29a423482dd08c2000c0f2839b100d039e000838d08c204f43de83bd14d211a4001882b081e20e44b94003800229e41a689a905ba03ac22f845d070e0df41c4836914d6359c6a886ef140629d44da81650382125427b85110dfe1c143818bf10cca1a34339870913fa12ec17e82f90006162407382ff108104f60008a7905ba344c51d4035881a266a000c0eb146e052c09e845d070600044da845701c60fa41da400181d628dc00083e9077100060758a3706a60e0c53682dd029618dc2308a6f0776272c00087bd093a29a401a8ce901be0d3c1158a470d46042436986df13ce0f7c2088240806b0e0c53780eb146e0d4c53684610f7a29a41fb82dd08be17341ee8919082200d21eec63713aa210a1ddc0ab0773052c09e845701c50e360758a3708ea0e3453c89d9076e0f7454c438d88ea03ac51b83cb0772272c1ee8a6c8717126434e43818ab6085c21b861f0dc10c760e3816885df12042cb42dd87020c7417789c707160e3422f845d148628cc50b83cf1ab628b416e85590342155c5268c3b1836355451d8a23135a28fc1b283bb0256059c4fb43bd85ae0b6453443bb8d820514511438f807a2f821c5c4570701085610a81f6863b0c741c58380863b155c18e8211143d0e061c08a1a871b00341fd800d04120e2e22b8a42870703ac2548a36801b) (ReplayFast.packedGroup 6 0x24da200c4010996159c2dc40e384be038a07ec29901f91366313862f0c2d128e15a8457094513562eb85d4899b2c745c58b3116ba2e2457783d70351125627b84cc8907135426c848285df11dc17744918dea12445e384951789124624784911791133624a8513181a3012114c22904561334649440d868a2242073c0e70819138e24885bd0b011386319861689bf2d8458b8b2d03522d7a245caab15860824557419b8916066a26ecb0d15b2082458044db8a760b721c3cb9b172a2b1458784b7070d132600c8a6686fb0df41c9883280ab015412e44c58a320e42260c191098101ce36a807284cb188c13241a9837e06a2202c2b50809106e20d8b368307060c46742658c5e09921ecc23107b111c60fc847103ed0c5e24883cb062d0c26228830912c913062df80d084a7094c0ef44bd99e20f2601d801a85cb113c172420b84160f2225dcb371682081c594420b87aa2bcc1058b5087ab08341078ae087932cdc5a0821115bd0dde0a6863d06ed03961e480e517020f545bd44b982062b0a257c1a70d7e010c55b427592422afa0bfc17f04e9063613a818c85f30be440c44a9969a16f45a844a38572341224fc01b05fe10ca24ec4931169122e15b81f48913129c6c2448796ba2bbc5c5838b1661120e4af84d712c10e5e5108a31064628e21c8c3970722112e01e8d588867057c0ed439189060e44411440f89ae112a04bc09708650ef639881e511da02fa1bfc37f12a50d764be840f12ed0b761de82dc862731141ae8355156909e60af81de8427312431c8312829f0ad415b8095812a09e4109814e812b084c04a82788603020c18042e5817a0b92241c39708fb2f8c4ab411786f2020c4b240b18162095a088c117022204aa13bc8170fe609dc408422f99be166c2b68992819b03341174475802226f2239c9ef17fa095a189c0cb080e1894316863506250ebe1d786490e6510a6052842888bf288418f8a3088a313ec2d74243848607e21fdc3fb08bd112e42b891d04fe23e21fdc39110110be640982770fe9046608c811305f10d261a4851080c315f4449880a8003000409580610106006a1dfc3bf0e3d08ee0188a18846708cc11d430b80a20c2a11dc80b11de08ec47e406380c621aa142c28507f5018e03184fe81f703ec186800f010e25941bb40fd81fa114220fcb51169e17ec5a5436795e22b6c0e08aaa86c713dc6a04349981a0baa184c05302550866184821906c60d945d2421995960d8456440739326192410c404b809601ca184cba1173e0d9c56342d587be089416a841e860f14c400942d986922dc20adc15b05b108b64c8822c8447088c225422d919e0c1c18484cb045911b62c5846d0b0911c6051826e846f0b6c0fd407180e208dc47f439591ee24ec484437f86fe0e5209fc867003504de23b8c62823704fc09b411582360454095434f87e60d3c1f8446b95c22d441048b2a85b7027c16d44698c7218ac2e843b195de2e2c1048b3084cf098c0fd826703a5090e051809f048607da1a7c425076105ee56f8b4104122ca2012c02502f50b1e15a82c7051e0d3a0bdc4b702f5119e32a85d0843b2fec10e816e880b1964202446592660fca22acae516d608445a2438988aa008400f8aaa85bb2bf4416838912e1088e1c983910ff5059e16e822302cd118604d880e88bf24441cd88048883054c42243fb87f6230a098c3d7026110fe220843f10e10426084889f06550f4641483c7873625ea1e2c3c5078e2d641e88b7a878f0f2c1e38b5a87930f2407283cf170d054e0a9881b167a16f45a0445d8c4a0b4222acab5003a2b8a225c8af07361fda224c4d71679111e4be88ad09ae25ea158c3bf0561111624984f905d9110e428806b008a2c6209bc13702490e1e19083868703083c1c04131841204c221ec0c9134906a610381a8811304e404440ef82ba03ba006c56f00190d6e00f835a82af12140ab4325864a2de221dc32713e506e6130847b038a11e44e881b882b705cc0ad40e9891e03a2123c1c113f1060e6058183048d10e64b5838910510da60ae806f06d10fe61ab83f8886f2d245bf8b2f170206a458d44358c92356a120cb0b16d209045bb405580a201540ec443387e20fcc22583b088632dfc5ac8b1b187a2aea215c213085510b612f8caa885723dc4a344219a12281a1afc35f187e2b021afc35f06b22d7a11bc94f05162192119c2370466272220fc251080d10760e289c085b7028c09540f9802a03e416d441b960606445a64095812a23d20a7c14f1271039e20a80e6881b23740ba8926881301540dd43dd86460e2a01ac8a70822105401a431387ba04f2050c0a116c60c4c5ac42d980660622132c26505b110162f4813c87fb18bc30d43fb91920a24426410b82160aaa1fcc497131214420adc9dd02b50fde223886c847b228c11e88d8848b2554207895884870adc0954031848600c2050c31f06322d4a04bc09701420fc211ec175124500c6018880b048a08f21f7c69715ed0fb6557835f16650fa60a38a4e87cb18d431385d287bf130c204421d895617520dbc6570a9905c6311821c820f06dc23c817081e7041c079402f805e062a146c00f05190f7650985b304490f6e24281b887b32e9c41343bf8b6a16c411243bd95fa0e4c41b42f782ba0bda11bc91f046e25121ddc0510115019623286f880c7)) (q (ReplayFast.packedGroup 6 0x1c0f181b9034e2b6c1b385fb187a0d6c0498d30800f12b45718aeb079612342538af10b7a15c419182d708ee2b742ad8d0709c6081c101817b15c20614555838905661b043618bf10cce03a456c8197031606f40e28adb09ee30f400381e70cc5062e0cb8168830b073403d409f895a2b8c57583cb094e2bc42de819f013e2b742ad84e3073e2bb40c581851555062e2538af115d616f42568ae307960c8c16b82b30d821b0c33380e903162b6204fcaeb095a2b8c1e585bd033e12342538af10ae213440dc8adb013e202c2c385d50ab22ba4399812f04b2093461e8c1b1555027e2538aeb095a2b8c1e585bd033e06e456d809f06ce064a04fc4a715e22bac2568ae306460f2c2de819f034e17ec57681cd1836048c0c7807715ce0d2c308849d0d8e12d404f8ae4834f06e456d84ad15c62bac1e5848d094e2bc42de84790b021564574873304b230f45558c1b031e0c5c1b0834b15da3474573419f891a129c5788571138a2b842fe846d0b02081c105855915ba2ba4399812f014e06840b4803b00360a440cdc39d03a5027e334819b094e2bc457585bd095a2b8c1e58571091a027c56d81b915c2082c2fe85810ab22ba4399802d03420a440b4409f894e2bc457584ad15c60f2c04f8ae1037e064a04fcaeb095a2b8c1e5809f037a064a04fc4ad15c62bac1e5847b033e1ccc0fd8ae9013e15640b484e30bea1a9c152419f8dc6129c5788aeb0b7a12b457183cb0ae20c8c12c8c3d1556067c0d383ad030a0fca0d3c3f5082d067e57585bd15c60f2c2b88ae907e21564271839f0bea2bb4091845900ee17ba0cdc4a715e22bac2de84ad15c60f2c2b8847b025e07e40fb8ae907e2023c12c8559074a138c1cf84190bea17f45768ae103722b6c61e8aab024611620c5c19900560b9c0cd8571039605bc0b48d5903aa11dc578818b034e050c12789a715ba202c1038ae1149a07340cf41a795e207540cd84d115d62b7c2b883cb0baa202c1ea81cd038a067e555869515b5066e2de8aea832712842538aef15e20c842a284f707f10626048855b130906160e6806c8267013c15e40fb8c7204ca062c63501f502a606280a882f318cc13241778316120423b82530309054614d82c6829f125c1a440a38146099a085c10b0aa5053612a85d482970a0c45088950502212a0a4c4a50e31050e23a816e827f2a444e24135828e08ac0174127883e0e0c20e412586c20b6208ecb2b16a2080c59b41178a6a06ba08ac40708e6189463c410f897607fc1068b3481fb043c02ec0fd01de290402e8115022e288202ec05d022a02d4522811d142a28744fa81a91a2a28f208ec0ef1481045e1e58a3081fb017408a80b5039a03f208acc3b007a20d407782f30c6618f431581430c720ad41f083e70c2a10bc05e814f066a1322085c04f0aa103be2ab810b062203bc1cb410b88ae321415c82b5007a34441198a1881fb06d40a182b5023a042a077c3eb05e101ce15b8135028203c40f2405982ba00ec06d8115024d01460ae84bc809b2cb4571820916c101261b7832a806700cc14a807a80670574019825501e2049422b80b7063a264a019c0df017203c415b815d02da003c077803303962782019c2b701e20764019815d017205b40248be9052a013430785d5189a311c07c404d82ba0adc07880b902da00cc026805105ed00ce0908059017203c415b815d13c20cdc019815f06020eec0018c4d1325016609080bd01720574039830102ee031c07e8121056e2fb40fc822f07ca120423d856900b2045a039c121056e01cc07e8bed03f208bc1f2848108f615a408bc151025e09a4504407f91be25c4496817503261a4403f405785b6015c09f823680af0b6c11380570035008e07a8c5c800f001c01181a703aa062207dc6250442066a03ac14700e9013e0d2804e81cf045c6a7404f8896039c2a485470936183c28a81490c5a013c261829305be094462480fa809f183c02781cf0a9231e2027c14b01ce183c28a81490a320ca42a485470936073c0a681eb06f20dcc02781471a42109c16a85f105be139c1ca8b4916862d2c1aa8244829b0ca430780e70a2a05240a581cf0a3207ac07385490a8e126c1bc83730272051c029830905aa109c2f882df06262fa421584e7048a2d220a5c0e70c1e145419485490a8e126c05084e5087505262a4849b0296067c17084f081cf039c27581a505720ad412b82b5057208ea073c1a51462052431c854701ce139c0a6843b080e1e041bb8179063e0c94510417989f6277415c82bb08c628d44f18a211a3a08f41ac89aa829b05341bc81ea81cf06942a48a3113ba052415c82bb0a8e31ac52e83df144a0d1c18c80e681a7037c64d406b8086034c337870113fa01ac13f817885070a0c1458289111d0a0e4238283109106be2f381ae89c318740888beb09c106de26c81b6815302e405440c18c4a030227cc399105108e617784ab047113d61248161048513ce291852511c113be46688d511ce239413e88d081df035c077447588f611dc23a89b289d308dc4a081fa87b705d458341f583ea07dc00a83da8663007c1988cb087fb189c1fe44e581960b5217ec13d04420bf2008c011007d04ce0198132899b13345a640cf95860d945b0409787e60ea40678096870717fc1c18b8c883b2e142fe8b868557107415544cb89ee) (ReplayFast.packedGroup 6 0xbb455a8b6116ae19ec5a1404b831e00fc00a8011007604fc047831102d206f46c2847b13a6115c09d8d5901be269c0ea86270096092464c8c7903ee306c52684870712001c04980b3186e19dc5af8ab511962c5a025c015031e00fc008803b027e361423b89d319b2095c2db88f28023361423d816908ae0384008804b086618d43138069149a06ac21e82ac807f00540c7803f00220c1c5f040718a9e0b7201fc18f0076005466c8c85007e14c418a815319d500fe0c78169190a356400a81dd03c20c740e281ab035a050420d8cff085a025408780c10c9e1c7c258839b0062112417c4015802a01c401f808b8baa110202ec05d101501f6023815d06d203f406b825f0616074a038c18f190900fe1d084a70a9d00560c78d590a9e011c0c7803f00760c440b481bd1b0a123406f89d308ae269c6ac807d002a121c003807f183629340388389071a016407a82a70bea024c0458091165a2ccc59a83ed092a2c4a049c48b01262d845c6836501fd024e08f820907d9022e61b8b6103122cb203fc0df08ae36144e98487000e12344d381691ab201fc045801b011e03dc5b08b5f09be2cb410885fd063a0e240c4407181be115c6c2831113a6121c003803b02d206f424689a71ab2306c52680710036023c1af80ff023e30dc488854516bd01c6188805301060d1407f811f06d50056023807d007e361423d818f02d201c4131838d0126005404181f902f203140fd853d049e04f414b86608127306c01d80df13a6115c4d38d59003611841af83d080e3011c0c7803f007605a46ac80e10116006c03882da8117011c17f819a80e301f40c7803f0076037c4e98457134e356400d84610116049c143861d134201c45f2408b831e01f401f803b13a6115c04581691b0a11e46ac80df012600ce01d801b014e274c22b84611b0a11ec23c80df134e05a46ac82311a7200cc0fb824f012e030c60f833d0671030e0fb824f0186011c3308a0906e20bf2061c427067100ce0f8803304ad024e00d84610622269c028838903a606ec134829104ae16ec1da8071169a2c0c5a78b43096e1514222407d831e00fc01d8d8508f605a46ac845701c2037c124896700fa024c0fb81f9051e03d400a82d10c4609bc18e805108b6030a049c03f0622063c6ac89d308ae037c2438151031e037c22b8d85007e0c444e98487000e05a44b3847f007611e424689a71ab2038403f817502b203d4049407d831e092401f803b0622361423c848d01be274c22b89a702d2356407083f1025e121c03e800702c601fc0ac817580de067400d81bb011e03dc26f4163831e09240978d5913a6054660d835f02a105660c780df08ae3614003816912ce11fc07082d100fe188c136809282a3063c06f84571b0a001c23f824902d206f424689d3134e356460d8a4d01fe047c40584d70b7a23341ed88f0823f13741048163096e2cb45898b3305ae0ba427b8575092903fe5b08b0d171a2cd45618b1f05ae0ba40b184b7012213dc61e86c11ada30da049c4570126103c4054007800e2bca07bcc37012708441028b3480ff274c22b80df01262b8203ec047031e115c06f89d307e205a44b3847f049200fc01d8d8508f611e46ac8231028203dc07a82bf014a0d3c20485f3085203fc1ce81d3068a09cc164807f0802131c03e407f87e204bc1888487197a167431a837b00fe13bc26b880b11d2234c27988e311ae1914357407f80fe135c40584dd02ea24ba01fc0471b0a11ec0c780df13a6115c4d381691ab2036c07083a316f2004401f81ed0636009c2a7811f08fe13d4243848307e60fc41a78425139e054422e411f808e063c07081ed00222de46c2847b13a6115c1188159069e12fc08f825682b3063c4af881f1286056416286bb0d260dfc0ca88b900d2120a09fc047093d04c61b28130827712346c240ef85220604077411d8b7a2bca087c519036d03be0d981b1056102d641f883b0a1220a202ec10f0239011e02381a91431011e0cf82b7057202d450a8d17016a285469e89c503fa28ac4ee8191096e017452085bf041e15641e1804706220bd205ac0b501de04ea05ac4d10462290423485bf142101764ee82b7057228840cf81a9143204fc05a89ab142a01745228217138a27d410081931482360450e825b11d504fe0d48a19033e134415c82b508be04fc6888232827f117c09f8a4b148104fe510801f035228640cf849313ba00242608a150dfa07f469e86c9027e0bb20d4c19f09a2068425141a78072006a0cfc5571471064e1eb83808317080c68340e58bfa22aa061c12d0186049c0728886824716f4584409f89be2d0a04bc97b10522524456844703ae267c0ca4093969a2d445958b4307ba2d2203bc3ef07a5012e146803e800f2bac2568ae3064612341e584a715e2001c38786c906ae0ba2003c4a715e22bac2de84ad15c60f2c19180070126012c0dc81a7039a306c56d85f50bf6063c5768123055201dc12c8ae70c221b043618bf10cce310c28582e28097024c003809f095a2b8c57583cb091a129c57885bd0ae211ec4e28ae10bfa11b42c0820b0ab22ba4097821f03420c7401f80e1075e003c01380970095024e2538af115d616f42568ae307960c8c2468aab07120d940498ae10bfa070c1608580812712b457184a715e22bac1e58aab05661b2c33a83650712))) (q (q (ReplayFast.packedGroup 6 0x101422d40b982f6083c1018adc8073175401c40a188b6049a048c83b0726009203fc8c311920b0c463403390c221c4161886e804b13e44a9803d115a0094019847f129201fc0b98091183a1aec35480a11252318c10d830512ed0286414824f0b5a27541e34091847e243203fc01509d60f42012c3d100fe009407a407f87a2195c32f8949105225f41cc895301ea25fc3128bc300fe25dc400890c8117220c44f8c8903062ff2040c00106d101f60978733119e10d200bc07d002d00d6201837901d600d2001cbe1007a088c16e83271976000c08f407d824a0202034c00106d900fe08d8186803b2f840458311003a03f40e681c715e600f40b78c3b007633fc63c848d08f6092409e862308e2006c59a808f16c2269c0088c36803b0c440458b8d0aae01a401e816f08fe30ec037896708f6046401880df15862d844d3836502261b2c33e801d16a20a3c01f4069811600f40b781610492043403e847b0596026c607401d95e600740818005015e01a404781f91669022e307807b0115020e09685d50231012e0aa88c518fd011e0c7804a80730054018c1530231004e1088adc802301a423540018072004400080b9017a05745fd816f01fa3564642847708f2037c5288013008e03242aa80cb0baa005407980311675004e048800117f6004c00a8082812300e4000842101be004c634801114a232146ac80fd17f630ec10c85d50061004e000816f08ee02e42aa824b0025020e6428c3b017a0f1445640478242042c0e9815f012100e60008d5900220a5401c80fd03a500e600880f1017205740d88046802305a4000c0df000232841c740018022069405e814d01ee21f404184ed017202f40ae803d0072035c17880fd057e097c000812b01420d1423e4083834a004405e80f7029a003c1a881330469004609b803d017a06940078039010602e41808011045a0bcc18d4137807a02f40078039010602e41808011045a12fc01a85950af22e02008c595002215e41198b408023004459d8411082a20f2096cba707b22cea094c32106ae1c4a07dcb5d15c62d8458283811659031607d80c480e70f8c039405780ae090a035c1bf00d503160b380c480eb04e403a411b819208a208cc7fd072622c208bc27515750456152800f0545033624980cc822305dc0ed410f88b60d4a07bc477090216a426a40f586fa10e2059c0b30d19027604e82f481db2d2459b85c3169903ae19983e8813b00f461d4073813a158c03940e3896624d206cc5bf0231033619187ff1226051a063c12b04b902d601d80f48167167c2ee85730c861bb407640a9968e2d0c1a58b4e812f0f441c980b4810b156c104891681032d7c36e8b5480ff0d74209840b130501f60b080c9078101ce138800f017d01be2ab816f026e0052025c177002900ce27c8952805308cc008c3990f59003e0078c570021004e015804a801f1314150801102ba00cc007801305ca04b40e9811b190218246648115012214c426d401385420574007806f0066004406384ab002600a40ae8011025211342278cc91841004e00882a102ba003c019801300e604a422782ee80e7004415084ab02ba003c03780c70053050409f816e8027004c00882a109560574007806f044a158c2b2816f0152069a009c011098a0a840e384ab02ba003c03780c7090a179c08b850307fa09ec014400f898a00cc00880bd199203f405c80bd054200440e98c8500e60a64007825f018e06ec042810b07fa004a007c15d001e036403e40338022163426285570caa163c1698a4b17c1004600882a10aae043c1c8801100660a842ab810f0182119c220401180fe00f4008407f97c200440d28cc70a9d0146294808080670684008c169002203f400880b90542155c08780eb05ba0c0406b8083012e138422883748023038c2ab81510542030426c861d02ba01bc087829f0962095c00880db01ee0574059829f02de0c7423d899900a203340ee8033022101460b7847b00760c4419f807e802305740378a5b195601441d5801081c7054415084d902ba01bc071811b14b633c40e9816f08f20b3c04841518542155c087839081df10fc1fb896280e7363c2b28bed0956321462b827100e633a412680ef19f1051e191849305d9046624c806717de1b0c23786f68227007c24b88fa8053044c0148118823f155c00a40e381fa0da206cc0d9023e074a008cd8508f235642ab80110812074a059c1130165020e06b804a804f05740a380270106038a09fc0390095011e023816c80b3011c02c4057808e015a09ec047073904ae02383428233011c08c411f808e0c2a03ac04700e9045602382388223011c2744055808e0152085c047022103fe02383bc81ef011c1d44001808e0002062c04702b5030e02382fe8167011c0f640a7808e079204bc04703b100a602380288127011c0954091808e0c2c0dd4069840a081c579404b808e05741c2401382fe004a01fc8b31132227413e8890804b14bc0854015831e00540ea8cd9007e05a40088311007604fc02581dd063a06ac52680df08ae3614003808f08f611dc4e9813b1ab2036c03f80a7022a0c3c10a8024809700fc22b80690095001e0038aee804b0e244d3834d012202cc057845501260bb4360868f004a084425c4025969a00945814093956a040c5a140918cee19e433286c70482) (ReplayFast.packedGroup 6 0xf2401c805b039611940114009800a155c04e8461001e00f401d825d018e01e4210886708ee092c01c4005801200142ab85d5001600f401c400b8aae06640158025017600c40af8279002e011a004c00500120664015802507d2004a004c311001602742ab8008804b066401f400b8172002a00bc63501a5004e0ef81110c6a326a002c0290766003c0de809d001a0c441188d850346037c09d8479002e004c00180070042121c002801f055e0964153801d0b7a2d640198b1a803f000c21885bd163e30f45b040138b76038406d809d01be0fcc6c2847b08f206840d1800f053a182c303825707e2003400980a5069e0c0c03840138126031401280150026103200bc02901c2036c04e80df07e6361423d84790342068c09d83b3001e06f40068311005a000c00380210712121c002801f006e17d43058017012603140128015068a132c01a401787e202941a789d7002d00de15380b50555007e0d18d8501be06840168007013a04ec31680b70162202c026801f05d900161c483b3001a0c440808059004a0d1422186710cea19e4365800505d60132016c1a108fe043403781188053003c00681d2804b014c507402393ca014200ec0290039008604e8abb15860f3c08b8abf01562ad41c482d7028e0c8c36086c70d8602143848667155e008455c832f157e00540688aac80432aec2ac85bd1a321b842718aaf1562003400180e900322ab200bc0291089002e04e8557002e082c5a88489004a000c5c58af316c200842498ac3019e044c0e181030d8a0cc4035800b0082011458f8b730a0201dc02f4017802e00340014017806e078c0118273013a2d842ab8b8b09262bcc00b8b1f09ee14145b080211586256c067802d00861cac0a783310bc204143678897189500de0118b1f02ca02745b085571716124c5798021166a08045a08489000613dc01b81bd001e2b0c067802d00861cac0a781e9066219142a0804f020a038a01bc023163e2bcc59a82011682122400184f7013a2d842ab8b8b0926008401b8ac312b6033c01680430e56096419885f502020aa201bcaf3040206145a0402d96c2008456180cf187a02b4123402395e6008c59a8201149a2d02011c1c500f9007e3608bf1003d004e009801500c6054c1d889d300450096007807a80470134010800d005a000a00fc019039629340ea8699163e04c45894013960e048c586400f80ca321400781cd01fa004c00f820b1876009c09e84610791007e01483fa802707440018c85001e0ecc0e381cd01fa06f461d816f17f6027c23c84cd00220fc41f98007086e34740108323028e1b045f8801316a212a40428b2a8027004c58f8b351b222dca009c32301c90046235801100262cd2007c07f001e071c0e681d1003e015c30e84d901821ba44278d1f004a02a4011803680af003c0e881cd014200a400f8091073620fa007c1d1000603f400786e9134e00a404b40378052024405e839b04ed007e37480fd134d000e001802701be03f41888b3f158202745af801f00e600ac0cc80dd190a04245bf8b8d006e12642e080670d8e1c240c58b33013605a421081f30396057c02b407396fe00a4585809d000603f45608b5f003e037c59f8037019a020201bc09d16be000c1db83cb16ee01cc5c6400396fe00a40018037004e00f4188809d16be2bc403f8021079a2e240a386c30cce2e3404185bd071636140688b3308ea2c2a01bc027062202745af8af1006e155c00a845700322e341c58b32806f00a40018b3f171201fc2ea80368103000c5c440718aae01c203fca4b004d01f613081f5020e06e40b5817d022901e6032816e80eb08240c4406f831e01ba038c00d00e101b61af802480cb00f4013405d8baa054c02e406395de0474575405f804202bc33c86c7028a1b9c5c4400982a6002459d8adf16722cf45948b4106460212004c9a701f6017c0108aeb15e62bbc191800880bf005402f8aef16122df45c583411661017e02f80cd06460364586405f95d62c1c59783811701009e2ab802717c100c6642803080670acc3608365003e124c16b816503820d8c24a84d30065013e16b868b0225012e5af85fd16c100ce2a0803280132b64577800915b9005e6c081cd01fa1b6403683d31a2a222400b83f3004900de57882fb171900d62a282e3091e0192019c507016500b62a28128801b00341c840298aae009e006854e8033065c0a1400d88960034244804f005a07bc6a281eb0a5e29cc1bc85530cae052401380790032108c01a80288033122402781ef1a8a07ac006852f06f2009c539802d0aa6195c0a4831b065a32a4282801900be00da00cc019009600cc55e405f86f2022401a40378282009c03a808901d6018c5fb80ef15ad00b62448519009e00340b881eb0a5e0de40168087004e0224075810e80670a14046803300be01fa016c00d0a5e039c53940298636018c55d400d998e354c027853f0912146428b844b0a2a0b34099808b031e05c400683bf0102072404e81d1005a00dc18684810e5a00a201bc081077e0b3429f821300fa09ac014c09500520e1a006c04f011607bc28a844b0a2e1224267803719122644149852f001a084c1d3818c801b329406a800d17f9022e24485150266354c166844b0a2e1464027808b002a0464040814b01d9012e3f88815104a012c41040bd88a6)) (q (ReplayFast.packedGroup 3 0x144c40586ff17e212bc5898b1504062c7a008c02f0071002e155862d026a00e2004c9eb021a00740378060800f00f40b7847900021bc42ab80dd013a001c294833a800f029c02480fe800b0014003803b00a9001e00281c50012155c01d805d000e030c00d4007800a07140048557007a05bc04e800d09220ecc0078311011e0e240088007186e2d0c5b08b2d009601d2004c09d02ae118400283c9036207ea002c3b3001e02740068029000a11842ab80091b0a037c0d0801902f211ec1ff83c9002a03e412c824f0006001c08c8021003e2d7461e8b1c8013001404e800f001a00240ab80a3013a155c230803d07d2) (ReplayFast.packedGroup 2 0x4e292c1dc8001000a003c04e800d134e01b2000c00500d2037c00081c50aae0172000c0df01ba000401e800500d2003c0de809d001a074c2ab80bf02de029c10e8491013211dc0038009001617d4008811b03aa000c2658153068a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17535 : (runProg 6 (evenMask 217) (s17535,get4 s17535 0) p17535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h48 h68 h72 h76 h82 h88 h90 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s17535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4813 u72 72) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1291,Z6310,Z1291,Z1291⟩,Z2229,Z3197⟩,⟨⟨(R u79 Z340 79),Z5170,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1512,Z6588,Z1512,Z1512⟩,(R u113 Z2531 113),Z3452⟩,⟨⟨Z671,(R Z5539 u90 90),Z671,Z671⟩,⟨Z1789,(R (R Z7307 u24 24) u88 88),Z1789,Z1789⟩,(R u113 Z2745 113),Z3813⟩,⟨⟨Z951,(R Z5802 u102 102),Z951,Z951⟩,⟨(R u40 Z2034 40),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z2986,(R Z4419 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4863 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1371,(R (R Z6362 u24 24) u88 88),Z1371,Z1371⟩,(R Z2319 u47 47),(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u65 Z447 65),Z5267,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1546,(R Z6688 u108 108),Z1546,Z1546⟩,(R u113 (R u82 Z2571 82) 113),Z3553⟩,⟨⟨Z716,Z5606,Z716,Z716⟩,⟨(R u40 Z1830 40),(R Z7429 u108 108),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R Z2804 u102 102),Z3875⟩,⟨⟨(R u82 (R u68 Z1010 68) 82),Z5851,(R u82 (R u68 Z1010 68) 82),(R u82 (R u68 Z1010 68) 82)⟩,⟨Z2096,Z7650,Z2096,Z2096⟩,(R u63 Z3024 63),Z4512⟩⟩,⟨⟨⟨Z194,(R Z4889 u72 72),Z194,Z194⟩,⟨Z1407,(R (R Z6398 u24 24) u88 88),Z1407,Z1407⟩,(R u48 Z2361 48),(R u127 Z3263 127)⟩,⟨⟨Z512,Z5312,Z512,Z512⟩,⟨Z1629,(R (R Z6957 u24 24) u88 88),Z1629,Z1629⟩,(R u113 Z2622 113),Z3632⟩,⟨⟨(R u79 Z748 79),Z5700,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1925 40),(R (R Z7511 u24 24) u88 88),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2860,(R Z4012 u72 72)⟩,⟨⟨Z1086,Z6108,Z1086,Z1086⟩,⟨Z2145,Z7763,Z2145,Z2145⟩,Z3087,(R Z4600 u102 102)⟩⟩,⟨⟨⟨Z262,Z5138,Z262,Z262⟩,⟨Z1478,Z6492,Z1478,Z1478⟩,(R u127 (R u79 Z2447 79) 127),(R Z3316 u112 112)⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z5486,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7084 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2671,Z3725⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5772,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1941,(R (R Z7530 u24 24) u88 88),Z1941,Z1941⟩,(R u113 Z2943 113),Z4184⟩,⟨⟨(R Z1180 u88 88),Z6244,(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2171,(R u63 Z3128 63),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4823 u72 72) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1298,Z6326,Z1298,Z1298⟩,(R Z2240 u108 108),Z3215⟩,⟨⟨(R u79 Z346 79),Z5178,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1516,(R Z6612 u108 108),Z1516,Z1516⟩,(R u113 Z2537 113),Z3460⟩,⟨⟨Z691,(R Z5550 u90 90),Z691,Z691⟩,⟨Z1813,(R (R Z7317 u24 24) u88 88),Z1813,Z1813⟩,Z2767,Z3823⟩,⟨⟨(R Z966 u81 81),(R Z5809 u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z7564 u24 24) u88 88),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,Z2990,(R Z4436 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4869 u72 72) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1388,(R (R Z6372 u24 24) u88 88),Z1388,Z1388⟩,Z2339,(R u127 Z3251 127)⟩,⟨⟨Z455,Z5275,Z455,Z455⟩,⟨(R Z1551 u90 90),Z6712,(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u113 Z2575 113),Z3575⟩,⟨⟨Z720,(R Z5618 u102 102),Z720,Z720⟩,⟨(R u68 Z1860 68),(R (R Z7489 u24 24) u88 88),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u63 Z2826 63),Z3880⟩,⟨⟨Z1048,Z5914,Z1048,Z1048⟩,⟨Z2130,Z7687,Z2130,Z2130⟩,(R u127 Z3049 127),Z4544⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5062,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z1426 76),Z6416,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2367,(R u63 Z3268 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5381,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1645,Z6978,Z1645,Z1645⟩,(R u113 Z2633 113),Z3639⟩,⟨⟨(R u79 Z752 79),(R Z5718 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1929,(R (R (R Z7517 u24 24) u88 88) u108 108),Z1929,Z1929⟩,Z2896,(R Z4028 u72 72)⟩,⟨⟨(R u82 Z1109 82),Z6120,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2149,Z7768,Z2149,Z2149⟩,Z3094,(R Z4620 u102 102)⟩⟩,⟨⟨⟨Z271,Z5147,Z271,Z271⟩,⟨Z1491,Z6536,Z1491,Z1491⟩,(R u48 (R u40 Z2471 40) 48),Z3324⟩,⟨⟨(R u15 Z622 15),Z5508,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1733,(R (R Z7089 u24 24) u88 88),Z1733,Z1733⟩,Z2684,Z3763⟩,⟨⟨(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),Z5788,(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90)⟩,⟨(R u40 Z1978 40),(R (R Z7537 u24 24) u88 88),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u113 Z2953 113),Z4248⟩,⟨⟨Z1242,Z6260,Z1242,Z1242⟩,Z2181,(R u127 Z3153 127),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4842 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,Z6344,Z1307,Z1307⟩,(R u48 Z2253 48),Z3222⟩,⟨⟨(R u1 Z414 1),(R (R Z5226 u90 90) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1529,(R Z6654 u108 108),Z1529,Z1529⟩,(R u49 Z2543 49),Z3508⟩,⟨⟨Z704,(R (R Z5556 u90 90) u102 102),Z704,Z704⟩,⟨Z1818,(R Z7348 u108 108),Z1818,Z1818⟩,Z2776,Z3854⟩,⟨⟨Z979,Z5817,Z979,Z979⟩,⟨(R u48 (R u40 Z2044 40) 48),Z7601,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,Z3003,Z4464⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4875 u72 72) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,(R (R (R Z6382 u24 24) u88 88) u108 108),Z1394,Z1394⟩,Z2347,(R u127 Z3255 127)⟩,⟨⟨(R Z482 u12 12),(R Z5283 u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6947 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2595 49),Z3593⟩,⟨⟨(R u15 Z731 15),(R Z5624 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1885,(R (R Z7498 u24 24) u88 88),Z1885,Z1885⟩,(R u127 Z2841 127),Z3885⟩,⟨⟨Z1057,Z6056,Z1057,Z1057⟩,⟨Z2135,(R Z7700 u108 108),Z2135,Z2135⟩,(R u127 Z3057 127),Z4568⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5104 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1437 76),Z6436,(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R (R Z2395 u102 102) u112 112),(R u63 Z3273 63)⟩,⟨⟨(R u79 Z555 79),Z5440,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1656 u88 88),Z6993,(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2647,Z3647⟩,⟨⟨(R u79 Z757 79),(R Z5753 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1933,(R (R Z7521 u24 24) u88 88),Z1933,Z1933⟩,(R (R Z2909 u88 88) u104 104),(R Z4048 u72 72)⟩,⟨⟨(R u82 Z1121 82),Z6148,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2153,(R Z7834 u108 108),Z2153,Z2153⟩,Z3119,Z4644⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z5156,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1499,Z6556,Z1499,Z1499⟩,(R u49 Z2518 49),Z3376⟩,⟨⟨(R u79 Z647 79),(R Z5518 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1759 u102 102),(R (R Z7093 u24 24) u88 88),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2697,Z3773⟩,⟨⟨(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R Z5793 u102 102),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90)⟩,⟨Z2019,(R (R Z7544 u24 24) u88 88),Z2019,Z2019⟩,Z2965,(R Z4372 u90 90)⟩,⟨⟨Z1273,Z6288,Z1273,Z1273⟩,(R Z2186 u108 108),(R u127 Z3166 127),(R Z4758 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4857 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1364,(R (R Z6354 u24 24) u88 88),Z1364,Z1364⟩,Z2295,Z3226⟩,⟨⟨(R u65 Z437 65),(R Z5238 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1536,Z6672,Z1536,Z1536⟩,(R u49 Z2549 49),Z3524⟩,⟨⟨Z712,(R Z5566 u90 90),Z712,Z712⟩,⟨(R u40 Z1823 40),(R (R Z7403 u24 24) u88 88),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2794,Z3864⟩,⟨⟨(R u82 (R u68 Z999 68) 82),Z5835,(R u82 (R u68 Z999 68) 82),(R u82 (R u68 Z999 68) 82)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z7637,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,(R Z3016 u90 90),Z4492⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4881 u72 72),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1399,(R (R Z6390 u24 24) u88 88),Z1399,Z1399⟩,(R u48 Z2351 48),(R u127 Z3259 127)⟩,⟨⟨(R u76 Z486 76),Z5295,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6953 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2606 49),Z3615⟩,⟨⟨(R u79 Z744 79),Z5662,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),(R (R Z7502 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z2850 127),(R (R Z3996 u72 72) u90 90)⟩,⟨⟨(R Z1074 u81 81),(R Z6084 u108 108),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2139,(R Z7736 u108 108),Z2139,Z2139⟩,Z3068,Z4588⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5114 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,Z6456,Z1447,Z1447⟩,(R Z2399 u102 102),(R u127 Z3294 127)⟩,⟨⟨(R u76 Z594 76),(R Z5464 u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7054 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2666,Z3668⟩,⟨⟨(R u15 Z766 15),(R Z5759 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1937 40),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u49 Z2920 49),(R Z4156 u102 102)⟩,⟨⟨Z1174,Z6168,Z1174,Z1174⟩,⟨Z2167,(R Z7847 u108 108),Z2167,Z2167⟩,(R Z3123 u108 108),Z4664⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u102 102),(R Z5160 u102 102),(R (R (R Z299 u66 66) u72 72) u102 102),(R (R (R Z299 u66 66) u72 72) u102 102)⟩,⟨Z1504,Z6568,Z1504,Z1504⟩,(R u113 Z2526 113),Z3417⟩,⟨⟨(R u79 Z658 79),(R Z5529 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1782,(R Z7132 u108 108),Z1782,Z1782⟩,(R u49 Z2719 49),Z3795⟩,⟨⟨Z941,(R Z5797 u102 102),Z941,Z941⟩,⟨(R Z2028 u104 104),(R (R Z7556 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2977,(R Z4392 u90 90)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),Z6300,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2197,Z3191,(R Z4776 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4815 u72 72) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1292,Z6312,Z1292,Z1292⟩,(R Z2236 u108 108),Z3200⟩,⟨⟨(R u79 Z341 79),Z5173,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1513,Z6596,Z1513,Z1513⟩,(R u113 Z2532 113),Z3454⟩,⟨⟨Z688,(R Z5541 u90 90),Z688,Z688⟩,⟨Z1796,(R (R Z7309 u24 24) u88 88),Z1796,Z1796⟩,Z2750,Z3814⟩,⟨⟨Z961,(R Z5805 u102 102),Z961,Z961⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z7561 u24 24) u88 88),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,Z2987,(R Z4420 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4865 u72 72),Z88,Z88⟩,⟨Z1375,(R (R Z6364 u24 24) u88 88),Z1375,Z1375⟩,Z2326,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z449 65),(R Z5268 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1547 u90 90),Z6696,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u113 Z2572 113),Z3560⟩,⟨⟨Z717,(R Z5608 u102 102),Z717,Z717⟩,⟨Z1832,(R Z7456 u108 108),Z1832,Z1832⟩,(R u63 Z2814 63),Z3876⟩,⟨⟨(R u82 Z1011 82),Z5852,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2107,Z7674,Z2107,Z2107⟩,(R u63 Z3025 63),Z4516⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4891 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1409,(R (R Z6400 u24 24) u88 88),Z1409,Z1409⟩,(R u48 Z2362 48),(R u63 Z3265 63)⟩,⟨⟨(R u15 Z531 15),Z5363,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1630 u24 24),(R (R Z6958 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2623 113),Z3633⟩,⟨⟨(R u79 Z749 79),Z5710,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1926 40),(R (R Z7512 u24 24) u88 88),(R u40 Z1926 40),(R u40 Z1926 40)⟩,Z2870,(R (R Z4016 u72 72) u102 102)⟩,⟨⟨Z1096,Z6112,Z1096,Z1096⟩,⟨Z2146,Z7764,Z2146,Z2146⟩,Z3091,(R Z4604 u102 102)⟩⟩,⟨⟨⟨Z263,(R Z5139 u102 102),Z263,Z263⟩,⟨Z1479,Z6500,Z1479,Z1479⟩,(R u48 (R u40 Z2465 40) 48),Z3317⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z5501,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7085 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2672,Z3729⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5773,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1942,(R (R (R Z7534 u24 24) u88 88) u108 108),Z1942,Z1942⟩,(R u113 Z2946 113),Z4208⟩,⟨⟨Z1235,Z6248,Z1235,Z1235⟩,Z2172,(R u63 Z3140 63),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4824 u72 72) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1300,Z6328,Z1300,Z1300⟩,(R u48 Z2243 48),Z3219⟩,⟨⟨(R Z349 u72 72),Z5186,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1519,Z6616,Z1519,Z1519⟩,(R u113 (R Z2540 u81 81) 113),Z3465⟩,⟨⟨Z694,(R (R Z5551 u90 90) u102 102),Z694,Z694⟩,⟨Z1814,(R (R Z7318 u24 24) u88 88),Z1814,Z1814⟩,Z2768,Z3842⟩,⟨⟨(R Z967 u81 81),(R Z5810 u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u40 Z2040 40),(R (R Z7565 u24 24) u88 88),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z2991,Z4444⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4870 u72 72) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1390,(R (R Z6378 u24 24) u88 88),Z1390,Z1390⟩,Z2342,(R u127 Z3252 127)⟩,⟨⟨Z459,(R Z5277 u102 102),Z459,Z459⟩,⟨(R Z1552 u90 90),(R (R Z6887 u24 24) u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u113 (R u82 Z2576 82) 113),Z3578⟩,⟨⟨Z721,(R Z5620 u102 102),Z721,Z721⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7490 u24 24) u88 88),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u127 Z2834 127),Z3881⟩,⟨⟨Z1051,(R (R Z6046 u24 24) u88 88),Z1051,Z1051⟩,⟨Z2131,Z7688,Z2131,Z2131⟩,(R u127 Z3050 127),(R Z4556 u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5072,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u76 Z1428 76),Z6420,(R u76 Z1428 76),(R u76 Z1428 76)⟩,Z2381,(R u63 Z3269 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5383 u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1653 u88 88),Z6980,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2634 113),Z3641⟩,⟨⟨(R u79 Z753 79),(R Z5720 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1930,(R (R Z7518 u24 24) u88 88),Z1930,Z1930⟩,(R Z2906 u104 104),(R Z4032 u72 72)⟩,⟨⟨Z1111,Z6132,Z1111,Z1111⟩,⟨Z2150,(R Z7782 u108 108),Z2150,Z2150⟩,Z3096,Z4628⟩⟩,⟨⟨⟨Z272,(R Z5148 u102 102),Z272,Z272⟩,⟨Z1495,Z6540,Z1495,Z1495⟩,(R u49 Z2509 49),Z3326⟩,⟨⟨(R u15 Z634 15),(R Z5509 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1735,(R (R (R Z7090 u24 24) u88 88) u108 108),Z1735,Z1735⟩,Z2690,Z3765⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z5789 u102 102),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1989,(R (R Z7538 u24 24) u88 88),Z1989,Z1989⟩,(R u113 Z2955 113),Z4252⟩,⟨⟨Z1248,Z6272,Z1248,Z1248⟩,Z2182,(R u127 Z3154 127),Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4847 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1310 u18 18),Z6348,(R Z1310 u18 18),(R Z1310 u18 18)⟩,(R u48 Z2254 48),Z3223⟩,⟨⟨(R u1 Z415 1),(R Z5228 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1530,(R Z6656 u108 108),Z1530,Z1530⟩,(R u49 Z2544 49),Z3510⟩,⟨⟨Z706,(R (R Z5557 u90 90) u102 102),Z706,Z706⟩,⟨(R u40 Z1819 40),(R (R Z7398 u24 24) u88 88),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2778,Z3858⟩,⟨⟨(R (R (R Z991 u4 4) u18 18) u24 24),Z5821,(R (R (R Z991 u4 4) u18 18) u24 24),(R (R (R Z991 u4 4) u18 18) u24 24)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z7608,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,(R Z3013 u90 90),Z4468⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4876 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,(R (R (R Z6384 u24 24) u88 88) u108 108),Z1395,Z1395⟩,Z2348,(R u127 Z3256 127)⟩,⟨⟨(R Z483 u12 12),(R Z5284 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6948 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2596 49),Z3595⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5645,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1894,(R (R Z7499 u24 24) u88 88),Z1894,Z1894⟩,(R u127 Z2846 127),Z3886⟩,⟨⟨Z1058,Z6062,Z1058,Z1058⟩,⟨Z2136,Z7702,Z2136,Z2136⟩,(R u127 Z3061 127),Z4572⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5106 u90 90) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u76 Z1439 76),Z6444,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2396 u102 102) u112 112),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z556 79),Z5441,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1657 u88 88),Z6999,(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2652,Z3649⟩,⟨⟨(R u15 Z760 15),(R Z5754 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1934,(R (R Z7522 u24 24) u88 88),Z1934,Z1934⟩,(R (R Z2910 u88 88) u104 104),Z4124⟩,⟨⟨(R Z1126 u88 88),(R Z6152 u108 108),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2154,Z7837,Z2154,Z2154⟩,(R Z3120 u108 108),Z4648⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R Z5157 u102 102),(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1500,Z6562,Z1500,Z1500⟩,(R u49 Z2521 49),Z3378⟩,⟨⟨(R u79 Z648 79),(R Z5520 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1760 u66 66) u102 102),(R (R Z7094 u24 24) u88 88),(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,Z2700,Z3774⟩,⟨⟨Z917,(R Z5794 u102 102),Z917,Z917⟩,⟨(R Z2024 u104 104),(R (R Z7545 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2966,(R Z4376 u90 90)⟩,⟨⟨Z1274,Z6292,Z1274,Z1274⟩,(R Z2188 u108 108),Z3175,(R Z4761 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z4859 u72 72) u102 102),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1366,(R (R Z6356 u24 24) u88 88),Z1366,Z1366⟩,Z2300,Z3227⟩,⟨⟨(R u65 Z440 65),Z5245,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1540,(R Z6676 u108 108),Z1540,Z1540⟩,(R u113 Z2568 113),Z3525⟩,⟨⟨Z713,(R Z5571 u90 90),Z713,Z713⟩,⟨(R u40 Z1824 40),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R Z2800 u102 102),Z3866⟩,⟨⟨(R u68 Z1004 68),Z5841,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z7640,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,(R Z3017 u90 90),Z4496⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z4886 u72 72),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1401,(R (R Z6392 u24 24) u88 88),Z1401,Z1401⟩,(R u48 Z2352 48),(R u127 Z3260 127)⟩,⟨⟨(R u76 Z489 76),Z5296,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2608 49),Z3616⟩,⟨⟨(R u79 Z745 79),Z5671,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z7507 u24 24) u88 88) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z2852 127),(R Z4000 u72 72)⟩,⟨⟨(R Z1075 u81 81),Z6096,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2140,Z7746,Z2140,Z2140⟩,Z3071,(R Z4592 u102 102)⟩⟩,⟨⟨⟨Z244,Z5127,Z244,Z244⟩,⟨Z1452,Z6460,Z1452,Z1452⟩,(R (R Z2400 u102 102) u112 112),(R u127 Z3295 127)⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z5467,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7068 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2667,Z3697⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5766,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z1938 40),(R (R Z7527 u24 24) u88 88),(R u40 Z1938 40),(R u40 Z1938 40)⟩,(R u49 Z2921 49),Z4160⟩,⟨⟨(R Z1176 u88 88),Z6236,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2168,(R Z7848 u108 108),Z2168,Z2168⟩,Z3124,Z4668⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5162 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1506,Z6572,Z1506,Z1506⟩,(R u113 Z2527 113),Z3418⟩,⟨⟨(R u79 Z659 79),(R Z5531 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,Z7133,Z1783,Z1783⟩,(R u113 Z2732 113),Z3797⟩,⟨⟨Z943,(R Z5799 u102 102),Z943,Z943⟩,⟨Z2029,(R (R (R Z7557 u24 24) u88 88) u108 108),Z2029,Z2029⟩,Z2978,(R Z4396 u90 90)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),Z6304,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2198,Z3194,(R Z4781 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1294,Z6316,Z1294,Z1294⟩,(R Z2237 u108 108),Z3201⟩,⟨⟨(R u79 Z343 79),Z5176,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1514,Z6600,Z1514,Z1514⟩,(R u113 Z2534 113),Z3456⟩,⟨⟨Z689,(R Z5544 u90 90),Z689,Z689⟩,⟨Z1799,(R (R Z7310 u24 24) u88 88),Z1799,Z1799⟩,Z2753,Z3816⟩,⟨⟨(R Z964 u81 81),(R Z5806 u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u40 Z2036 40),(R (R Z7562 u24 24) u88 88),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z2988,Z4424⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4867 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1376,(R (R Z6366 u24 24) u88 88),Z1376,Z1376⟩,Z2328,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z450 65),Z5270,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1548 u90 90),Z6700,(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u113 Z2573 113),Z3563⟩,⟨⟨Z718,Z5611,Z718,Z718⟩,⟨(R u68 Z1848 68),(R Z7480 u108 108),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u63 Z2815 63),Z3878⟩,⟨⟨(R u82 (R u68 Z1012 68) 82),Z5855,(R u82 (R u68 Z1012 68) 82),(R u82 (R u68 Z1012 68) 82)⟩,⟨Z2108,Z7683,Z2108,Z2108⟩,(R u63 Z3037 63),(R Z4520 u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4901 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1412,Z6410,Z1412,Z1412⟩,(R u48 Z2363 48),(R u63 Z3266 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5373 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1631 u24 24),Z6971,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2624 113),Z3635⟩,⟨⟨(R u79 Z750 79),Z5715,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1927 40),(R (R Z7513 u24 24) u88 88),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u40 Z2871 40),(R Z4020 u72 72)⟩,⟨⟨(R u82 Z1107 82),(R (R Z6114 u24 24) u88 88),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2147,Z7766,Z2147,Z2147⟩,Z3092,(R Z4612 u102 102)⟩⟩,⟨⟨⟨Z267,Z5141,Z267,Z267⟩,⟨Z1480,(R Z6516 u108 108),Z1480,Z1480⟩,(R u48 Z2466 48),Z3318⟩,⟨⟨Z618,Z5506,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7086 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2673,Z3735⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5777,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1943,(R (R Z7535 u24 24) u88 88),Z1943,Z1943⟩,(R u113 Z2947 113),(R Z4220 u102 102)⟩,⟨⟨Z1236,Z6252,Z1236,Z1236⟩,Z2179,(R u127 Z3151 127),Z4700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4827 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1301,(R Z6332 u108 108),Z1301,Z1301⟩,(R u48 Z2247 48),Z3220⟩,⟨⟨(R u40 Z368 40),(R Z5222 u90 90),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1520,Z6624,Z1520,Z1520⟩,Z2541,Z3467⟩,⟨⟨Z695,(R (R Z5552 u90 90) u102 102),Z695,Z695⟩,⟨Z1815,(R (R Z7319 u24 24) u88 88),Z1815,Z1815⟩,Z2769,Z3847⟩,⟨⟨(R Z969 u81 81),(R Z5814 u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R (R Z7566 u24 24) u88 88),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,Z2992,Z4448⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4873 u72 72) u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1392,(R (R Z6380 u24 24) u88 88),Z1392,Z1392⟩,Z2343,(R u127 Z3253 127)⟩,⟨⟨Z478,(R Z5278 u102 102),Z478,Z478⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6918 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 (R u82 Z2577 82) 113),Z3589⟩,⟨⟨Z722,(R Z5622 u102 102),Z722,Z722⟩,⟨Z1871,(R (R Z7491 u24 24) u88 88),Z1871,Z1871⟩,(R u127 Z2837 127),Z3882⟩,⟨⟨Z1052,(R (R Z6048 u24 24) u88 88),Z1052,Z1052⟩,⟨Z2133,Z7691,Z2133,Z2133⟩,(R u127 Z3051 127),Z4560⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5078,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1429,Z6428,Z1429,Z1429⟩,Z2384,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 Z550 79),(R Z5428 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1654 u88 88),Z6983,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2635 113),Z3642⟩,⟨⟨(R u79 Z754 79),(R Z5724 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1931,(R (R Z7519 u24 24) u88 88),Z1931,Z1931⟩,(R Z2907 u88 88),(R Z4040 u72 72)⟩,⟨⟨(R u82 Z1119 82),Z6136,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2151,(R Z7790 u108 108),Z2151,Z2151⟩,Z3112,Z4637⟩⟩,⟨⟨⟨Z273,Z5150,Z273,Z273⟩,⟨Z1496,Z6548,Z1496,Z1496⟩,(R u49 Z2511 49),Z3327⟩,⟨⟨(R u79 Z645 79),(R Z5510 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1736,(R (R Z7091 u24 24) u88 88),Z1736,Z1736⟩,Z2691,Z3767⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R Z5790 u102 102),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨Z1990,(R (R (R Z7541 u24 24) u88 88) u108 108),Z1990,Z1990⟩,(R u113 Z2956 113),Z4284⟩,⟨⟨Z1259,(R Z6276 u108 108),Z1259,Z1259⟩,(R Z2183 u108 108),(R u127 Z3162 127),Z4731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4849 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,(R (R Z6350 u24 24) u88 88),Z1341,Z1341⟩,(R u48 Z2259 48),Z3224⟩,⟨⟨(R u1 Z426 1),(R Z5234 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1534,Z6660,Z1534,Z1534⟩,(R u49 Z2546 49),Z3517⟩,⟨⟨Z707,(R (R Z5558 u90 90) u102 102),Z707,Z707⟩,⟨Z1820,(R (R Z7399 u24 24) u88 88),Z1820,Z1820⟩,Z2783,Z3860⟩,⟨⟨(R (R (R Z996 u4 4) u18 18) u24 24),Z5825,(R (R (R Z996 u4 4) u18 18) u24 24),(R (R (R Z996 u4 4) u18 18) u24 24)⟩,⟨(R u40 Z2046 40),Z7633,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R Z3014 u90 90),Z4484⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4877 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1396,(R (R Z6386 u24 24) u88 88),Z1396,Z1396⟩,(R u48 Z2349 48),(R u127 Z3257 127)⟩,⟨⟨Z484,Z5289,Z484,Z484⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6949 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2597 49),Z3613⟩,⟨⟨(R u79 Z742 79),Z5653,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1896,(R (R Z7500 u24 24) u88 88),Z1896,Z1896⟩,(R u127 Z2847 127),(R Z3980 u72 72)⟩,⟨⟨(R Z1070 u81 81),Z6064,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2137,Z7706,Z2137,Z2137⟩,(R u127 Z3062 127),Z4580⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5108 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1440 76),Z6448,(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R Z2397 u112 112),(R u127 Z3291 127)⟩,⟨⟨(R u79 Z557 79),Z5451,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,Z7014,Z1659,Z1659⟩,Z2664,Z3661⟩,⟨⟨(R u15 Z761 15),(R Z5755 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1935 40),(R (R Z7523 u24 24) u88 88),(R u40 Z1935 40),(R u40 Z1935 40)⟩,(R (R Z2911 u88 88) u104 104),Z4140⟩,⟨⟨Z1129,Z6156,Z1129,Z1129⟩,⟨Z2155,(R Z7843 u108 108),Z2155,Z2155⟩,(R Z3121 u108 108),Z4652⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R Z5158 u102 102),(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨Z1501,Z6564,Z1501,Z1501⟩,(R u49 Z2524 49),Z3380⟩,⟨⟨(R u79 Z656 79),(R Z5521 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z7123 u108 108),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,(R u49 Z2706 49),Z3793⟩,⟨⟨Z922,(R Z5795 u102 102),Z922,Z922⟩,⟨(R Z2025 u104 104),(R (R (R Z7552 u24 24) u88 88) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2972,(R Z4384 u90 90)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R (R Z6294 u24 24) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2189,Z3177,(R Z4766 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4860 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1369,(R (R Z6358 u24 24) u88 88),Z1369,Z1369⟩,Z2303,Z3228⟩,⟨⟨(R u65 Z441 65),(R Z5249 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1541,(R Z6677 u108 108),Z1541,Z1541⟩,(R u113 Z2569 113),Z3536⟩,⟨⟨Z714,(R Z5585 u90 90),Z714,Z714⟩,⟨Z1826,(R (R Z7408 u24 24) u88 88),Z1826,Z1826⟩,Z2801,Z3873⟩,⟨⟨Z1005,Z5845,Z1005,Z1005⟩,⟨Z2083,Z7643,Z2083,Z2083⟩,Z3018,Z4504⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z4887 u72 72),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1403,(R (R Z6394 u24 24) u88 88),Z1403,Z1403⟩,Z2358,(R u127 Z3261 127)⟩,⟨⟨(R u76 Z498 76),Z5297,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1606,(R (R Z6955 u24 24) u88 88),Z1606,Z1606⟩,(R u49 Z2610 49),Z3619⟩,⟨⟨(R u79 Z746 79),(R Z5675 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),(R (R Z7509 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2855,(R Z4004 u72 72)⟩,⟨⟨Z1076,Z6098,Z1076,Z1076⟩,⟨Z2141,(R Z7754 u108 108),Z2141,Z2141⟩,Z3085,(R Z4593 u102 102)⟩⟩,⟨⟨⟨Z247,Z5135,Z247,Z247⟩,⟨Z1470,(R Z6476 u108 108),Z1470,Z1470⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3297 127)⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z5471,(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7082 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2668,Z3703⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5768,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u40 Z1939 40),(R (R Z7528 u24 24) u88 88),(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u49 Z2932 49),Z4168⟩,⟨⟨(R Z1177 u88 88),(R (R Z6238 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2169,Z7850,Z2169,Z2169⟩,(R u63 Z3125 63),Z4672⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5163 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1507,Z6580,Z1507,Z1507⟩,(R u113 Z2528 113),Z3420⟩,⟨⟨(R u79 Z660 79),(R Z5532 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1784,(R Z7158 u108 108),Z1784,Z1784⟩,(R u113 Z2738 113),Z3799⟩,⟨⟨Z948,(R Z5800 u102 102),Z948,Z948⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,Z2981,(R Z4400 u90 90)⟩,⟨⟨(R Z1287 u81 81),Z6306,(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2203,Z3195,(R Z4782 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4818 u72 72) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1295,Z6320,Z1295,Z1295⟩,(R Z2238 u108 108),Z3213⟩,⟨⟨(R u79 Z344 79),Z5177,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1515,Z6608,Z1515,Z1515⟩,(R u113 Z2535 113),Z3458⟩,⟨⟨Z690,(R Z5545 u90 90),Z690,Z690⟩,⟨Z1812,(R (R (R Z7315 u24 24) u88 88) u108 108),Z1812,Z1812⟩,Z2755,Z3817⟩,⟨⟨(R Z965 u81 81),(R Z5808 u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z7563 u24 24) u88 88),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,Z2989,Z4432⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4868 u72 72) u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1381,(R (R Z6368 u24 24) u88 88),Z1381,Z1381⟩,Z2329,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z452 65),Z5271,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1549 u90 90),Z6710,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u113 (R u82 Z2574 82) 113),Z3572⟩,⟨⟨Z719,Z5615,Z719,Z719⟩,⟨(R u68 Z1854 68),(R Z7482 u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u63 Z2823 63),Z3879⟩,⟨⟨Z1046,Z5868,Z1046,Z1046⟩,⟨Z2125,Z7685,Z2125,Z2125⟩,(R u127 Z3045 127),Z4524⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5059 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1425,Z6412,Z1425,Z1425⟩,(R u48 Z2364 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5377,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1644,Z6972,Z1644,Z1644⟩,(R u113 Z2632 113),Z3637⟩,⟨⟨(R u79 Z751 79),Z5716,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1928 40),(R (R Z7514 u24 24) u88 88),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z2886,(R Z4024 u72 72)⟩,⟨⟨(R u82 Z1108 82),(R (R Z6116 u24 24) u88 88),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2148,Z7767,Z2148,Z2148⟩,Z3093,(R Z4616 u102 102)⟩⟩,⟨⟨⟨Z270,Z5145,Z270,Z270⟩,⟨Z1490,Z6518,Z1490,Z1490⟩,(R u48 Z2467 48),Z3320⟩,⟨⟨(R u15 Z621 15),Z5507,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R (R Z7087 u24 24) u88 88),Z1712,Z1712⟩,Z2678,Z3756⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5781,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1944,(R (R Z7536 u24 24) u88 88),Z1944,Z1944⟩,(R u113 Z2952 113),Z4232⟩,⟨⟨Z1241,Z6256,Z1241,Z1241⟩,Z2180,(R u127 Z3152 127),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4836 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1304,Z6336,Z1304,Z1304⟩,(R u48 Z2248 48),Z3221⟩,⟨⟨Z406,(R Z5224 u90 90),Z406,Z406⟩,⟨Z1528,Z6628,Z1528,Z1528⟩,(R u49 Z2542 49),Z3498⟩,⟨⟨Z702,(R (R Z5554 u90 90) u102 102),Z702,Z702⟩,⟨Z1817,Z7332,Z1817,Z1817⟩,Z2774,Z3848⟩,⟨⟨Z970,(R Z5816 u102 102),Z970,Z970⟩,⟨(R u40 Z2042 40),Z7567,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3002,Z4460⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4874 u72 72) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1393,(R (R (R Z6381 u24 24) u88 88) u108 108),Z1393,Z1393⟩,Z2344,(R u127 Z3254 127)⟩,⟨⟨(R Z481 u12 12),(R Z5282 u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6946 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2594,Z3591⟩,⟨⟨Z723,(R Z5623 u102 102),Z723,Z723⟩,⟨Z1873,(R (R (R Z7496 u24 24) u88 88) u108 108),Z1873,Z1873⟩,(R u127 Z2840 127),Z3883⟩,⟨⟨Z1053,Z6054,Z1053,Z1053⟩,⟨Z2134,Z7697,Z2134,Z2134⟩,(R u127 Z3056 127),Z4564⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5103 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u76 Z1430 76),(R Z6432 u108 108),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2393,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z551 79),(R Z5430 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1655,Z6986,Z1655,Z1655⟩,(R u113 Z2636 113),Z3644⟩,⟨⟨(R u79 Z755 79),Z5737,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1932,(R (R Z7520 u24 24) u88 88),Z1932,Z1932⟩,(R (R Z2908 u88 88) u104 104),(R Z4044 u72 72)⟩,⟨⟨(R u82 Z1120 82),Z6140,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2152,(R Z7809 u108 108),Z2152,Z2152⟩,(R Z3118 u108 108),Z4640⟩⟩,⟨⟨⟨Z281,Z5152,Z281,Z281⟩,⟨Z1497,(R Z6552 u108 108),Z1497,Z1497⟩,(R u49 Z2515 49),Z3375⟩,⟨⟨(R u79 Z646 79),(R Z5511 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1737,(R (R Z7092 u24 24) u88 88),Z1737,Z1737⟩,Z2695,Z3769⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R Z5791 u102 102),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨Z2016,(R (R Z7542 u24 24) u88 88),Z2016,Z2016⟩,(R u113 Z2958 113),Z4364⟩,⟨⟨Z1260,Z6280,Z1260,Z1260⟩,(R Z2184 u108 108),(R u127 Z3164 127),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4852 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1343,(R (R Z6352 u24 24) u88 88),Z1343,Z1343⟩,(R Z2266 u12 12),Z3225⟩,⟨⟨(R u65 Z434 65),Z5236,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1535,Z6668,Z1535,Z1535⟩,(R u49 Z2547 49),Z3521⟩,⟨⟨Z710,(R Z5563 u90 90),Z710,Z710⟩,⟨Z1821,(R (R Z7401 u24 24) u88 88),Z1821,Z1821⟩,Z2792,Z3861⟩,⟨⟨(R u82 Z998 82),Z5826,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z7634,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,(R Z3015 u90 90),Z4488⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4880 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1398,(R (R Z6388 u24 24) u88 88),Z1398,Z1398⟩,(R u48 Z2350 48),(R u127 Z3258 127)⟩,⟨⟨(R Z485 u12 12),Z5292,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6951 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2598 49),Z3614⟩,⟨⟨(R u79 Z743 79),Z5660,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),(R (R Z7501 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z2849 127),(R Z3984 u72 72)⟩,⟨⟨(R Z1071 u81 81),Z6080,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2138,(R Z7718 u108 108),Z2138,Z2138⟩,(R u127 Z3063 127),Z4584⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5112 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1442 u90 90),Z6450,(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R (R Z2398 u102 102) u112 112),(R u127 Z3292 127)⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z5452,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7027 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2665,Z3666⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5758 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1936 40),(R (R Z7525 u24 24) u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2912,Z4152⟩,⟨⟨(R Z1154 u24 24),Z6164,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2156,(R Z7846 u108 108),Z2156,Z2156⟩,(R Z3122 u108 108),Z4656⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R Z5159 u102 102),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1503,Z6566,Z1503,Z1503⟩,(R u113 Z2525 113),Z3412⟩,⟨⟨(R u79 Z657 79),(R Z5522 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1763 u66 66) u102 102),Z7131,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,(R u49 Z2707 49),Z3794⟩,⟨⟨Z935,(R Z5796 u102 102),Z935,Z935⟩,⟨(R Z2027 u104 104),(R (R Z7555 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2976,(R (R Z4388 u90 90) u102 102)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R (R Z6296 u24 24) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z2191,Z3185,(R (R Z4775 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4861 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1370,(R (R Z6360 u24 24) u88 88),Z1370,Z1370⟩,Z2304,Z3229⟩,⟨⟨(R u65 Z446 65),Z5266,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1542,(R Z6684 u108 108),Z1542,Z1542⟩,(R u113 Z2570 113),Z3543⟩,⟨⟨Z715,Z5598,Z715,Z715⟩,⟨(R u40 Z1829 40),(R (R Z7410 u24 24) u88 88),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R Z2802 u102 102),Z3874⟩,⟨⟨(R u68 Z1006 68),Z5850,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2095,Z7648,Z2095,Z2095⟩,(R u63 Z3019 63),Z4508⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),(R Z4888 u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1405,(R (R Z6396 u24 24) u88 88),Z1405,Z1405⟩,(R u48 Z2360 48),(R u127 Z3262 127)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z5301,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R Z1628 u24 24),(R (R Z6956 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2621 113),Z3620⟩,⟨⟨(R u79 Z747 79),(R Z5679 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R (R Z7510 u24 24) u88 88),Z1923,Z1923⟩,Z2859,(R Z4008 u72 72)⟩,⟨⟨Z1085,Z6100,Z1085,Z1085⟩,⟨Z2144,Z7755,Z2144,Z2144⟩,Z3086,(R Z4596 u102 102)⟩⟩,⟨⟨⟨Z261,Z5137,Z261,Z261⟩,⟨Z1471,Z6488,Z1471,Z1471⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3299 127)⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z5478 u102 102),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7083 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2670,Z3704⟩,⟨⟨(R u79 Z787 79),Z5771,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1940 40),(R (R Z7529 u24 24) u88 88),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u113 Z2940 113),Z4180⟩,⟨⟨(R Z1179 u88 88),(R (R Z6240 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2170,Z7852,Z2170,Z2170⟩,(R u63 Z3127 63),Z4676⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5164 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1510,(R Z6584 u108 108),Z1510,Z1510⟩,(R u113 Z2530 113),Z3451⟩,⟨⟨Z669,(R Z5535 u90 90),Z669,Z669⟩,⟨Z1787,Z7159,Z1787,Z1787⟩,(R u113 Z2743 113),Z3810⟩,⟨⟨Z949,(R Z5801 u102 102),Z949,Z949⟩,⟨(R u40 Z2033 40),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z2984,(R Z4412 u90 90)⟩,⟨⟨Z1289,Z6308,Z1289,Z1289⟩,Z2204,Z3196,(R Z4789 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17535 ok17535)
