import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s29580 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 9002758795676143108132) (lf 57349)) (node (lf 2214830097) (lf 963883583041880142) (lf 2214830097) (lf 2214830097)) (node (lf 139100906021037) (lf 1135030259721961524) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852630117) (lf 1099000917242314812) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624369291) (lf 3342661) (lf 6936777503711955402790) (lf 13624369291)) (node (lf 102816082649227) (lf 1008885487811067920) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832722061) (lf 90166329114632) (lf 14832722061) (lf 14832722061)) (node (lf 16175177957) (lf 828743699054886920) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 3219847) (lf 7453331383668640809016) (lf 12013707411)) (node (lf 532525) (lf 8265069170114444247064) (lf 532525) (lf 532525)) (node (lf 14430134419) (lf 860278798225293332) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 6789068428839538032652) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698111123) (lf 783720904101576748) (lf 14698111123) (lf 14698111123)) (node (lf 1515577) (lf 981879282807078956) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 105014501081126) (lf 15101305051) (lf 15101305051)) (node (lf 139105067180221) (lf 7748371182666264117268) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335435) (lf 3326229) (lf 7748434241857140441124) (lf 1335435)) (node (lf 303139) (lf 1080983770423492698) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241696) (lf 981897974504865856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1958119) (lf 134155384815684) (lf 1958119) (lf 1958119))) (node (node (lf 11610988683) (lf 3244369) (lf 9003074048749571244070) (lf 11610988683)) (node (lf 33538124898317) (lf 8265069165716397735952) (lf 33538124898317) (lf 33538124898317)) (node (lf 43435743043599) (lf 122608834625544) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 801731996492808200) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321931657349) (lf 783715955024183312) (lf 936849883469054008) (lf 86321931657349)) (node (lf 133602945163411) (lf 8264916049926136627228) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106587207) (lf 1004413777510744084) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 8707601870102859120652) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736230924) (lf 95668450885678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 66524279119897) (lf 9150566939844758159404) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810589) (lf 93464864260138) (lf 1810589) (lf 1810589)) (node (lf 1056891) (lf 6789203541226405904404) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 7453331372673524531236) (lf 10000375941)) (node (lf 1026915284114751620) (lf 7895891089861657165840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736550504854511682) (lf 1135039055815114816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136355549855972) (lf 1099000918181838922) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 5301723143) (lf 3539291) (lf 9002956957358282653738) (lf 5301723143)) (node (lf 103915460059277) (lf 9150287705672744402968) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192721) (lf 860277698176778252) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837136) (lf 1062947375842476040) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14429642887) (lf 878296495538143256) (lf 9002902924058358759484) (lf 14429642887)) (node (lf 64324987412501) (lf 1008892084880932892) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 1004400584444756004) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 828739301813977100) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730829) (lf 138551552344116) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399648923) (lf 927837185984954414) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095471648) (lf 122607492431922) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056383) (lf 8707691946493453205524) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1677860873) (lf 3440955) (lf 8707773020082839044132) (lf 1677860873)) (node (lf 319497) (lf 8043555114444149587984) (lf 319497) (lf 319497)) (node (lf 12175328513094792527882) (lf 9298167937122211463254) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 1062970465587028060) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435957257) (lf 3195245) (lf 891810587452407858) (lf 5435957257)) (node (lf 131403384971431) (lf 8855220865286147522584) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712273) (lf 1004413776973873164) (lf 1712273) (lf 1712273)) (node (lf 16309182643) (lf 945859281344233480) (lf 16309182643) (lf 16309182643))) (node (node (lf 828750302635278484) (lf 774708756574732316) (lf 945864778902454340) (lf 828750302635278484)) (node (lf 31339772796967) (lf 819749693805723692) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 122606553071652) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 1062926485121695756) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319063) (lf 113254932701248) (lf 1319063) (lf 1319063)) (node (lf 68723570860085) (lf 9298239972726016966702) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 105015709204536) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 8707773011286746021908) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 7305676355290286866468) (lf 155655)) (node (lf 4362346521) (lf 1117005970372755534) (lf 4362346521) (lf 4362346521)) (node (lf 138551150198956) (lf 1008906378532094006) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852564517) (lf 122609103093828) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 3260743) (lf 828753596807315494) (lf 24740957921293)) (node (lf 8633913991695816810658) (lf 819734301314039824) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15906513037) (lf 122606955347976) (lf 15906513037) (lf 15906513037)) (node (lf 16980484325) (lf 1062930883167813640) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013756563) (lf 3441021) (lf 8707709980683172020280) (lf 12013756563)) (node (lf 532497) (lf 9298122867041077215256) (lf 532497) (lf 532497)) (node (lf 133605092909203) (lf 860285395295158292) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 7748299120674179547148) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 878301994438541356) (lf 1286173) (lf 1286173)) (node (lf 66524279136309) (lf 1135001672419377196) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810651) (lf 945860936248999974) (lf 1810651) (lf 1810651)) (node (lf 141304224719037) (lf 6789149498030877360148) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 9002812838871671652388) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1117015863829921888) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1135020364117164096) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 122608834773062) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537279629) (lf 3227987) (lf 828755794488393770) (lf 10537279629)) (node (lf 3020201997) (lf 9150548910053085855760) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644899552838074382) (lf 115455096930312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943791) (lf 91265370996744) (lf 16040943791) (lf 16040943791))) (node (node (lf 702645114753925252) (lf 89619861864464) (lf 1062950674377670712) (lf 702645114753925252)) (node (lf 1089971177395601554) (lf 783712101364776988) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106488855) (lf 990873288258060308) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872528070710259515448) (lf 6936741460621285212172) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186381) (lf 1008901984982138926) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639513) (lf 9150666019036560490540) (lf 8120639513) (lf 8120639513)) (node (lf 794719) (lf 122606955724842) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 7674647256766074994708) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1105927) (lf 3326257) (lf 8117414159328276348964) (lf 1105927)) (node (lf 100617059360903) (lf 9297843639466133225488) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430101703) (lf 9150548944137946316878) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 1004423677142073424) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745239183) (lf 3342685) (lf 7305739413381651562546) (lf 11745239183)) (node (lf 130304812884133) (lf 6715389545532692463640) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271053890756624) (lf 1004393985764278284) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986896979) (lf 891813885987192840) (lf 7986896979) (lf 7986896979))) (node (node (lf 48929945346057) (lf 878304192119652376) (lf 9002920938456868274236) (lf 48929945346057)) (node (lf 31339638464533) (lf 8265069172313467502620) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882073) (lf 860290893927120932) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599027) (lf 828739303156154380) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939724) (lf 1008913531129298998) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102816351084699) (lf 1080959575597252654) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714698912) (lf 1004418177570586674) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1958111) (lf 7453331363877431509012) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1812045835) (lf 3350935) (lf 8707800041680603316260) (lf 1812045835)) (node (lf 3825508361) (lf 9297933711458680799248) (lf 3825508361) (lf 3825508361)) (node (lf 15772278987) (lf 9150666047623862812768) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 1099008059235991647) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 936836693155233932) (lf 3285391) (lf 8707755013380910923826) (lf 936836693155233932)) (node (lf 1071961176664260750) (lf 963853888912785432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16175079633) (lf 76972190007308) (lf 16175079633) (lf 16175079633)) (node (lf 68727597867109) (lf 120952453627912) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 101165808427158) (lf 878301993364799516) (lf 129749620555844) (lf 101165808427158)) (node (lf 101717107957927) (lf 1080958476085526572) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1062954526426628132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 9002956940865608237068) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 119859854393408) (lf 1269911) (lf 1269911)) (node (lf 35738221977645) (lf 102258876825652) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876131) (lf 1062972119954849848) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 8707809040083765051412) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 765702102512386084) (lf 1138821)) (node (lf 6510092321) (lf 1008923975214694486) (lf 6510092321) (lf 6510092321)) (node (lf 532543) (lf 8043744286519220420662) (lf 532543) (lf 532543)) (node (lf 1876133) (lf 14965997636) (lf 1876133) (lf 1876133))) (node (node (lf 9887652997286160605194) (lf 3244363) (lf 7674692302657953431590) (lf 9887652997286160605194)) (node (lf 1417261) (lf 963849490866372624) (lf 1417261) (lf 1417261)) (node (lf 129756332376204) (lf 122607894986760) (lf 129756332376204) (lf 129756332376204)) (node (lf 1957999) (lf 801730896981164040) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3383707) (lf 945857082321043512) (lf 1220629)) (node (lf 11216124835161132335120) (lf 9298167903037351002136) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 16443400341) (lf 846758098034458644) (lf 16443400341) (lf 16443400341)) (node (lf 16712130803) (lf 6272631652368769122316) (lf 16712130803) (lf 16712130803))) (node (node (lf 51129505521677) (lf 963864889196724268) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825655833) (lf 9150512896649229615148) (lf 3825655833) (lf 3825655833)) (node (lf 14832853149) (lf 1062972118746890278) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 6567806583544469602324) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 7674674287159932289060) (lf 2483101701)) (node (lf 1351717) (lf 1135039060579942512) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 1117010363385823296) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1099000917913403462) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988677) (lf 3424599) (lf 8707691958588081111082) (lf 11610988677)) (node (lf 7315234829) (lf 9150593946049359642640) (lf 7315234829) (lf 7315234829)) (node (lf 8191291231262545068174) (lf 122610311200776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 846770192460890120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838921751) (lf 981891930814890000) (lf 936852081955340348) (lf 5838921751)) (node (lf 31339638579237) (lf 963856087936040988) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003799) (lf 1098983322371915796) (lf 65426781003799) (lf 65426781003799)) (node (lf 13872528070710125068344) (lf 8707628891700623392780) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 103914654638229) (lf 1116999921649516590) (lf 103914654638229) (lf 103914654638229)) (node (lf 136351858475160) (lf 837765192095268910) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843423) (lf 1098971775352168490) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 9002812830075578630164) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 945846087204765732) (lf 2617368583)) (node (lf 1035927981531652258) (lf 702640711002193936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430036103) (lf 8855446074954330406990) (lf 14430036103) (lf 14430036103)) (node (lf 7181262891) (lf 1062972121699680338) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222791) (lf 3440993) (lf 8707691962986127622194) (lf 11745222791)) (node (lf 1062952877763674276) (lf 8043555118842196099096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027448465) (lf 1004403881369075724) (lf 14027448465) (lf 14027448465)) (node (lf 16577896691) (lf 101160975794184) (lf 16577896691) (lf 16577896691))) (node (node (lf 48930482233353) (lf 963877532842246168) (lf 8707809062073997606972) (lf 48930482233353)) (node (lf 64325524299813) (lf 8855446047466539712540) (lf 64325524299813) (lf 64325524299813)) (node (lf 1549304248486510616) (lf 90166329376804) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846315739) (lf 846753700323491852) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 102265520652346) (lf 270359) (lf 270359)) (node (lf 9224227824150620029082) (lf 8265105211006091182126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 860290895269298232) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 9002857866071852417044) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 5033517067) (lf 3506497) (lf 990882084149723172) (lf 5033517067)) (node (lf 90068884532267570048622626) (lf 8043564121643404345360) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15772246155) (lf 122606687084582) (lf 15772246155) (lf 15772246155)) (node (lf 13429788193594314407980) (lf 828739301008310280) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 3422724115) (lf 3252619) (lf 8707809056576439468082) (lf 3422724115)) (node (lf 4362461229) (lf 1134990677303001112) (lf 4362461229) (lf 4362461229)) (node (lf 1728595) (lf 1062926485121916940) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316468) (lf 114355115524104) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6107144219) (lf 107212853215260) (lf 9002956972751445442630) (lf 6107144219)) (node (lf 135802102669479) (lf 8264961094718503436332) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1098968476817285156) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 6125057704176870785044) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237135) (lf 131952334995520) (lf 1237135) (lf 1237135)) (node (lf 68723839311917) (lf 131948912050228) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892515) (lf 891816085010505788) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 9003074038853966594068) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 6936777502612443775012) (lf 1138823)) (node (lf 10805780625) (lf 1117010368419266646) (lf 10805780625) (lf 10805780625)) (node (lf 1564859) (lf 8265069188806141919290) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 129749620613188) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3490127) (lf 1062940778772856870) (lf 95117487743115)) (node (lf 7315234859) (lf 1116971880478670864) (lf 7315234859) (lf 7315234859)) (node (lf 44535523139655) (lf 12818350088) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 936838887815544840) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836931262867980292) (lf 3539327) (lf 7453376419664914595896) (lf 10182836931262867980292)) (node (lf 92487031319405306755432466) (lf 6715389547731715719196) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16376283284) (lf 81370236354580) (lf 16376283284) (lf 16376283284)) (node (lf 16577880279) (lf 738667309266403340) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569869) (lf 1116987276527599660) (lf 51131384569869) (lf 51131384569869)) (node (lf 35737953542169) (lf 9150548925446248644652) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980386013) (lf 860288695306485802) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 7748398204264028389396) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 8707691955289546227748) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 6420151563962208682000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459221259480481796) (lf 1080987063388209216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081637) (lf 990902975072010314) (lf 16712081637) (lf 16712081637))) (node (node (lf 3154255887) (lf 3359067) (lf 891806189405896746) (lf 3154255887)) (node (lf 59927477723149) (lf 702645109048705048) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712209) (lf 134148203995144) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 828760191729549320) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429659287) (lf 1116999919636250640) (lf 7453376421863937851452) (lf 14429659287)) (node (lf 33538661834773) (lf 8855274910680699322396) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 1004393987374891044) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 7748434228663000907788) (lf 16712114361) (lf 16712114361))) (node (node (lf 121508719763613) (lf 117660831105076) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064487979) (lf 1135002771930906670) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 860290894866645042) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 7453313349478921994260) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 7748524313849688014884) (lf 11208417415)) (node (lf 319525) (lf 6420241635954756255760) (lf 319525) (lf 319525)) (node (lf 1663051) (lf 8855419057754612645974) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 129749620613208) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 3162467) (lf 846774592386596914) (lf 1187857)) (node (lf 1433647) (lf 9297933715856727310360) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 76972189843468) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880275) (lf 103358656905224) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252200188107210760) (lf 1080971123154092056) (lf 8707854098070271393852) (lf 84628054252200188107210760)) (node (lf 93091568025198314593337364) (lf 8264925065921484406828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104575551798932480008470554) (lf 1004413778584485924) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846119099) (lf 8707709956493916209164) (lf 16846119099) (lf 16846119099))) (node (node (lf 778267) (lf 1116999922454822970) (lf 778267) (lf 778267)) (node (lf 35738222026805) (lf 8855446057362144362542) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 1004413779926663224) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 1098959680724041748) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13624254603) (lf 3195205) (lf 9003001990056021557284) (lf 13624254603)) (node (lf 96218878664843) (lf 9297942718657935556624) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832771275) (lf 122604941836296) (lf 14832771275) (lf 14832771275)) (node (lf 16175177963) (lf 1062926485121237000) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570453523) (lf 3449251) (lf 8707854092572713254962) (lf 5570453523)) (node (lf 925743) (lf 1008889885857677336) (lf 925743) (lf 925743)) (node (lf 12470512451469747699730) (lf 1099000914021089292) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114419) (lf 129749620555784) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537361547) (lf 1080971123422527516) (lf 1099008059235991640) (lf 10537361547)) (node (lf 9076653869361651925158) (lf 837764092986343468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 1004400584578973734) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 6936714443421567451156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826959) (lf 136352529055808) (lf 1826959) (lf 1826959)) (node (lf 68723570810909) (lf 981902372551442484) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 1004418178241675324) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 747687702660694052) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3211529) (lf 6567806592340562624548) (lf 90117)) (node (lf 4362346525) (lf 1008919577168183374) (lf 4362346525) (lf 4362346525)) (node (lf 139100906021021) (lf 1117024657037197364) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 108858027065412) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3162439) (lf 6936804525309719674918) (lf 13624500363)) (node (lf 129205167055019) (lf 1080943082922737680) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906463885) (lf 122606552645640) (lf 15906463885) (lf 15906463885)) (node (lf 16980517101) (lf 846758097832804360) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161191059) (lf 3375485) (lf 7674692312553558081592) (lf 14161191059)) (node (lf 368657) (lf 8043744270026546003992) (lf 368657) (lf 368657)) (node (lf 16309248211) (lf 1004393986301149204) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 6936642381429482881036) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 94568939159596) (lf 14698111115) (lf 14698111115)) (node (lf 35737953558581) (lf 1008900880973955116) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305051) (lf 122606687125542) (lf 15101305051) (lf 15101305051)) (node (lf 139105067049149) (lf 738671708655091732) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597579) (lf 3375385) (lf 801730899531415588) (lf 1597579)) (node (lf 319523) (lf 1117012567442522202) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 1008919572671742016) (lf 1597507) (lf 1597507)) (node (lf 2023655) (lf 909835982755938374) (lf 2023655) (lf 2023655))) (node (node (lf 86321394720901) (lf 3293521) (lf 8707664936990316838954) (lf 86321394720901)) (node (lf 59927477723179) (lf 8043744265628499492880) (lf 59927477723179) (lf 59927477723179)) (node (lf 100948774286038799349235726) (lf 111057050353672) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194319) (lf 828753594659684360) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537345173) (lf 878297594512916496) (lf 8707800052675719594040) (lf 10537345173)) (node (lf 133603213598867) (lf 8855211860285916020764) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426915254355) (lf 936830092729516052) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 9002749775282748817420) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 107214061174830) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543129) (lf 8855446056262632734764) (lf 4362543129) (lf 4362543129)) (node (lf 16980353181) (lf 122606955561002) (lf 16980353181) (lf 16980353181)) (node (lf 1056887) (lf 6936777493816350752788) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 7674692301558441803812) (lf 11074117765)) (node (lf 1368103) (lf 8264825971336519286800) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 8043744299713359953998) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 945870277333106768) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3178845) (lf 9003074050948594499626) (lf 5301985295)) (node (lf 130304812884139) (lf 9297861658262689251352) (lf 130304812884139) (lf 130304812884139)) (node (lf 1513271053890756686) (lf 738667311078342668) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1990771) (lf 1098976173398310920) (lf 1990771) (lf 1990771))) (node (node (lf 14429905047) (lf 878297595049787416) (lf 7748542341442337062972) (lf 14429905047)) (node (lf 33538930286629) (lf 1080949679992602652) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 828752495617966116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 7305739392490930634764) (lf 8389615675) (lf 8389615675))) (node (node (lf 6936696433977169445004) (lf 100066497396790) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138001394393267) (lf 963865983540789294) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471083827036192) (lf 1004411580500721714) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023663) (lf 9002839851673342902292) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9739988966106397196292) (lf 3506491) (lf 9002920925262728740900) (lf 9739988966106397196292)) (node (lf 3825524745) (lf 8264916043329066860560) (lf 3825524745) (lf 3825524745)) (node (lf 12175328519691862294538) (lf 9150666042126304673878) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 1062972122370768988) (lf 15772246187) (lf 15772246187))) (node (node (lf 87970662170764) (lf 3244397) (lf 945853783786160178) (lf 87970662170764)) (node (lf 131403384938639) (lf 9150368770466037219352) (lf 131403384938639) (lf 131403384938639)) (node (lf 16175079633) (lf 936825694683004940) (lf 16175079633) (lf 16175079633)) (node (lf 9224480056519836713138) (lf 990895278289027080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87971199107220) (lf 878296495806578716) (lf 1098987168514752580) (lf 87971199107220)) (node (lf 65424633258023) (lf 837764092583641132) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139035) (lf 990896932388569124) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727731888189) (lf 9002902897670079692812) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1319055) (lf 113262784528448) (lf 1319055) (lf 1319055)) (node (lf 33539064438813) (lf 837769590141796404) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 122607895248952) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 9002920916466635718676) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 7453250307880231714852) (lf 155659)) (node (lf 6509830169) (lf 1135020368882270286) (lf 6509830169) (lf 6509830169)) (node (lf 138551150198940) (lf 1116992771199598646) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 114355585286212) (lf 6778560549) (lf 6778560549))) (node (node (lf 80999653353768227677749252) (lf 3342663) (lf 8707691956389057855526) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 9150404794865009737744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906611341) (lf 122607492284424) (lf 15906611341) (lf 15906611341)) (node (lf 15906676909) (lf 1098959680723648520) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 3506557) (lf 9002857885863061717048) (lf 14161240211)) (node (lf 925761) (lf 8265123213309972791320) (lf 925761) (lf 925761)) (node (lf 8929206034056095482002) (lf 1004400583371014164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 666609716570521612) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 94568939257900) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543159) (lf 8043708252224643252268) (lf 4362543159) (lf 4362543159)) (node (lf 16980353243) (lf 1004418176765280294) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653501) (lf 6936723450620822208532) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1089541) (lf 3391773) (lf 6936804524210208047140) (lf 1089541)) (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 981902372551442496) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1062958370959122502) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611021453) (lf 3277139) (lf 7305739408983605051434) (lf 11611021453)) (node (lf 7315234853) (lf 8265123208911926280208) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300615) (lf 122609640030216) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 1062940778772611080) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 107212047908880) (lf 1098979471933505592) (lf 1237015)) (node (lf 1089973376418857106) (lf 8855220867485170778140) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426915254295) (lf 1062954525352886292) (lf 65426915254295) (lf 65426915254295)) (node (lf 113643749955258445950812216) (lf 7305676342096147333132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572230797) (lf 1008913530592428078) (lf 121506572230797) (lf 121506572230797)) (node (lf 136901614297241) (lf 9298239971626505338924) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 990896932791222314) (lf 778331) (lf 778331)) (node (lf 1007679) (lf 7748434233061047418900) (lf 1007679) (lf 1007679)))) (node (node (node (lf 1006706695) (lf 3162419) (lf 8707709969688055742500) (lf 1006706695)) (node (lf 127005875364007) (lf 6346382602065745772560) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503843527) (lf 9298122896727891165262) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 1062963868517261392) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892722831) (lf 3318163) (lf 7748461271151486107698) (lf 13892722831)) (node (lf 130303739076749) (lf 774702703086764056) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712335) (lf 1004396184787566604) (lf 1712335) (lf 1712335)) (node (lf 8255332435) (lf 909828284765110280) (lf 8255332435) (lf 8255332435))) (node (node (lf 31337759285257) (lf 107212584779800) (lf 7748569363040101335100) (lf 31337759285257)) (node (lf 64325255864357) (lf 8855364982673246896156) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769369) (lf 846766896274964516) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 8117396131735627300876) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414155484147122316) (lf 1080971125167358006) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138001260109995) (lf 1116988373153087534) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564941984) (lf 122607492595762) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 7674692292762348781588) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2885787659) (lf 3375425) (lf 9002947946860493013028) (lf 2885787659)) (node (lf 466953) (lf 783705503489703952) (lf 466953) (lf 466953)) (node (lf 13893197963) (lf 9298240000213807661152) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 1099008066416705644) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114359947894926) (lf 3178869) (lf 9002902918560800620594) (lf 114359947894926)) (node (lf 1071961176664227982) (lf 981868287690702872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 122604942458892) (lf 15101206673) (lf 15101206673)) (node (lf 68727597867061) (lf 129749620391944) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101165808427156) (lf 837759151358033948) (lf 1062970465587003460) (lf 101165808427156)) (node (lf 101717107957911) (lf 1116987273641361452) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 1062939679261450276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 1062926485121859596) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 123156241842240) (lf 1269903) (lf 1269903)) (node (lf 35738221977629) (lf 1080966172666970164) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 1099000916973879352) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 1062930883168370708) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 8707628904894762926116) (lf 1204357)) (node (lf 10805813401) (lf 1008923977362178134) (lf 10805813401) (lf 10805813401)) (node (lf 516155) (lf 927843783054721082) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 120952655151172) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652997285959254020) (lf 3260747) (lf 8117414160427787976742) (lf 9887652997285959254020)) (node (lf 3020251173) (lf 981863889644290064) (lf 3020251173) (lf 3020251173)) (node (lf 129757137682572) (lf 103358321360904) (lf 129757137682572) (lf 129757137682572)) (node (lf 7584211051) (lf 828752495148040200) (lf 7584211051) (lf 7584211051))) (node (node (lf 29139004497941) (lf 3408255) (lf 101160975892536) (lf 29139004497941)) (node (lf 1466419) (lf 9150666008041444212760) (lf 1466419) (lf 1466419)) (node (lf 16443482261) (lf 860290892853379092) (lf 16443482261) (lf 16443482261)) (node (lf 16712130791) (lf 6567779557548658819084) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537050976269) (lf 1008900885470511148) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639543) (lf 8043744281021662281772) (lf 8120639543) (lf 8120639543)) (node (lf 1843421) (lf 1098983323579875366) (lf 1843421) (lf 1843421)) (node (lf 139104127525053) (lf 6789167512429386874900) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 7748461263454904713252) (lf 4630585349)) (node (lf 3557138469) (lf 1135043458626453624) (lf 3557138469) (lf 3557138469)) (node (lf 178127595151426) (lf 1008926169741606976) (lf 178127595151426) (lf 178127595151426)) (node (lf 16712081639) (lf 936859779543466058) (lf 16712081639) (lf 16712081639))) (node (node (lf 11611119757) (lf 3178841) (lf 7674692304856976687146) (lf 11611119757)) (node (lf 33538124849165) (lf 9150666003643397701648) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297806) (lf 129755190755336) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 909820588183601160) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 1008913528579162128) (lf 945859281344299068) (lf 10268893331)) (node (lf 31339638579221) (lf 1080949679992504348) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151126) (lf 1098959680724262932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130805) (lf 6789203536828359393292) (lf 16712130805) (lf 16712130805))) (node (node (lf 121506840682645) (lf 10939269172) (lf 121506840682645) (lf 121506840682645)) (node (lf 136351858475160) (lf 95661807009838) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827035) (lf 1099000916034355242) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 6936804515414115024916) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 1062939679261229092) (lf 4765048839)) (node (lf 1035923583015338118) (lf 7600761199080276983824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 9150593980134220103758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 1098993765584617535) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706439) (lf 3490145) (lf 9002839868166017318962) (lf 13892706439)) (node (lf 1062944631225090188) (lf 8264916047727113371672) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206735) (lf 846753702135431180) (lf 15101206735) (lf 15101206735)) (node (lf 16846332147) (lf 990893079265738760) (lf 16846332147) (lf 16846332147))) (node (node (lf 48932092846089) (lf 981891931351760920) (lf 9002956967253887303740) (lf 48932092846089)) (node (lf 64325524299797) (lf 9298239962830412316700) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 122606552907812) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 7305757406889440149516) (lf 16846315707) (lf 16846315707))) (node (node (lf 778273) (lf 107214866481210) (lf 778273) (lf 778273)) (node (lf 9224227824150619963546) (lf 8855401021365870575662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1004406083345154104) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 891794094777991188) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9597722763) (lf 3522881) (lf 1062939679261392932) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 8264925050528321617936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 122607492390962) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788191944845590572) (lf 846753699786227720) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5570207763) (lf 3375481) (lf 9002956961756329164850) (lf 5570207763)) (node (lf 3154485265) (lf 819738699360550936) (lf 3154485265) (lf 3154485265)) (node (lf 50033618214931) (lf 1062972117002059788) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798452) (lf 1062963868517138440) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6107127827) (lf 963877533110681628) (lf 990900775847395398) (lf 6107127827)) (node (lf 100617327796375) (lf 8855256905078282829868) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 1099000915631702052) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 6272631656766815633428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564823) (lf 131948912074816) (lf 1564823) (lf 1564823)) (node (lf 68723839311901) (lf 136347495432244) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 1004411581171810364) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 6272640672762163413028) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 801730898189238308) (lf 1204359)) (node (lf 15100813465) (lf 1135024766928781398) (lf 15100813465) (lf 15100813465)) (node (lf 1564855) (lf 8043744288718243676218) (lf 1564855) (lf 1564855)) (node (lf 7449927751) (lf 129757338239044) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731940491) (lf 3539279) (lf 9002947947960004640806) (lf 9731940491)) (node (lf 33538124898341) (lf 1134986279256588304) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806795) (lf 6375899144) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449927727) (lf 90165859352584) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321931657363) (lf 123158389325859) (lf 891813887195267128) (lf 86321931657363)) (node (lf 92487031319406406267060242) (lf 6862963500321660567580) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134155184259220) (lf 122605479165972) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577880247) (lf 7305649320498383061004) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127537679366701088780) (lf 1116999921515298860) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 66524816023605) (lf 9298122878036193493036) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101304989) (lf 1004403883382341674) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513899808129212) (lf 765693306419363860) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 9002839860469435924516) (lf 2483200005)) (node (lf 94569074278532) (lf 684626311687372816) (lf 94569074278532) (lf 94569074278532)) (node (lf 1459221259480481796) (lf 1117015860944044096) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974501) (lf 1004423676739420234) (lf 1974501) (lf 1974501))) (node (node (lf 5301739535) (lf 3391835) (lf 1062942977796112426) (lf 5301739535)) (node (lf 103915460059301) (lf 7895909108658213191704) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192783) (lf 134155384815624) (lf 62128917192783) (lf 62128917192783)) (node (lf 17248952557) (lf 846774590507466760) (lf 17248952557) (lf 17248952557))) (node (node (lf 12282159251) (lf 1135014318145765392) (lf 7748524327043827548220) (lf 12282159251)) (node (lf 64325524299827) (lf 9297996768450533867548) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951430) (lf 860280998322323492) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018041) (lf 8707664920497642422284) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914386137229) (lf 119859854393396) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558541550665754) (lf 819750793988456494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800657) (lf 1004406082942500914) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056439) (lf 7674674278363839266836) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 8707755005684329529380) (lf 13355901063)) (node (lf 3825524773) (lf 774698304234946576) (lf 3825524773) (lf 3825524773)) (node (lf 50033081278475) (lf 9150566962934502342742) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 129757338239064) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957193) (lf 3260771) (lf 8117414167024857743410) (lf 1140957193)) (node (lf 3154468903) (lf 783709902341521432) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595473) (lf 122604942295052) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880243) (lf 891816085010481160) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107194376) (lf 1116982327987077144) (lf 9003002003250161090620) (lf 84628054252200188107194376)) (node (lf 93091568025196665124454420) (lf 8855220876281263800364) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608357357961242) (lf 936838888822538276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 9002857861673805905932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 188431) (lf 1135009371618508858) (lf 188431) (lf 188431)) (node (lf 35738222026781) (lf 9150593962542034059310) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 1004417078461595704) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 7453376399873705295892) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11476787339) (lf 3227973) (lf 9003074047650059616292) (lf 11476787339)) (node (lf 129204361732267) (lf 819734300642934800) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906513099) (lf 81370235961352) (lf 15906513099) (lf 15906513099)) (node (lf 16980484331) (lf 738671705165299720) (lf 16980484331) (lf 16980484331))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 9003001997752602951730) (lf 82814444134824463330082835)) (node (lf 4362461201) (lf 1080947480969347096) (lf 4362461201) (lf 4362461201)) (node (lf 12470512453668770955282) (lf 860277698713649172) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549875) (lf 1062970465587003400) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550643867) (lf 1116999920441557020) (lf 12550643867) (lf 12550643867)) (node (lf 9076653869361651925142) (lf 8855274919476792344620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846489067610) (lf 860288695038050342) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067245805) (lf 738671707312914452) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627507527822) (lf 138549404860480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68723570745373) (lf 1008923970718318644) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990819) (lf 122608163684412) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 7674593222366639472676) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 6789167521225479897124) (lf 155653)) (node (lf 6509830173) (lf 1008919579315667022) (lf 6509830173) (lf 6509830173)) (node (lf 139100905906333) (lf 1135039055815114804) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693605) (lf 122608834625604) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 828753595465138214) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 1116971880478572560) (lf 129205167022219) (lf 129205167022219)) (node (lf 15906611409) (lf 105014500835336) (lf 15906611409) (lf 15906611409)) (node (lf 139104396091565) (lf 81368424022024) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013723795) (lf 3391869) (lf 846777890921480248) (lf 12013723795)) (node (lf 925741) (lf 8265105198911463276568) (lf 925741) (lf 925741)) (node (lf 16309182611) (lf 860280997248581652) (lf 16309182611) (lf 16309182611)) (node (lf 1135043461982863588) (lf 666609715228344332) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14698373275) (lf 107213926858796) (lf 14698373275) (lf 14698373275)) (node (lf 3825655861) (lf 1080958476085624876) (lf 3825655861) (lf 3825655861)) (node (lf 139103322218715) (lf 1004411579695415334) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 8707601874500905631764) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3424537) (lf 8117369123332002562084) (lf 1335443)) (node (lf 352291) (lf 1135026965952036954) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1080977167783411776) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 936857580520210502) (lf 1892551) (lf 1892551))) (node (node (lf 95117487743109) (lf 3342673) (lf 9002812842170206535722) (lf 95117487743109)) (node (lf 59926403964941) (lf 8265105194513416765456) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 122609103093768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 846767993437601800) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268876933) (lf 107212047810576) (lf 9002947957855609290808) (lf 10268876933)) (node (lf 837769598262853778) (lf 9297933718055750565916) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587159) (lf 1004418175557320724) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926621122649) (lf 6936723446222775697420) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 103914386186389) (lf 927848737299611694) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120705081) (lf 9150593961442522431532) (lf 8120705081) (lf 8120705081)) (node (lf 16980353181) (lf 891806191083634730) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 801722102096216084) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 7748479277853414228004) (lf 11074183301)) (node (lf 3691372583) (lf 8855121781696298680336) (lf 3691372583) (lf 3691372583)) (node (lf 12027736546106338197510) (lf 8265105228598277226574) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 114355585351760) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956875) (lf 3244381) (lf 6936804531906789441586) (lf 9731956875)) (node (lf 130303739125901) (lf 6420241640352802766872) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513262256791076880) (lf 1004392886252634124) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7852679251) (lf 846777889042399240) (lf 7852679251) (lf 7852679251))) (node (node (lf 1253401) (lf 107212584681496) (lf 8117477222917199183932) (lf 1253401)) (node (lf 33538930286613) (lf 1134992876326354972) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769431) (lf 860288694903832612) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255266907) (lf 7674674273965792755724) (lf 8255266907) (lf 8255266907))) (node (node (lf 8117288054694580748428) (lf 107214598045750) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399583387) (lf 981880382318706734) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890896033) (lf 1004413779524010034) (lf 123709890896033) (lf 123709890896033)) (node (lf 2023647) (lf 846758098370002964) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1138699) (lf 3522875) (lf 7748569349845961801764) (lf 1138699)) (node (lf 466981) (lf 8855211853688846254096) (lf 466981) (lf 466981)) (node (lf 99740291233317385788735498) (lf 8855446081551400173658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 1099000919389798492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936836693155233932) (lf 3309933) (lf 1062947375842623538) (lf 936836693155233932)) (node (lf 855780147877691534) (lf 819738698689445912) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206673) (lf 945832893937762316) (lf 15101206673) (lf 15101206673)) (node (lf 2007157) (lf 1062952873400696840) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635278484) (lf 89620667072540) (lf 945866977925742660) (lf 828750302635278484)) (node (lf 93696104730989123407855638) (lf 94562295382060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 990882084351082532) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 9002947933666353479692) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1564833) (lf 117660831105088) (lf 1564833) (lf 1564833)) (node (lf 68723570860077) (lf 100059853537332) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 1062954527768805432) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 936830092259754004) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 7674611236765148987428) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 981902377450422358) (lf 4362346513) (lf 4362346513)) (node (lf 1135011022429847708) (lf 8265069186607118663734) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1941733) (lf 115454224400447) (lf 1941733) (lf 1941733))) (node (node (lf 9887580933094851559428) (lf 3162443) (lf 846767993974652966) (lf 9887580933094851559428)) (node (lf 8633913990596238000266) (lf 837748699823554576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129757137731786) (lf 101159298072584) (lf 129757137731786) (lf 129757137731786)) (node (lf 16980484269) (lf 747687700647411720) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161436819) (lf 3539325) (lf 891813885987291192) (lf 14161436819)) (node (lf 925713) (lf 9298140881439586730008) (lf 925713) (lf 925713)) (node (lf 16443482323) (lf 860288693830090772) (lf 16443482323) (lf 16443482323)) (node (lf 7986798647) (lf 8707529812508821061644) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537051025421) (lf 107213926957100) (lf 33537051025421) (lf 33537051025421)) (node (lf 35737953558553) (lf 8265069181109560524844) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 122606687289382) (lf 14832853149) (lf 14832853149)) (node (lf 141304224522429) (lf 8707610881700160389140) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 872488965) (lf 3440925) (lf 828752495953510436) (lf 872488965)) (node (lf 1400995) (lf 1135030264486920288) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 1008923970718318656) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1062972120894373958) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 3342675) (lf 7748461266753439596586) (lf 95118293049477)) (node (lf 4094009357) (lf 8855419019271705673744) (lf 4094009357) (lf 4094009357)) (node (lf 113813078204559) (lf 14965997576) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 1098969576328445960) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691192343) (lf 927848735286345744) (lf 9003002001051137835064) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 837755296490618908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 1062930883168428052) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872496543863466033208) (lf 7748398199865981878284) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 121508719730843) (lf 1080959579020197934) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416630936) (lf 9298276000423524368428) (lf 12416630936) (lf 12416630936)) (node (lf 778327) (lf 1004423674591936554) (lf 778327) (lf 778327)) (node (lf 974943) (lf 801722103438393364) (lf 974943) (lf 974943)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 9002857874867945439268) (lf 2617319431)) (node (lf 127005338427527) (lf 6420169578360718196752) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893165191) (lf 8265123242996786741326) (lf 13893165191) (lf 13893165191)) (node (lf 7449960523) (lf 1098992666073096272) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745222795) (lf 3375457) (lf 828760193877082162) (lf 11745222795)) (node (lf 130304812884109) (lf 7600833261072361553944) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206735) (lf 801717705861644300) (lf 15101206735) (lf 15101206735)) (node (lf 8255332403) (lf 936849882931986440) (lf 8255332403) (lf 8255332403))) (node (node (lf 48929945329673) (lf 927848735823216664) (lf 8707800054874742849596) (lf 48929945329673)) (node (lf 64325255864341) (lf 8043744272225569259548) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248956297302) (lf 1004406082002976804) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980599003) (lf 8707691942095406694412) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615890572) (lf 1116999922186387510) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7010609527555859234970) (lf 1135002771931004974) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9445746397716005126304) (lf 1062972119552196658) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445859000902036996286) (lf 846758099712180244) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 5033271307) (lf 3408193) (lf 8707809048879858073636) (lf 5033271307)) (node (lf 1400875) (lf 783705504295010320) (lf 1400875) (lf 1400875)) (node (lf 15772377291) (lf 14965792776) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314408036) (lf 666609712007053320) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114359947894924) (lf 3277173) (lf 8707800049377184710706) (lf 114359947894924)) (node (lf 8781505959233624260750) (lf 1008889885857579032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948497) (lf 990868890211549196) (lf 16174948497) (lf 16174948497)) (node (lf 68727329300533) (lf 134148203773960) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1269787) (lf 878304192388087836) (lf 1099008059235991620) (lf 1269787)) (node (lf 135802102669491) (lf 1135001672419278892) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 1062972118612672548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 8707854071681992327180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 123158389325888) (lf 1564827) (lf 1564827)) (node (lf 68723839311925) (lf 1135009369000722484) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 103360468910140) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 1098959680724205588) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 9002776810074652622884) (lf 1335429)) (node (lf 10805813393) (lf 1080981571400237142) (lf 10805813393) (lf 10805813393)) (node (lf 516151) (lf 1080966172667019322) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 122610311200836) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887652997286160605188) (lf 3359055) (lf 8707709970787567370278) (lf 9887652997286160605188)) (node (lf 4094009387) (lf 1008885487811166224) (lf 4094009387) (lf 4094009387)) (node (lf 129757137731724) (lf 105015977410568) (lf 129757137731724) (lf 129757137731724)) (node (lf 7584211047) (lf 846766893925957640) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 1062950674377506872) (lf 10182728842672787832836)) (node (lf 32439284441139) (lf 6420241642551826022428) (lf 32439284441139) (lf 32439284441139)) (node (lf 16376365266) (lf 846758100181942292) (lf 16376365266) (lf 16376365266)) (node (lf 16712130775) (lf 6789140486433576091660) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237020685) (lf 1008913530458210348) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524279136281) (lf 8265105209906579554348) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 1099000915765919782) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 6936741465019331723284) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 828752497295687716) (lf 1409392645)) (node (lf 3557072901) (lf 5756068777307456864272) (lf 3557072901) (lf 3557072901)) (node (lf 178125514752004) (lf 1080983764853276736) (lf 178125514752004) (lf 178125514752004)) (node (lf 1974503) (lf 1004418179181199434) (lf 1974503) (lf 1974503))) (node (node (lf 6346382602072256233604) (lf 3211609) (lf 8117414162626811232298) (lf 6346382602072256233604)) (node (lf 59927477723173) (lf 9298239956233342550032) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125265038) (lf 129749620613128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194641) (lf 93464394285064) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268893319) (lf 1080953530431176720) (lf 1062952873400762428) (lf 10268893319)) (node (lf 64325255864371) (lf 1134992876326256668) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215052822) (lf 1099000914557960212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130745) (lf 6936777489418304241676) (lf 16712130745) (lf 16712130745))) (node (node (lf 103914654638221) (lf 13086752820) (lf 103914654638221) (lf 103914654638221)) (node (lf 16644513944) (lf 1008901980485484590) (lf 16644513944) (lf 16644513944)) (node (lf 1827031) (lf 860288695843356722) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 828743699860488212) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 1098968476817063972) (lf 11208351879)) (node (lf 1035927981061849222) (lf 8264843985735028801552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712327) (lf 9298167932724164952142) (lf 1712327) (lf 1712327)) (node (lf 16846266603) (lf 1099000918718709842) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892968591) (lf 3514795) (lf 846774591044419634) (lf 13892968591)) (node (lf 1062952877763674252) (lf 8855211858086892765208) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16174948559) (lf 1004406080392364044) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 1062950674377408520) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107210772) (lf 1008895936929988632) (lf 1062952873400926268) (lf 84628054252200188107210772)) (node (lf 64324987297813) (lf 6862972516317008347180) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 891802892548751396) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 7674692288364302270476) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 963877535123947578) (lf 221207) (lf 221207)) (node (lf 9224227823600260169882) (lf 9150548926545760272430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 122607895085112) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 945837291111743508) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10403029131) (lf 3547567) (lf 1098968476817227812) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 8855220860888101011472) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206509461643) (lf 105015709261880) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314358828) (lf 76970377445384) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5570224147) (lf 3408249) (lf 1062947375842787378) (lf 5570224147)) (node (lf 532527) (lf 9150404799263056248856) (lf 532527) (lf 532527)) (node (lf 12470512453668972421186) (lf 1098983321835044876) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250566708) (lf 1098992666072973320) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 6107389979) (lf 981891931620196380) (lf 9002956974950468698186) (lf 6107389979)) (node (lf 135801968418983) (lf 9150404810258172526636) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 860280998456541222) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 6567779561946705330196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826967) (lf 131954482479168) (lf 1826967) (lf 1826967)) (node (lf 33538661785629) (lf 138546787123252) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925315) (lf 1004413780195098684) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 6789149506826970382372) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 7305712384087305895972) (lf 1597575)) (node (lf 15100813457) (lf 1008926174237950042) (lf 15100813457) (lf 15100813457)) (node (lf 1564847) (lf 9298239979323086733370) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 134153237332036) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 3178833) (lf 1062940778773020710) (lf 95118293049483)) (node (lf 24741897609229) (lf 7896134284241535614992) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139599) (lf 14965833736) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449731119) (lf 1062939679260966920) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268876947) (lf 878285499884830736) (lf 7748542339243313807416) (lf 10268876947)) (node (lf 102816619585683) (lf 774704902110019612) (lf 102816619585683) (lf 102816619585683)) (node (lf 16376365204) (lf 891794096455729172) (lf 16376365204) (lf 16376365204)) (node (lf 16577781975) (lf 7748371178268217606156) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 1135001675037114412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825639449) (lf 8265123224305089069100) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218653) (lf 860290894329774122) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 8707628896098669903892) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 846766894463025188) (lf 4630683653)) (node (lf 125355869642914) (lf 6715299469142098378768) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 1135030259721961536) (lf 1630279) (lf 1630279)) (node (lf 2040037) (lf 1062960569982378058) (lf 2040037) (lf 2040037))) (node (node (lf 3154239499) (lf 3440987) (lf 9002902914162754109482) (lf 3154239499)) (node (lf 95119232770189) (lf 8043483061248158040088) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412305) (lf 666609717040283660) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177937) (lf 97861098684424) (lf 16175177937) (lf 16175177937))) (node (node (lf 14429642899) (lf 878287699444989976) (lf 8117459208518689669180) (lf 14429642899)) (node (lf 29140480991253) (lf 927827290380304412) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 765702102982148132) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 9002812825677532119052) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572181645) (lf 123158389325876) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558541550600218) (lf 837765192497971246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095537232) (lf 105015306387506) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056431) (lf 828743701202665492) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 9002902910864219226148) (lf 13356032135)) (node (lf 2617548809) (lf 774698305040252944) (lf 2617548809) (lf 2617548809)) (node (lf 12175328519692063694914) (lf 9298140915524447191126) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 134148203995224) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3309923) (lf 8707709977384637136946) (lf 44531361882121)) (node (lf 61026049810471) (lf 7895990173451506008088) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843409) (lf 891789698409218060) (lf 1843409) (lf 1843409)) (node (lf 16846315731) (lf 909830483788398600) (lf 16846315731) (lf 16846315731))) (node (node (lf 101715094462613) (lf 1116999920173121560) (lf 9003074060844199149628) (lf 101715094462613)) (node (lf 93091568025198314593222676) (lf 9150368781461153497132) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357895706) (lf 1004417077119418404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 891789696731480076) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614215221262) (lf 1135014320964337722) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311931) (lf 9298167915131978907694) (lf 68723839311931) (lf 68723839311931)) (node (lf 876579) (lf 1004418177973239864) (lf 876579) (lf 876579)) (node (lf 8658034753) (lf 8707754996888236507156) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13624270987) (lf 3260741) (lf 6936741474914936373286) (lf 13624270987)) (node (lf 129205167038635) (lf 79169132593168) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027415693) (lf 122605478772744) (lf 14027415693) (lf 14027415693)) (node (lf 15906726061) (lf 747678904554258440) (lf 15906726061) (lf 15906726061))) (node (node (lf 10134659219) (lf 3539321) (lf 9003074055346641010738) (lf 10134659219)) (node (lf 7583834159) (lf 1116976278525181976) (lf 7583834159) (lf 7583834159)) (node (lf 14698602707) (lf 738671709124853780) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028069) (lf 1099008059235991560) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698127515) (lf 1134996726765027356) (lf 14698127515) (lf 14698127515)) (node (lf 9076653869361651826838) (lf 927836086473326636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567305453124927516) (lf 1004403883113906214) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067245789) (lf 7305649324896429572116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1318945) (lf 138551552344128) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 1135024762163740724) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8929278100447367282850) (lf 1062954528037240892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 747687704002871332) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90119) (lf 3260681) (lf 6936741473815424745508) (lf 90119)) (node (lf 2214797329) (lf 1080977173353726030) (lf 2214797329) (lf 2214797329)) (node (lf 103916332482716) (lf 927841584031465526) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852564549) (lf 111057050353732) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3227975) (lf 7674674288259443916838) (lf 1155085)) (node (lf 6862972516324592599178) (lf 1134986279256490000) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832771213) (lf 122606686879752) (lf 14832771213) (lf 14832771213)) (node (lf 16175177901) (lf 936830091722391560) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 3416479) (lf 8117414170323392626744) (lf 14161207443)) (node (lf 4362444817) (lf 8855401009271242670104) (lf 4362444817) (lf 4362444817)) (node (lf 120410953375891) (lf 1004396185324437524) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 819749701120606252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 31339772813337) (lf 1116987273641459756) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 1004413778718703654) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 9002749779680795328532) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597587) (lf 3490073) (lf 8707664933691781955620) (lf 1597587)) (node (lf 417827) (lf 1080987068958376032) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1117005965339246656) (lf 581699) (lf 581699)) (node (lf 1892519) (lf 108858027212870) (lf 1892519) (lf 1892519))) (node (node (lf 9731940485) (lf 3162451) (lf 6936804527508742930474) (lf 9731940485)) (node (lf 4094009381) (lf 8855401004873196158992) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929432590) (lf 114355585286152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 936839987327189000) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312389) (lf 878301992559493136) (lf 990893079266000952) (lf 10537312389)) (node (lf 1089973376620322978) (lf 783712100559470620) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426915254343) (lf 122605479329812) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305946681) (lf 8707610877302113878028) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506572230805) (lf 963877534318641198) (lf 121506572230805) (lf 121506572230805)) (node (lf 66524816023577) (lf 9298167914032467279916) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 936842187357421610) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 7305712375291212873748) (lf 1007735) (lf 1007735)))) (node (node (node (lf 90169886736517) (lf 3309867) (lf 846766895805202468) (lf 90169886736517)) (node (lf 56628540137479) (lf 9150269686876188377104) (lf 56628540137479) (lf 56628540137479)) (node (lf 12027736550504384708614) (lf 8855401038958056620110) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 990906273606893648) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731956871) (lf 3277149) (lf 828760192534904882) (lf 9731956871)) (node (lf 103915460010125) (lf 774702702281457688) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271052884099088) (lf 860278797688422412) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679219) (lf 101159633616904) (lf 7852679219) (lf 7852679219))) (node (node (lf 13745439023113) (lf 878301993096364056) (lf 8707773033276978577468) (lf 13745439023113)) (node (lf 64325524332597) (lf 7896134290838605381660) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332287348761) (lf 1004403882979688484) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255135803) (lf 7748461250260765179916) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939732) (lf 963877534855512118) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001394393259) (lf 1008901980485582894) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564942032) (lf 936846585403932722) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2023615) (lf 7305757411287486660628) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1006739467) (lf 3244349) (lf 936838888352776228) (lf 1006739467)) (node (lf 303113) (lf 9150359758868735950864) (lf 303113) (lf 303113)) (node (lf 14698537163) (lf 9298239996915272777818) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 1099008064269221996) (lf 1941613) (lf 1941613))) (node (node (lf 114358941237388) (lf 3342701) (lf 1098976173398458418) (lf 114358941237388)) (node (lf 1071961176664260774) (lf 83567179104280) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948497) (lf 1004418175020449804) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867123) (lf 1098981670956531720) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 101165338640532) (lf 107212853116956) (lf 1098993765584617540) (lf 101165338640532)) (node (lf 93696104730989123407757334) (lf 1008900880973856812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1004423674189283364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 8707809035685718540300) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 119857706909760) (lf 1826977) (lf 1826977)) (node (lf 68723570860061) (lf 1116992771199516724) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1062950674377728056) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 9002947938064399990804) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 7748398213060121411620) (lf 1106053)) (node (lf 6509830161) (lf 981902379597906006) (lf 6509830161) (lf 6509830161)) (node (lf 138551150084252) (lf 9150512902146787754038) (lf 138551150084252) (lf 138551150084252)) (node (lf 2007269) (lf 6376063044) (lf 2007269) (lf 2007269))) (node (node (lf 9887652990688889487364) (lf 3195211) (lf 7305757421183091310630) (lf 9887652990688889487364)) (node (lf 8633913991695749628042) (lf 927820693310537744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120960239353996) (lf 105015708942344) (lf 120960239353996) (lf 120960239353996)) (node (lf 9298240007368016167084) (lf 765702099425329160) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 936849882932084792) (lf 7748434236364146507923)) (node (lf 7583834129) (lf 8855446045267516456984) (lf 7583834129) (lf 7583834129)) (node (lf 14832787605) (lf 1004403881905946644) (lf 14832787605) (lf 14832787605)) (node (lf 7986667575) (lf 9002677717688710758412) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888187405) (lf 927848737165393964) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524816023607) (lf 8855364991469339918380) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 1062954526560845862) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527037) (lf 9002758786880050085908) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 7305739405685070168100) (lf 1409359877)) (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 1080981565829988416) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1098987168514957382) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246853) (lf 3359063) (lf 828755795830571050) (lf 10537246853)) (node (lf 7315365933) (lf 8855446040869469945872) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092566125297862) (lf 120952655151112) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 828755793682972680) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838675991) (lf 963877532305375248) (lf 891816085010546748) (lf 5838675991)) (node (lf 33538930286643) (lf 85766202359836) (lf 33538930286643) (lf 33538930286643)) (node (lf 47834326425623) (lf 1062972117538930708) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259286072) (lf 765688908372852748) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 88521223348365) (lf 1080971124630487086) (lf 88521223348365) (lf 88521223348365)) (node (lf 16644513974) (lf 819750793317351470) (lf 16644513974) (lf 16644513974)) (node (lf 778319) (lf 1062972119015325738) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 8707664924895688933396) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 891802890871013412) (lf 4764803079)) (node (lf 819750800901554310) (lf 702640710196887568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503909063) (lf 8855419053356566134862) (lf 15503909063) (lf 15503909063)) (node (lf 8255266891) (lf 122609640079442) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892706443) (lf 3408225) (lf 8117396152626348228658) (lf 13892706443)) (node (lf 846771849111306380) (lf 7895981166252251250712) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174948559) (lf 1004400582834143244) (lf 16174948559) (lf 16174948559)) (node (lf 7718199347) (lf 945857082320945160) (lf 7718199347) (lf 7718199347))) (node (node (lf 48932092846101) (lf 963859940656201752) (lf 9002947960054632546364) (lf 48932092846101)) (node (lf 33538661720085) (lf 8855419025868775440412) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549291054346977304) (lf 105014366863396) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980598971) (lf 9002839847275296391180) (lf 16980598971) (lf 16980598971))) (node (node (lf 270363) (lf 1135014320695902262) (lf 270363) (lf 270363)) (node (lf 9224227824150620029098) (lf 8265069182209072152622) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564843680) (lf 1099000916571226162) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105473) (lf 8707709960891962720276) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2885804043) (lf 3440961) (lf 9002956954059747770404) (lf 2885804043)) (node (lf 32438747504683) (lf 7895990169053459496976) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698504331) (lf 122606552866852) (lf 14698504331) (lf 14698504331)) (node (lf 13429734148749317144620) (lf 738667307118723080) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1204243) (lf 3309941) (lf 9002947954557074407474) (lf 1204243)) (node (lf 385069) (lf 1116976278525083672) (lf 385069) (lf 385069)) (node (lf 132506252353681) (lf 1004423672578670604) (lf 132506252353681) (lf 132506252353681)) (node (lf 13724936103172250681444) (lf 1062960569982205960) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959660571) (lf 89620667170844) (lf 9002920943954426413126) (lf 3959660571)) (node (lf 101717107859607) (lf 819749694476828716) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1098983323445657636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 9003074034455920082956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826971) (lf 131948912050211) (lf 1826971) (lf 1826971)) (node (lf 35738221912093) (lf 123151745286196) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892547) (lf 122608163520572) (lf 1892547) (lf 1892547)) (node (lf 1157563659344281824) (lf 8707854076080038838292) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1597573) (lf 3391763) (lf 6789203550022498926628) (lf 1597573)) (node (lf 15100813469) (lf 1117010366271782998) (lf 15100813469) (lf 15100813469)) (node (lf 516143) (lf 1135009369000771642) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 129755190755396) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 3408207) (lf 9002857875967457067046) (lf 86321394720907)) (node (lf 3020251149) (lf 1080943082922835984) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 122608163454984) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 90164517175304) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836929063844724740) (lf 3506559) (lf 1098979471933341752) (lf 10182836929063844724740)) (node (lf 92487031301390908245950482) (lf 774704901304713244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14765670548) (lf 1004406080929234964) (lf 14765670548) (lf 14765670548)) (node (lf 16712130743) (lf 6936714439023520940044) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569877) (lf 1080971124496269356) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362543157) (lf 8855401020266358947884) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 1004400584847409194) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345131196) (lf 7305676346494193844244) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 8117396144929766834212) (lf 2483134469)) (node (lf 6778429477) (lf 6346364587667236257808) (lf 6778429477) (lf 6778429477)) (node (lf 1459221259480481796) (lf 1135026961187029056) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2040039) (lf 122609103208522) (lf 2040039) (lf 2040039))) (node (node (lf 1171471) (lf 3277145) (lf 8707709972986590625834) (lf 1171471)) (node (lf 59926403915789) (lf 6346382606463792283672) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 129757338238984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 1062942977795899400) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282175639) (lf 1080971122617221136) (lf 1098981670956597308) (lf 12282175639)) (node (lf 33538661834789) (lf 837755296893321244) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 860278799299035172) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018101) (lf 7305712370893166362636) (lf 17249018101) (lf 17249018101))) (node (node (lf 121506840682637) (lf 113262784528436) (lf 121506840682637) (lf 121506840682637)) (node (lf 1531963) (lf 1080959575597154350) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1004403883919212594) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 7305739396888977145876) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 7453376408669798318116) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 8855139796094808195088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1704134) (lf 8265123247394833252438) (lf 1704134) (lf 1704134)) (node (lf 15906726091) (lf 129749620555839) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600842263877932630150) (lf 3539297) (lf 7674692309255023198258) (lf 7600842263877932630150)) (node (lf 1062952877763625100) (lf 9150359763266782461976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448465) (lf 105012756250636) (lf 14027448465) (lf 14027448465)) (node (lf 16443662515) (lf 1098979471933243400) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252196339615170568) (lf 1008913529116033048) (lf 1098981670956761148) (lf 84628054252196339615170568)) (node (lf 93089501971846011145191444) (lf 783720897457799212) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 67626072694859) (lf 1004411579561197604) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 7748479264659274694668) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 1008913531397734458) (lf 221199) (lf 221199)) (node (lf 1548349) (lf 8265123225404600696878) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1004411580903374904) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 1062930883168206868) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11476770955) (lf 3178821) (lf 8707854084876131860516) (lf 11476770955)) (node (lf 102816082665643) (lf 9150368766067990708240) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 76972189384712) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 76971719622664) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570256915) (lf 3424633) (lf 1098976173398622258) (lf 5570256915)) (node (lf 385041) (lf 963853888912883736) (lf 385041) (lf 385041)) (node (lf 12470404365078690807826) (lf 1098955282677751820) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028083) (lf 120952453791752) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 1062970465587003480) (lf 10537361555)) (node (lf 7010591510958326464662) (lf 9297978762848117375020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 860285396503117862) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 6789140490831622602772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564815) (lf 136350381572160) (lf 1564815) (lf 1564815)) (node (lf 68723570810925) (lf 1008919572671742004) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925283) (lf 936852082962071612) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 6936723459416915230756) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 7674647265562168016932) (lf 1204363)) (node (lf 1008894837687255184) (lf 1008926176385433690) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 4362575929) (lf 963883575726948416) (lf 4362575929) (lf 4362575929)) (node (lf 6912794663) (lf 134148203995204) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246859) (lf 3211601) (lf 8707854085975643488294) (lf 10537246859)) (node (lf 59926403964965) (lf 8043708236831480463376) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 108858027065352) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 1098968476816801800) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312403) (lf 878287698908119056) (lf 909828285704781880) (lf 10537312403)) (node (lf 133603213631667) (lf 7895981168451274506268) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 1004411578487455764) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 738667310608580620) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280076) (lf 1135014320024813612) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8120639541) (lf 8855419034664868462636) (lf 8120639541) (lf 8120639541)) (node (lf 2072797) (lf 1004406082405629994) (lf 2072797) (lf 2072797)) (node (lf 9445872510601273245884) (lf 9002776801278559600660) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 7305757420083579682852) (lf 4630814725)) (node (lf 125355399856260) (lf 684626312492679184) (lf 125355399856260) (lf 125355399856260)) (node (lf 47834057990151) (lf 1117024657037197376) (lf 47834057990151) (lf 47834057990151)) (node (lf 2040049) (lf 1062972121162809418) (lf 2040049) (lf 2040049))) (node (node (lf 5301723147) (lf 3490139) (lf 8707809052178392956970) (lf 5301723147)) (node (lf 130303739125925) (lf 8264843990133075312664) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434513) (lf 1004384090159480844) (lf 62127843434513) (lf 62127843434513)) (node (lf 17248952529) (lf 945853783786012680) (lf 17248952529) (lf 17248952529))) (node (node (lf 12282159239) (lf 774708756306296856) (lf 8707755018878469062716) (lf 12282159239)) (node (lf 64324987412517) (lf 981870486714056732) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 1004396186398179364) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 6936804511016068513804) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730837) (lf 131954482479156) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399648939) (lf 8264979110216524578862) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095537184) (lf 97862910771250) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056415) (lf 8117396136133673811988) (lf 2056415) (lf 2056415)))) (node (node (node (lf 891803995751956615) (lf 3391803) (lf 7748542328248197529636) (lf 891803995751956615)) (node (lf 466983) (lf 7895981161854204739600) (lf 466983) (lf 466983)) (node (lf 12175256455500754599946) (lf 8855446079352376918102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 134155384815704) (lf 16846250187) (lf 16846250187))) (node (node (lf 5435957261) (lf 3178861) (lf 9002857882564526833714) (lf 5435957261)) (node (lf 96218744414351) (lf 8264925054926368129048) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974481) (lf 909804096918732812) (lf 1974481) (lf 1974481)) (node (lf 16846315699) (lf 936852081955274760) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715631349909) (lf 1135014318682636312) (lf 909835981346619460) (lf 101715631349909)) (node (lf 1499191) (lf 9297942734051098345516) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 1004418176631062564) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 945832893065232396) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319067) (lf 113254932676643) (lf 1319067) (lf 1319067)) (node (lf 33539064504349) (lf 9150666020136072118318) (lf 33539064504349) (lf 33539064504349)) (node (lf 106994141370981130044981282) (lf 101160975851576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 7748542319452104507412) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11476885643) (lf 3293509) (lf 8707628905994274553894) (lf 11476885643)) (node (lf 129204227498123) (lf 963849490866274320) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906611403) (lf 105014366601224) (lf 15906611403) (lf 15906611403)) (node (lf 139104396091621) (lf 801722100888010760) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403094675) (lf 3187075) (lf 846777889579302968) (lf 10403094675)) (node (lf 7583686673) (lf 7896134288639582126104) (lf 7583686673) (lf 7583686673)) (node (lf 16309215443) (lf 1004392886789505044) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 6051198665889813790732) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627475) (lf 1135014318951071772) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 963864884029161516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846287716380) (lf 860290894061338662) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067245757) (lf 7674584206371291693076) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 2214830105) (lf 963883580894396494) (lf 2214830105) (lf 2214830105)) (node (lf 103916399599773) (lf 1135026961187029044) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 1062972120223285308) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8707610890496253411364) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p29580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x772952c103233e48fc90852a38232208421d52a181e610e294fc60f0c8217b4382485791f2215a94ec27707992dae1808b6aa53708640755299832639e294bc6f1087623be43f88eea52b03c421c529386122a12948c055250e094a947c21b02d14a3633b867f0bf94a2e3e682e303f54a2602e863108a54a1e06880cd00514a162f7801d04a54a0e20d8717026e0dea940c5a90fc216fa93fc5950b9549f625d8b90a4f70c0c1828a96a4f3107406491b0a4ef04e493052758452189c8ce800f04a949ce10183db02de0672938c20511ae0674418c875106149be10c81608b8716a42e1526d8d421a7c2fe526b883604dc1bb526991a223de47c88f6a4cf189c32052658f661eec3ca4439884a00f408b88210871498e2188518a4c316d438e844f0a81497e3f291d324aa17f292ec42f0cc617f292dc0430596463a1e8c41907a149660ef81e902c1495e10d85caa4ab18bc31587cca4a709dc1e74317844e0c5a928c2ff1795493e3a783d0a3a71f948e9524d843205a2925c22b0c4e09421e9c41907a5492620c874f07a5491e3318083051949163e886eb0ee50bae20e82ea848308a430b8240a4530b9c2e7c6ad0d5217f22a8c5210aa113a627487ed0b9d474615291d09e173c2c0a9814d1e013c2e7a4814b1e152f9e325822500d648a413a919710152bbe06f80e11ce10e1e1c38aef248a2f941d38be6a48b0e341ca8bf295df0e1c5778ae5071e2b9a921c045025149063e98772a47f04e429f523d88321b4c36b83d4886f00e421b523b83be07a40b15239844a01c413a523184520b1c91852378daa145a8e8c6030c961094112806b0072474243fc8cb10fd48d60ef81e902d148ce30b8704a37b03cc01d8355238a46f408b481f9196207a11dc043047548c60218240a30f184c3c78704904322043e0c86910410bb63189186849b1f043de824d05d948be3eb8420a45b16a43ef84c10b8148ae21284378c0610da914c06b23d9464e3009192a44f1b1c0788117062e48960768818a44748043f187cca44310b42db85b508a547fe10e91fea43f1cd439d87cca43b053408b484b80e209ca076c8ff1095039e07681e301cd486e1148045047d486617c830b14d93fe67fc86090c0a45b27fcd0530c0241520b5c26704c23fe20b3c16703c205aa90bc10d0a150d9620a8364a42b00cc21b80630ff31fe443c5213806610da908c42d00ae0354229520f86d2461a906c029231a0c841bd520b8c220af4904c043231d481e0f281f701c948164679203920e20aa8d7c54b235d48063a587490bf947fe06480eaa3fb196c35842538456094a8c3c22b230d47ee30787390c8147e60b8855c896716dc06a84b2a3ef1d44281856aa3d321c4469c8d511a5478e020919f0051475620c875723a71a7c3e648e3847e011428e41cd8dc2043419441cb8396077c0e648458bbe47a43394803868203c408c47ff8c3e014c22347f99202200a3f9c6a50d8109c62f285e90bfe1844306860f206a44a4889912b044200fc3ff91f7220a474c11c91e3067e4754866887710f60cac3f987f9076e0efc42288e3215e192c13882f90cdd474e30890350c1a474a8fbc22123eb0d4415a82388fff21043ff887f23ab444c3088425206a00fc8ea51f38e9e1f328f8c7e50f2947be3b38672a3db00b406e808ea3d7220c43b4433884a10ca8f4c8df11fe23628f3c221006e0adc11c51e58c9219ba8f1c2210472471419f8fbd0202433221dc4250875478632582a50cdd477e1098164a3bb02d40d181af03f5476e21b867323b321ec8ebc8f111c547562ff8438a39b473442251d3855644a23fdc7fb11da1bca8e8c275108a1fcc43b843aa39f1c840a1837a911b22348e6c8ff10ed472e06d8ed0a393181c01e843aa38f1aec35b87cca38b18241aa8238a3871c840a1853ea38308140ee85bf1066244446651bf88561b1407984faa37b20fc40ec8e9103946ee0ee88bb120e20d28dcc7330e6e1f328dbc12f0e12056439791b5904e235447d51b383c6078417587c306f946c635282eaa35f1054096870b06ce1cbc429891111e546b63a6856aa357184411e51a9a3520aac1548e78a35339bc1588e9ca34f01dc05a51a58b62173a33ac62706de016412a46718cea174c33851a3a346057c09451a3a33e07ec0ae8128a3431924339519f81fe03f40fd519d845208ea259c6af09650ba620e82e88f3f16dc35784b68f3b1e743d8879ea30308bc8c0519b8b6e12ca8ccc8ff1119220e3f98882a32f23fc42251958fea223a8c9c7690ce522ae09c81fa910b1fec45547f58fea22128c8c60f20a90b9620e82e4a31f08a41204141827a0504014518d827e04ec014518b826a04cc01451898c1a1b028c3c05d04a9461642e89111205302e080832895eb0e5c1cf838518150e1e57a838707420e24579438795ea302c1c38afc95eb0e6c1c1839915e93cc615582a905263cc28c1d07305623c7a8c0c1010dae0ca28bfc22b0bda0c7c12b4f5b865e46048bf4f359e6a3c5c19f8f5aa303460c826833121bd0cbe8c08347065e0d0c81447b98f721ec40bd83d0a3070cd41a59018a2fb45f44fa892b05fe268a8bed17d135e0bec49b517fa2fe46068c0833b06a2405a8c0d03b066e434a8bfd02b218a0cfc885517d85fa0c3c4914a7785fa0c3c53b4435884a10d28bdc2110841) (ReplayFast.packedGroup 6 0xc34601533784ee1ec43da83d303d64c8a99ac16f26671d0c1de53318cb20a22455c5b511554b163f692c4a65f23b4436532d8242046c014459d8fce13742ce52b18b864ac40ac532b815e049c0e252dd8fce4b72994c2e505d61aa414652139086220246fc421104e0562386d18d06f9129e06184a68b331f9c2cc84dd0b8d02963ac856e8133029404c80288d371d0c0b784130af21f5410285a9119a233c42e920311da0ef41dd819d033e1dd43b9921300d6192c36380f10cde237c8cb80ed107209cc18b870d0d3620ea993c21901c54c9609b837a82ff1d4c0bf4323818e03aa0bfc17f06460f52991c27705d14c8645c8828a63f1fb497c531d88ee124298dc775263320c4486531783c607c40b15315826e0df2989c25306fd4b2696485c0a623189c129530f8d464a222cec2170b3a1732962c21725894c3630a823ca61705f42b653098cce1252983c4dd0b364c1610b85c8a60707ac072530182e215dc97fc7410ab94bf6109812303894bee0c287590ad94be610e9218a5ef199c24952f589c203a2979c0c905d14bc634487030f294bbe902819ea5db032496b52eb82ce04dc1d752e9a3d21702973c16f033d4b6e3f092daa5cb23bc21952e38b32495a970c74d0ad94b7e10e84e50b994b7610e8912904f209c43852db874622fa96cc0c904ee4b5e35282e8a5ab1abc17452d3858e08ea968c88510f94b3e3a0855aa59b02ec40052cb83e205a2964c775258f23b446752c58b361732961c045244d4b0640088cca55f1894952c60d0c814a760ee88daa52f181c94b52918c1a499a945c5710a3949fe10992aaa4f7027c014525f88921502929c74111e148be17591b124531ab432052278c2208fa90ec6a505cd486626e91a4a42b0434370832aa4271dcc3008774a41b107495251f98456497a8f7c41d2515477602091dca3b7106c90651c18b5247028e9c42523b5471611592aea37b107491451b7844e489a8d9c4252429238e11488e2a35f15248db517b84564a425f3c02f2439246630091ee922f0e548d7491588324a72489c5b124fd2446180927a921f0a945f3474b8e96474a483c41d24a5241618692189203104491748ff844246f247cc4252425212e328884a91e316ac8fc48d583ca46ca465c03b2389200e01e880284eb089413a4273844a09ca232c42908c917062d485c08883109c2204447884e111a1b3c41506cd118621484608473088411c431b844e0c6a18cc227063122fe208917a884310442104875807a10d227cc42b09f1110e2138442888b109c22244f5885613d227bc42b09ed15662d585588abb16ac2ae44a58b5e1292419c875106521ce43a887290cb21d4432485b90ea216a0eec8d503b920be46a882e9133235444c486991aa22fa413c8d5104d0036434800c909321a4424484390d2210a40ac8691029202643488088ffb232c3fe48a39196228a409c8cb1025214647c8850916323e445840fb920e03ea476c907120922ee48388ba90bf241c42f484f920e213a41dc9111075200648888009173244445c48af922222ba44ac91111292176488885c90a7244442948e991d223b2463c8e9118d22de47488b6918b23c446248a191e22282448c8f11121219e4788866901f23c440748b5920222d244fc901113d20e647f88388fe323fc3f848a791fe229a3d7c9190f5d237648987ae91b7245c3d748d9922a1eba41dc90f0f5d177e46d85de907323642ef483791ba177a0eec83903b920ce41d81dc902f20dc0ee48019066077207dc81701f50036400800c8ffb1ff400647f78fee00323f8c7f1001920ae10285a90b82233c483882b02de067448287430ee62334488885d06820eea8fac2210c0247d21ddc41307750ef620983bc8ab716ac2ad45338b5a14ca29ac5ad0a69128e2d784a2895316bc25444a78b5e129a22fc42908bd118e214846288bb10a422e44fb885613ea2dfc5a90b7d16f62d485bca503084494051ad8b6646b2274c5b109d1495e2d89256a47f16d491f525d845a4972927c419249d483e318920e847708a411d522d841e48b291cc65124710936068824ca42f1b8490b51c9884a47228f3c60523cd46ae11491aa8fff109c3ff51f78b6647da8d8c41d23614646308919085cf1074173423f845208fa11ec229047912de2db84b6850f08b4143428b845a0a2a144c22d0511159e2d9856688ef10bc23b4c0b845e302a258c5b7096112be2db84ae896b16dc25a437988360de21bec41b06f90dfe20d837e87ab10641ea43cf88320f3a1e6c41907990956115825484a308ac12842578456095a146c22d05190c961178324865308bc194450b8862142a127c22b049d150e2da85428a8316d42a0453f8b6a14fa1bbc41b06ed0dee20d837a865b08bc1964327845e0c9a195c22f06550a3e116828e88a710b4229453b8b6a14ea29ec5b50a79172e2d885ca8adf16cc2b7456b8b6615aa2b4c5b30ad115b62d9856c8b9316c42e445c78b62171a2e6c5b10b994a262169288a5070eac941525b8c2a496a923c22d248d4afe30b921aa38716d48e141cd845e07328e7c41b239d19d61158674a57b16c42c99256a577183c38252b981e20c5c9128118a56f03ac95ac05504a54ace0aa92b191a2209647c8824a55f189c12a52ad90520672955c12302c54aa627080e6a54f137c3f94835906a)) (q (ReplayFast.packedGroup 6 0x10ec8ec866ea88721fc8e4544184b2207a6dec3131b7950fe20c841b274550f60a78116a8771384075543985e60c1c5e4543791ca204ca0f543585fe0c3c56d481f903e106c20e924aa86703cc08b54318daa17f2a17d1cd087550b68cb82749b27106420d841d0512364c143542b857e35faa14c0f90fe138762f987049b7b106420d8e1d1a6e36f2a11c077051d50860e082d0a83f01ac047541b8cc6020c14754178ca21182a08c54b18ad503e07986c509f14cc64428888956315242a58aa495532aa452385471561484e2d780c303b9095e318805d04ad364e2f5801904ad363e3058d89807e484c11c4d818832106c08686e10659321620c841d190935fe20c841d266135ee27380e89aef2fc417d8bb69a6f1b5c1934bed87b62fb2680c6c70de5331e0358092965b2cbc59683dd1669321603b828697c7013c2234af18e4e2a12575c6cf01f213e247fcaed15d615cc578481f8832106c642881f1a6e331c6bb8327039a4e8ca0786d71b1234045f28be31b260a4447f8145074650a26bad41b047120fe474883e998f207c69b841b1afe0cc46bd9411075d2f8e20d841d190a2ebc20c8be3103e34dc5b0826f1aea0a24143865900ee363c15b8cc69aff106c6428be5083a507a40fcc8508361074a0b94271aee3604a108c850836364c9618d011afe00f4a118be50d8e0c5c42680ed103e23ac08b86f1028a0e9ca14c3ad1af5509e20c841b064e0c942f29425802608faa11d40f068235daa10d4211b26181c6c05421a84234dc3058d80a843321420d841d282f505c5f2941f85ea2ebaa0ec6c70de135fe20c841b01de03c41928d76990b35fc69b82671909506e41f88e90de135fe9618d7f2833106c1d681f303ca058a6bfcd7f258634040f981e51af632140b0814b07162b9a6bfd40f1aee106420d94191a6e0cc419e833f066e35ec6808d931afe0eb41d781230dfe102aa0cd40f1aee106ca0b8d9306820cd46808d7b243618f41d75417a81e35dc0f981e508364afc68083331af650560b183aca827185c11f540f8832106ca075411867e1ce46c9540f864e0c949d185e50dae004c680823f1b260d5469b53e78a924f9aa06c3ed1201104e20987431075502e429886aa81308b411582e68dbf14242a146db8dbe1b6aa03c7430ee944967dd912506aa40c29bcc029250e4de2a02c7ed043a13bc2e654038df61c0c2e7540183c6466a9ffc13902c54e762b987410faa081460183f9273901f603e807309214ff6054821503911fe63fc8434a7f706143ac856aa7f31f8c37f873ca7ef1fac39e53f5818a031c01453f38b2e085e3f58216a7e305bc3a183baa493100492453ef8faa15cc2e04217842e172a9f6c70f02620d9a9f5c3fb04de4cd29f4c579033d4f9e09787090a654f9682582671dc94f8e305843aa58f4b1c3bc531b87ce4c6a8f1c077045a478a9f0c70b072a1ca2977c20502e215d497785bea7bf0e54096870b06cd4f7615882ab1e294f6e7a682a92071460e8c182ab05523daa9ecc69710754f5e0a18542a563082c9584ac38ae62b0a9eac741259105661058158820f042c08381faa7a7151455d53d184120fb43eb839908414f3e20c817b03f54d7606986a326b94f360bd83d2a79705f49e4c46d0ad94f1e2d080af09294aae3d887530eae46242fe527b842649ec95553a78b424cac9d38028a78b02a407353c38d5e035425a53c18c0e10ec47786eea72b04c49ca53bfa7463d6a9dec07727771964145534d88064d329dcc17b249d2a2e1c18a8aa76f034412482eaa76b04740928028a76713f429f53b18c261c129cbc6af272d4ebe0f8837ea75b198414653ab822607fc0ce53a98e821dd29c0d38103394e9e0bb811f03894e9618a83baa747040419253a1828615029cfc1390a814e76963877290b7216c3d752c98faa4b229cdd28705d511be23784fd0f7615aa9ccc431085e15a29cbc0d505d549ee2d081e9026a04cc97e932b24f54e56387836488df13f42b4853f08de05029c9c4b3248e4b529c8c8cd0b814e2e26e938aa71f11bc0c1856ca71b006c094538b8b2617229c3c467270d226e419889aa71320bc0ce53878f621ed42b6938583d6466a9c1d319033d4e064178862a63705bc3a1931b033d20964128816a6ff16242b6537d88b2021c248537b808202d2415c57910554de613c82e8a6eb0ef49ba855ca6ef0c4c1bd537590d2218a9b9c1eb0ad94dc640f8846a5ab035496a536f80724db621d936b811e4da640a8880a6cf220421d47fd8ffa211a9b2c27d07a54d0e20c9342a6c707ac075536188ce17242e381df0f6215b25f9c86902e21d040ee85250ab52dae09b8164950b2fcc5428b6aa52718548c74a85a5262a149afc0ab01cd4d7622684b4a6b722ec4675359833e4d5e4178870a427484c21d5293a5262fca9aac7e50d0a1fca9a9c7bd26454d463338490863b092418e8028a66705bc999534f82ee05e40144a8589c22a12999c3e72665225e45d8896a69b05ec924534b8426048c91d81c2a6931ecc3dd879a91cf205447353478d061e6a9a2c7190f994d0e3a983d10db71b6c3e6533f81664cfa120c04504814bde04392f6a68301148c7533f8b4a1a340e582d7257e1e7299ec7b505d54cee43888d30b854ce60b783db033d1a6e1f3869a950b137c5424c038af21f542e04a85950a) (ReplayFast.packedGroup 6 0xcb4a8c8b78aa431844825551f86162e1aa8dcb692a362deaa8ec1df03d6038aa8dc3d9170954661dc9026aa2f08540e155158d8e03c418c4c05980a0fdc1f88bf0980b30141f48c40aa270b64170884b20255446a8882af055a3c82a88cf170562412aa81c5e30bc2540aa87c0f129b15436186830b09c22972a85c309170954265d58b6907da2e12a83c7691755540e170825300320a2aa7ec07f051550263de87b525e10cb62f285e106d2510400d832ca6f350249bc52ab8f7a4aaa18ec22f0639476e2fc91daa9b71c64a7e42a180d60a82a52c60129494f562b993d4a7d308149f4482b87c220aa8dbc341236d4fc62ba94daa3e710648f948cb8442232a9e5c0390875468630191a0a427105c909532b8b424caa978c59f25e1245e3ed8916a77b0a94a814ac38d462b0a36fc7190dbd4d861f393f0a6bb16449e54c03840a300a489c7e7122510de21284369097089442548bf8fc222fa4edc4cd26c125f616293bc89ab13549ae496baa0e25ac4ed83db12f925ae1ee83f312d5541e4e889fb07ce25ba859c2a7052642caa82c2f505de262aa81c06b2a03192c13954ff8c0e10eaa7ec5fb0bf2050401484510a814e8639093a0a9f7188431187cca9eb1634a7a54f98e160d92a7bc07700e60ba2a7ac4fd29e705f42b554f186920d3474f54ef83d207840e254ed80ae07ea251c0bb097a128a254c0c30d3a12a2a75c215018e07eaa74d4e9067a0d5487754e99fce0cfc7d44a358db60caa4a8c5b7019607ea4a7c94f12a217f2514c203041a082451a4a17942e151c51454e7862a0d62a72c6a70bf94d862c19360a9c701dc14654e18f6a1ef43ca54df843a13bc07454db82e2536aa6ec2050339536e102819ea673080c99c4e419c8251e46d954d98d8e0c5aa6bc35506823502a6ac8a709f1534e2908aeaa9a31efc0f783d107aa533e0dd807705824deaa66c5e70e091eae2ad87ab1001532e36a850aa9931b5c38254c785760ba2a62c8af11e5530e30b94c1808608fa977c7db25dd52fe000843aa97b0efc174549b8b6a16dca4d54998b6a16dca4c54bb83764deaa1ec0f3287952e61ea8408a96f142c28c54b58b6a16dc6e192891af152ce2da85b719424a24643545b8b6a16dc6eb92891af92bb603b828a95d32ba4a2d8aec95d315142a58ae8a96316cc2db807908ed338669094791a0d332e665947919c152be44187fe9ccb39ac732876d1c0152b60aa8827904e108271fce3f0aaa3942633cc6716a50a861508199012552ae01c843b11022054a54c297294f037ca0f483190621ebaa52c7670ddd319e633857518d536be15b829d1b5d528e341840ea94304040944c61893231829b6c0db26d9527e43e88b70aa1527632c828ca93734e49448d56911b223421d489b91361292a4ccd8325123812a4bc5b50b6e36549448e30a92b16d42d9945ca6cf00e4049881526cd524e32c868ea9234afc6af548f8aaa358aa46c1010655522e15f8240a66b2214a3752698bb6118a630c0530c3e11120e3c5a5038d2196934872e8d9b152c2cf8c6080a31b1c3e08607084a0d0440180f10de61bc40ff81710d9a0c6418b85770ab60f9c09688bd1182215c432883327be014499a54118b6216d42d9854928215226097820b0a8e1f5495985bea35f0ea48d75487911a48aaa42c2c71621520e30184328ff71fec43e54818c0e10e2a3fc0f328e351c408b547d8be6142aa3dc75d0e09474e30191d2a8f316cc2db94778106198c23b5475820251ce36b832aa8e32074a37c87d086914b6297852d28db128424f929c8183207443e8874817f02fc06087f0a8d74cbc3b84b118c2e482247fc5b10b6623fa586c5b50b66485a585c6ff07692af655e8b11161615e45864b118aea15dc588546986fa0c9aa33c821022922d62a788b510f1519691593692895518e02691b2a8c308443f087410ae60fb4a06945fa65e1dcaa2ec1030a15516e2a48bfaa48704049214d818d8e03c421d8877110221f407687c11b01485e2189216a6830b249864615859218549a054598faa1de2a2bc759030a0f4aa2ac6492607180ca2252c589c64b12366c6cd0e860c62561c4d509692af655e8ac3157d47ce3f291f29563077c9814aa995622aa2a29c6272881232e15b88ca9cff39fc19f83411cf539fe73f83551d21514640e881084730d441598238a89f1d342b3544d81b6512e036808ea8930efc195544380da1924230544186d20952a13c36906514f5e3e08116a44b020404183d29ccf1c849eb4e17a5a210ea6c0c8e90632200c1f386f29adf335c395406fa88201ba6b1c0f91ac535a63c8840a9ac71b3c27d4d4f8c1634ee01f843a99f7192c3394cd790e623f2037c81f04c231fa028c22300de01440064cc181e200f408b9225062d2ee612f881e8383510466b9427198236046a784190836107419293a3064e007c67d85f30dae0a3c6b78d3b1772399c205840903820b3470b8d630ece35a2733cd6f1a9e33ec20c875d1c2e101c0e0851a9c2f0a441668d690c9636f6a2188e50ce52ee620c85f3083a0a3c69d8d6f19f6207c6a4835305b6106420e8bb11766146c1ee83db1772168c5934cf5883a0d1467a4d37857a321267ac41f1765335ea208cf50c0e18046a78cd724b6385a67ad4410832106c6de86031a6e35bc67a925b1ccd511e325866ea88b))) (q (q (ReplayFast.packedGroup 6 0x55e104811307d6209c0ab509182860df25cac1e10a812e065ca8b98865b080c0bbc3f31201056e0bb832d04b2056c196826502ee542c3de87b517022e1417a8b5b01922de45d182110fc213840748491092a085422c857116464bc42c48bab173e0fcc3a0842111e239fe45d886c97031ef43da830b2a5a1abc0648b7d16f22e0c3ef84bb09c203a4248849503fa085422c8571163a170446688b925e216245c4925317012dee2d092fc96f3087427280e8894b05c49c193a882ef05dc1968305060208cc5f841d7846239fc745833d1d8505de19682652a16075c0bb8b8501522c8c25292dd1755129610180870f6a1f5c1f9842110e220bc96f85710b06067c0b88b9e82ef075ca8592dd2a160cb4132817703ae0c2c5bc8b8901522c7420784e5094a440a0ebc32d2a161ef43da81d717464bc45c2826704b209948008b7a83af0c2c5c181d7281240020ebc30b2a5a1abc5be84bb04b24ca45c480a903ae2c720bbd50b2a1a05da5bcc21d0f6a12e48d241778f7a1ed4978832d04ce0964132950b16f22e145d182f516b62dec0bb840e96f71f841088bab010e1ef40548b2307e615e42108871105e4ce49f48b7b02da0f4ca818ea496f309641858b83171202a458e840f2a5a1abc5be84bb03af075c252c3f92aa5075e60188cf2406233444a80870f7a1a449f493f103ae05b40b78b81094a2de4a2b84592a0615b42439090aa1b1ed497c53298f7a1ed4a8651ef8f4e1ca2418c5a910624fa20bbc0c90bce17843e587c9042a025c0d480a323de07ec0bb953507590746275914c82ef1f2c3e4918d279e07ec9948177049200a20adc2ab1e620aa4a818f2682af056c0e88156a8730d546c751ef8f7a1f243da87c32a9647ba902c579180648140d0506396d20c0c5414a65a872418c53282f716b5542e48895192a162992415c7d5105555ae944921105c9318e2a38c62aaaf2a241c48a7caa930a64802432daaae0cb448886110c7a1384aa489112a3e032407582192ada0c14ab5556da0723a4c14c90052a063fd61308ff4aad70c04ab4c3a915f5559e02c8254aacb09ac12f8e8caa930c041828c3e9e43552479055638c7a0ed246fc20911bd55761a08f72a8730c14a1c5557865a5574aab55618a0200a2aafc58f0f29557631e84e12aba547e182951eaabb032407582190769556e0c283d4aab30174129554b80b2552aaabc91106593ff674d82611ff93c8680982971e4154ce0669532aaab0a64747554985620a64788553f9cfe3a7a9efc7dd04124f7a612cc25097a30e2a94c1eb2a7e0b92a1cd439152e0bc453a551f86020bbc5e449518b1213f428a432d865a25445c283d706120bd45328b5b019218f45d495290c1e547caa08ad4aa7b152c5d1553b8e1604b494e55218cea07eaa8fc7dd0412108443888d32a3e12e4275953aaa3f54840758ba3042a152c2df8b230ae215e4a9e49518c2255242f385e12a3254b431e951f2a7208644a88167249a010409a9535026e0952aa9c30b16c955465698545159d553e1868a62972b152c2a48b94aa9b0bb422b4b9995ae2e942a38b98aa0f0104a83554b86de0952aa4d5190c7a54b41da954781925502aa2c2112675502e42b93eca7bf4f7ca058420aa3f547ca8c83a920721ad481884eb04e2152caa1c30b1705548610e85e30bc247fca905541843250ea74bc02f1d2d54fe1e2807f265154f6a708baaaa772e8ca95c2092a5554e61858acaaa6f0c2c5b7550981960864a84553583e2462ca99c07705c954c62d0851ca5674acc2e1552f861a299aa96c30b05f22d5aa95c54b267554a61d28b84aa4f467c094495192a254960f880e2aa4303ac06586b0a3d34a048f488bea6771f8499d88beaa1313440755507837604a4a32c01f016946462cf8794a0c7418c17f82fd14b9418e5ab830f14b14006054840e820f041c285432d8bc60cb4a329001055e0a6430895112056401c03b828b05c2097c7fb50018f6a0cb4a3287bd0c2240045c29063083e183c3cb95072075418e8158b85072e2da2800c7b528ca1ef4a84860f0f2e4004a90486590ca170a800c60f0d6a1db43b49079207641ac8c8848708f23c8c83180390d6a41ac2f185e1061a5464a2584d104be0be440586b12002465c17093bd202954363818796aa131ad4a869042a8cb183ca3249518bc617843e5951d01c6254406486b0a8cb1ef43da87970c225424a3240958e161cba048c09500060242a84c2af2a121ad415795210ed2543483554658c221ef43da8797209a5194a888299200e178c03b828b05c2548e7fb82611d2947ae8f588f8a8cb51945d5952186162e22a32c3810eca1d9c3af9465170a0c2417a8a6516b60324a9084b909ca2e8c45f821125d15486824903d2a421244074845903fa08542108b2310e221a44788589173d548682485ff010e1204054904116461924101866f08422394438887f105e47240d05465a07a1ad4821830d0ece412424384791e2e410401c9464aa330c341858a5c865b5484307832d0c2240e4a8c82952026540c12f8ffeaa3340e483d8347083e2d92602c0c905c90cb63de87b50f2e5484196830518090cb63de87b50f2e548430895090616414ca90832d2a273ffc1308e9c865b540c80985e30bfe1ef417c8e9d16ae00cc357843b10ee465ca899061065a515c9128476865b) (ReplayFast.packedGroup 6 0x140c9fd4b858b1247da5b9c299200d2d8e9ee93da96b71ef43da879709161e6258dc94b072a271258cc305060227d24cac30520c51caea9f9458812b1cac31f80949313120428e44ff9d4e099c7fd40958e561a84351869f09fe02540ad87c314b2261610c84ed256e4a6c0f880c7249a0ebcacd845308ad260e10183eb0841258e1338ea8916317b42f986b089ff261427f47a7833a4c6492244ff812a13fcab78aca89ff0254abb939502b61e9c27f8ba3132626545bb44ffaada1e9c27f872b0b4b139c05485a50d061252395c095104d13fe2a587db04161e9c9ca815b0f7a1ed4ab984ff170a258c39583d716b622c437d87990ae248a42df48b18d421a7c4c188b116311cae2a587db02b622fc43788f72b3e1b9437d872b0e16262258cc6a10d3e260c4c4926d025a2e3c4b0496396462da458c8b7289ff55cc2a587db0f4e4e5404a815b170a2e6c27f896316362c5c1ed8b6292c70f5c350869f0f7a53f44c18b1f11630fac4b144ff8a961ef43da91e90ae213fc203934689ff22fc43788b10a9647a42b8952b097213fc58f842f0d06123258fc7cb0f7a1f243e1926d23f208b4117953689ff1ef43e186fb063e1b8c278850309fe4f9c5c98575163d2c6e1f583d916352e6e5918b6907d62e3c8f4812f0ae215d45cb91fd173d2e165c2898b131a2ddead3926c8f4f0254aba95732ada4e0c5cd854b0fb61e9c5bb8b6d17122c9458cc12d171d1e9e2a587db04161e9c99c8b19162e1c2c6b74b9baada2e6c9c1d3952b4a4e0aacbc37b06f204fc1295383970a2eac5b483ed2a5612e49e24b9b8a964e540ad93830d421a7c2a587db2b522db45c48b252b2e2e3c0979591173556a62a587db04161e9c99c896312c22c5c9368d6f0e12564458f54fd863e0f3ca7e83d08f4f1f6c5b287a716394e0e9c18b84ab4f1becacfc7bd0f6a567aad2c4e72789568e0f880ea931326244c3926cab4307c4074559f8d064642acec7bd0f860c7ca9bd53706fd566e0a1837f11be14fa8fec7bd09fa399c2b3862908ce47f2acbc99d133e17f2ab6c09514b135be1d393d10dd635baaa3c7d12a8d4e5604a9394a35b07a48d65547840a1e9aa9bc1e907a9546e28184670acd54360208128a9cb194c34754ad845608bc1bc53958d66209a9c0c59f0f311e9e1fc85790dd61e9c2df52db8c421902959d36107ce05bc9c052818892565283ac6ab29c9408e1fc8b1c971f08245c749858f6a4ca24c1c985130617f25c7c11307d652b25b0c4ff0a7d266e2fe8139086210b42a14997886210b429d49418df217f246fc22f08621b842fe48d1927e25042fe45c39332266c2fe4533932626542fe40958d4a542caa3809482af04dc1d5924c812b1a94a85950d0d4a542c45780c902b61f0c5b0899715aa2e8c2e7815716e6408c5cb85470d4a1f0ca8580c902b622bc4cb85cf170a1abc5c785af012a2ea437c9023172e1c3c09687e107461ef42e184b911a214cc0ac48d1a5661d8e90480e6812b1f841d184110f7a1ed4348854b0e16025443788d111b24b6c94083d70ae21d8c5d586fb0f31055e3528b850fc22b541d1815b2a1622bc4cb85cf0d5e1ef4ac88b970a8e04bc41186f9047a2da483a84b92566237c0ab83d72a362c8c0bd933b863e0f42959c26708ae4a247fe50758fc20e8c10592b126764acc133835320e92d86352950b115e0324357815b0f8654e45b0953707220c2c4c68b8316fa173c3ef84bb272a151c8118b7ea72b4e545c386f9041604b42e192b316fe0444a05c4ff0a314e56105854b2ada48a604a88d0a047565427f8455245214fa5b0d5390d4a542c45786af02b61ed43e1830b131a2e0c5be85cf04161f7c25d959116fe151c0978b6111a223dc9ca8b870df21cf45b2823d07024ac495982671ffa41d41b4834120454e561d495968b8704b410585c2a453078407548af845a08ac602482382b61e8e3529228828305042a045339046214c4578533272a13c418986e28b87502c2e1473189fe48fa396c7310f461cb2a05d2b111a20984a0555998b3e5382acbc7090e5d565627f853aab2717f4ac8c4ff238554bea978ba8ab1f086c274540d872e5032ac6c20514a1562e27680e68f4f234446788f711da1cac3d39244ab1301ec1455587ab0e0bbc1808bccab0f2d7c17a8b88ab0b1d040b887732b074c640ce51038fa2440c398558185de0c045e3490187e20e9c480557f8b421252a95c3a72a5555f618082ef15b555ee42b8364aaf30c041778bcaaaef2e1c17a8b5caaeb2d6417a8b82aae755cc1d3839b158d55ce56583a116c955c61f98b20aadf0bd45624f3185263ada790cf311e41440e8818778aadb152c3ed85c294b355b452c830105de29b252cca5d05ea2962ab6c30306120bdc5ab554582860dfa0adc63b02b54b1e2bc8c0307f24b1a04ac8f7012949c693885c0aa7f0c14a9754e9a9d241ac7bf8341203d54d60eb953ea8b30c0c55953ed91da516242dc4150e1e216c9f6552d86022beaa8cc5830b8d540e0ef856aa7072eac59193398af20fcc8f4532989ba4bf62c985c682b718340ad52e983d20dfa973c12d29f10f8e10283e325cd4b7eaa28aaea4a71f8497488be8a6b1c2429a510391da23d25b0c7df0b852d6e5b083eb1631209ea8f952d170a0bd45ad415b8bd2056a412c70b072a1cba0aac82502a9)) (q (ReplayFast.packedGroup 6 0x55763f18794a2573bfc1a08f12a007557480148e78ce2239c04850cda19a44ac19f9034978f1c542a04bc38cae11da316c62d0f9905e65e38bc282431fac2e5411b8242046c20e928703f605e499655c7885e124aa65c51d2996145aae2c42f0bea179c347848c97bf13742e44133845e04cc09b8bde894b08041fd80890949570e1f687d728be4f42ae0c5a30f3956fe31a863b240156f62cf879cab7702cc0e555b9876a473aadbc7bd0f621b02adac6390c664802ad9c137076930a610d87eb2349304e59e8c1307ce30a25a9c3dd16a556563ef87d5188131ae6328c6b0aee2d42aacc02f087554de333953697c3081c5f04b618e322d82914c7d924514b9e1ca92e6aaa31c64aca44a78d3a129a9dcc03329fd1cc638c8730a1231c84848535d8c62556236fc13d0dbd2fce3aa935c9733100c9dc452d8b5e14b25c0c5ab17e5226e2d7889a88df4e642374a1797322e04aa8495ba3b210ca470c89f11c125564aa8a1712b52556ad989550a922842ad9c54b0a8a253a468c5fd11a214cc2a38990907f11249d046f5907e1bd2ad8c1e90ad556be2bd95ad918a21eaad5c0810aca061aa57d4af10ed56a644f88e10ce1568e44f880cab430324071559f8a8e30baac1c61125b555f6862924caaef43140b1541780e2505aabac2f906162682ab7c3a507262dbaab6c62b04a555860199296aaaf013c8d951f98d8a1bca843ced1206a09748444ffb8f961ef43e487c3250a47e2753d0871ff63a9c74c4ffb84c609a47fd5087a10e40c412e8ecc9d4f096c75346a185c21a827c1cf83029640d2a9fc03d252d3a1601d8e84aa6f180c7fc55099d5e0a7c74951c19e420252754c65d0d612f56a8491c11d512c6e58d8bd4a6b305c42ba94dc96374d641d38b1aaa570784ad05525885a115aa84d1c10412080c55f54fd81561242a5bc10d0a31516604382cea86b560c3ba4b7981562de25eacbd512b94f9e76b80db1e9d266e398899a97bf0ca42fc918a83ab53e40ea83ba979b2f7c1878bcc99af1bac9e88cd70e593d167a280db1d994f763438beaa72b08b411482ce97b30fb45ec4d6f9ade4cca9c1c3df07c22d12928c3f90f4d068608981a09aef05c45ed4be1841207fc5284bdf979a0bec5f04b3f8ae62cfa53cca7915352f661f08c1490cb1f6c384854510c906d60da821e951702cca864a3b94762a2c54c83a1147d2a2e1cc839b148d28ee5428a7d074e28ea53dca7b2aae2a6253dca8b07360e3c53d4a8b95162a125cacb9523492f3662082ff17992f4e2c9848c97872f0c5354bc79aee0c3c17f8bb297872a0c17e8a7c94f329e417e8ab494df2f0c5ec8a6e95c32b845ef4bc397860bfc17d8c2e95c32b841878bc697872f0c1878bd297bf4e545574bd995220bf45534ae198720bec5ec4a7795c229dc61f82fb17bd29de53b925095c34e0c5594a3995c250d451f82fd14712f1e17f8bc695c32bec52282fb15c14f6e2c494b6a72b29cc17e8a94a70729dc54c52818f864a0483a4bd18a9615245e84aa9828a2aa29b1c1030a293f967788fe522414d6658d838f128d318e18a92b297ab27e41c689cc976b51cc583d2150a312b8e3ee842095bf43bc19b906a95bb410c86b833f229d1e8e56e8ae30f462b7c2a28b0695c72b745da8c6315c52b765ea87a315be151457b82fd15b91e8e2a585490f452f565da8ae30a8e2f529a3c62908a54c667c28341204d4be6270935ea5df1b5c19452dd819612c25e2cbc517e230541ef8b42a4531f6c3ee8c38a3fb0cfc7d751e98a0214fa8e0c211040a082c55c4fe582963f928c2c01f065543160f0952495c72b8c58950b38672434a587cc4116860f9c60a4af9a2163ecc1a090c495c72bf417e8ae295bf2c3c57c82fd15bd05064cb8140a0c726d44fc86eb13f92cee1ec83eb07da2cea806c1e12b453cc601f94549d532be40ff8b4098d31b5c46b4beb845a08a41694bd597aa0bf461847a38f462f420d0c3eb13064d5c0d04bd782022f5a5eec20524092f5e5eb93f497b7080c1f5935913052f5e2fc8328978b2f1459983db17d52f161f583d916712efe1ea840a976b31a461d82fd17b51e8e62f82fd185901ce03a807303f50ac60ad87a3056229624c2cf311d390ac60ad82b125b51a8632e828a85630ac40ad869f0d421a94a8487c31309208e15590b685630ac4411957d01292e4e195837e970b077c9b142b1812a0bbc1584b778a2e147436a8704935310c428a4901820604a246bc8df0a3116962189560881b42cc821829520190f8e2c4856685630ac441188268563208c04a957905623aa4411809507c60c042d28b2887c70ac475492dd10460254ac081ff0d0602543de87b50fb6152c1f183a707de10848f4886f0ae223dc3ca86e50e590f8e0ad89a113462dda158c823012a55e41588ea91046025418095a516510ac675488230f6a0ac497c81ff012a2f1c5ee83a707de2404437886b10a221740ad89a9135649b40ff8095176a044c37587a706ba2f5c1498b8526662efa158c8232b0e152c3ed81ff031202540ad83fb0af216fc46788d7240623b443982b112022f144d089a324da2e142c4840d17262ef485a83e3054a501a754c82314b135be8c294068f4f1d042bb81710f4d2e160c28b84973f15d40b891c0973716249fd42b18af21f6c97782b127512e4e32e8288971f) (ReplayFast.packedGroup 6 0x33f401e857d2b5a48aa057c5a90b5e0e3c50184c30b56313462c8ded140a2fcc2fe80b308962c442d785a901662e34057809f0b5631345f9817d140a280c2d68c451ad6120c985856925f6141c60c828d005234f4126826f179d112e261838f0b5e16ac2d48c4d18b205f46f68a05140616b46228bf30bfa112c241854389fa15a2225c38f1c3218642d685a90b5e31146a7844f10ee38ac4418440871f0e3c22584b90b124e1a256c6b528d62b8a239c3f30f5911a62c98638871f112c2d585ad0b5212e41c78aa318ad0e3e23484c30c1e16b42d58a0d141e112c1c787b509724e2c2c986ab26e65002234c44b09722a8a1c7c44b095a1f9c3f5847309861b5c3d986e50f5216ac0e987a50b5a12e42348c5d1856316c2a186390ae2228c3d68381071e4c9460848a38b5616b41eb83f307ba2d343dc8c1a8f5b1dcc9978ae28a8716b42d58c5b1856317426186e50f5a1e9458194490e5223f443993d117f111a622584c30daa1ed43d984b908d112b623984c30daa112c3da87b30b5616b42d484b918ae11a6224846888e7130c36a844b0f6a1ec425c8467095e12b48cd44698a8612d2225c4690896130c25c88a288d3112c224844b2aa2517c2258a110b5616a46f68473143a287c25c9075096a07c423495e70bf937b630784c288e7517c2d485ab1422287450f844b098612e42398ded23ce12bc36a90749bdb11242254473898612e42394a11889612e423384491bd911ce309848c889753cca2f85a90b5a284450985ab18ae130c25c844b2a36119c246861320ea4e14239444b8b5616a42d68c5708ce16ac2d485ad18ae12e42258dec88e71d442fe84730ad953cea2f85ad0b5216ac2c48c56a8bf164ca2f48a38a1a228aa2fc4b90b8d51262d585ad18560e9c581537f88ce123262cc6d30daa53ca54ec1850eb20f421ccd45f084106861cc81a091471124a2444c38972228c2619519153a130c45184b90f6616049d981e10b912a8e3da87b32b992a7625c84c3114616bc2d68aa3183e16042e385c90fda0874623830f15392a8e26189db1145130e2618aa31145130e25c84570862316445184c30b5a16a425c8449089628443a8850320ea17f4239919b03d64dfa0c0c181005156a62d485af0b5a25446224c598b5e16a42d68c4512a2228a551c5890a290f8e23683e2895b07ac256856e914716bc2d585ad0b5212e45518c5918ae313445194498a7a14ec0f887c309694a063f5932898b32a8c2c98514954716b4a2485ab250212e499487ed18b230ac2c985c9043a0c3c55154498b5e4a04a2484490b564e2c10e8a9f18424ca43f68c4f861e313aa24d38b03c215043d993288d5716bc2d585ad03c2078c9308c4308961aac25a52818b5216ac50e85af189a16b462b8431098612e44519281096a07c4af3925f0f861c64257937388d217f28f3c4af09621f0c2a1c1f10a8537b625784b10f7a4dca6dfc0a9091d02960c280a48ea31d443aa85fc9b43181cafc4ca98c461c642fe4c7b8b5e16ac6544c498b5e16b42d48c49188a23863f585c6911b00e44468c80918716bc2d580710ca21192451c5af0b5616b42d48c570892313244ec00b0115210669988c32be5130e30684c318f616bc2d48e191082228c44e95fa9147466469984811c0d210663d8e1911c233642d785a90c2235446d08d191196210445180df098936863088d510bca037c01b82b70b5e16a426288a5102a210ca0f91e723ea368419f8ded1b7e0404a2444c398f623843068e190c22354470987670b5e16a435a82ab2b52130a657c44908ad32a64438883112221dc22f8003087532062d785ab2bb931ee470860d0c2257d443b8881195e466442195ff196a3204699803f1cba328c65484810a1e31dc4658c7aabff21e444f85af0b52038426255fd8a1e3392afac5ff11f232d4640803f245532be43e88c72bea32d4af98caeabeb17fc07095f4abf71ad426155f988764b44afbc5ab0b5a1b1427a55f58b5e16a426295d7086557ce2d585a92be539762d585ad0d8a397491555f38ece15ea72ed2d109e934ce2d785ab0c921172470ce1f11c234cc2d685a91cba21d443e88b70a9e053465c55f1916e153aaeec06d08bd4a4e0ca857c9b6316ac2d680f309ed230e8cc88c291c3238470f4d718fda171a67bc04f088523864708d710b5e16a46a78cf710f2227c18684c499ef16bc2d495dc91c34a4c67b8045233a16bc2d48291057a0b2c6d88e690c961ad4301866f11c2130a949c04501be00e42d785a9098a229444f881510f248ac734929305220afca0f8db0abdf1b3c18b55ed8c92118a92bc7eb24ad57ae3ef85c0a4a7084492951af88361c5c3e64207840e01848d75401a802172231cc21b0b9118ce31c86330bf957a63da84b4abcb57941aa833f1f49579e38e8540a75b0f1c9d655e59ef60d0480d55df8d4a46c4aef82e6864f1b6c1934d758c1235d2a90d5212361578e00c80cd04aa46c236cc6dd0db21f32af0c7190f9a1b742a155df819a0a32aeecd4f2bae130aaedc2bb2355576626495d7914221ea368c6d30da21f32aeac20107f602240cf551b8ea2546aae9c74f07a9574608f8127250d378e3f487f29bc3378c6f081fa8e271c4c38885fcab9f1c242a4872ea62b0eac98a55cd8892497cae5c1f1096914d609785490a69572631b863d2401)))) (q (q (q (ReplayFast.packedGroup 6 0x537e32986550f995366a6c882682b3152c096839502b15366a8582b11acd529e22787212b35296e5b2830914b5517e2d0848e9507517c541546b861a0c2c51f4a8395062fc2a2fc30b061a29f2a24c68b0cfa17f2395c72b2a5d501655a8309188150061848c38a7f3173c2fe865905d1307654c830114cd2d4e38b93f89673194c32c92f2961f2c3c5a98b3907e630725a9c3db16a54ff62c984949c3b178c70e4a8386122a0a9f0cafb2b3e30e29edcc5d279304348e1538981420b4a9c3c2ab2a212916522830915f54e1620582d688eb033c23a46fd8dee1bf42fe5373aa7a2b52559cab3061a0c2c54c4ab395660c2461f4c1787f2305a9b5c5010a31225e0dd950c8953225c2545369886e00e49b5535b81be064c04853458b3e1472973c29725cd4c2e17591b1260b056ca7252e78072529a731c6591cc5316e2f98c5a979310b4227959294eb2a542a28a90920b24145e48a74a54727c4186892897930bdc17a8a9694eb29d41848bc88a1310b4227813d0a11482636383188a1314fc28485fca3ef4f6c28e51e785ae01dc1684e63a93a0a2403d82ea88eb11d48cd4e49807a0306060943c9c77037c70ac03900d6023c4058815232e220413985d3087537b69ae82ed25aa473c9444dad807a4a8a6bdc6a3268d359e06482ea89b7032c35184db2335352e09c8d3d8e2a14fa69bc6830d8114b69448456894f105c29684a699fb02a497a4cef840a15d42e04cd3843a4e2a658c659058a538a64cc39317c931d609b956698bb1c84aa249419282415262dc27b237921ce439928898b357c44444c4f84aa492c02a82e881f703ec41a4c4b8d8a35d2456c42b009e148400688ad09f1312619f835106aa3e8a623cc47067a0d3c86f4c479fa20cdc7d84c2b8e2e4c52610c16f07ce067a60fc30b061a2a6a59bd2370e092cb65968b3b27062cda60dc2b31b1d304616d93bc97e734dc037424781da088c36380f110721fc412394d8979f16d49a24b9b842a02a46bd4b4d89fa2e6a5a3c0c929be13be3f6940509de122c3604b1381922de211cc60904711ba630593ca8cd31ba4334876e953f1c6c50ec3b506f928462e0935b0ab9074e1f081d28e8b1ef43e487b529f647ea230c55b0ab21d142304a0d81f257ba4ffc48f178612524a0c2312bca439c19e8fd8921b0e94ab448fd96260e8c61f48f58bd6178c32048f38bde179c32048a38be217a43204873a3860bb23f3d3a126ba42423d4c41d0fda1a943e647a587360fb437583588d571c5c1bd456b81b6023a239c81f04c232621c7c0350326024a1c4c01f002204a20ecc38f08e633bc06f8e15007207646b3856b110220541c48587852246aa2b5ce1508e633bc256c039086911ce0ec8d6708e6496c7314473871e07646b38e150c22180c23986b510f6475c25692088a0f4da421a44c3808a4672256c1d91ace0a4415e94471b5911ce70a860311f232c21c7c38f1c91112e112806b0fe10e9e04491b2871f38546588033071e398c21a888108960a441d3444b83b2359c92d8cef1962205406d8388874f07648d58d66871f0e3c0ec8d670c22199c11f804309250e3e70a8cb1006651e423e847b1b5a33bc731806b0c060a949b64389811e507c0368dad28f238ea151d36b11f107661338cb083ab00fc01e8f7483a70e2418a870b0e861f4437581d311e61ca20e9c85310ba07520c1c701128102be05781830b2616bc1c785ab097202bc61085c90b8e08743f68c4f153d060e261860f097202bc225838f0b5e16b40ec818303c2086c0e99261168d074e93084b9015e0a8c1c784c30dca1ea42d781d30f4a16b460f8c4b15fe0fcc2c085c718921fb41d384ad188d076625c80af0986076436986d50b02540c2e4444b8b0e4c120ecc4b9015e0e3c2d785ad03b2112c27e89fe889712e405781d90862060c0ef87510bfa16049e442a38fce16142e341d98306077c2c0856b0f62171a0c1c5810b9102be1c784c30b5e16b42d48c451bda02bc5a4824d08a2113c2d785ab0b5231345028a030ea216b462286e50f5207640e987a509fa470c606818316020a8c37d86f916c22fdc62a8c5303d2044c1fc93e123ee23ec2b89388830713f45028a030dca48fc38a8c53030615ac2b885130b16059c62a838108e6308a0c1c183276a48ea151c5a90b5e280c50285fd0b5a31142d58c4d09fa470c60687510dca1ea43d283910546314c9f088f311ea214c47692e70626112c0c28c19062a2fda225ca0514061d442b7856b24ba15c42c583d518aa30641f38772854713f42d387150e724ecc63a81e92372196c2b7418183060602126c4b908ad02be1c785af0b5616a46268591015d072609c81c58426058a057c0af071e16bc2d585a9189a16b462284b9092a07141518c18838b16b42d485af071e311450184c30b56313462c8ded140a2fcc2fe871d02fa1ea42d381d903a61e940e2824d03924ff40f28aa11846112c62a87850e9a1a343e68b8d0b9e0bc45e7444b87ba037c669424d82fa06c4995846e838b199c37281c5039653bc10983d70f1e2c046118c550ee2240c486885d10e60eec210831307020e341bd8c0c815f130c1c785af0b5212e40598b8d015e199c24682ab0b5a16a42d78c450b563134059824d05471d64a7a424d8b5e16a45c681890b56491c5888d651aa234f41518d4b0376) (ReplayFast.packedGroup 6 0x180c152866f23b223e2247c7bb0f621cf20e7c48f039e27f421784e11632580a253c42d085e2c4a247c1d122fa073c4fe8683085e167c9f64413899e13620e7c41312e216840e78667082625c40e895c7091e02ccac9448f882602a44b841cf891e27b43ea841312e214ac0e889a3082e20ac25384cd2b3627a42b984e3184227e438a89e509ca1dbc48588d310d217042de81cf0a5f148c2ad44e583a2268c20b852b091e27b441584a7099a104c4b8959b13d215cc2718c2113f21c544f284310dca146c0888123129626d41059489068e4b22271c7d50b5210c441d89030ede1b9428a44a7894e27d424789ed082625c421784b909b2278c25e892b0152517a26cc42d085e567a253c4a7099b104c9d444a7abea104c4b884e1085e36fa247c41312e21d74217859b091e54f4ab4448f882625c496289f50b3607444d1842f091a13942df44138a5607444d18417085e138c4fc8c210fa220ac20989ed094e0f9c266883b11ba240c42f93eb131a1364100892b09ca02aca7e848f0cce15c43ba44d9894e138c4fc87d10a5620ac0e889a3082e308420989ed099a237442f936106261ebc0b78b47085e10c4419812b09b2279409889c50a5e27a42c185670f764a141bf452f83a2268c20b84e313f230843e8852b1056104c4f684cd0f5e129c0b78b47106613644f288db10d210b42bb855b170214bc2c99172899b16ac2d789e913b6278a253c4a703fa104c9c589ec894f13342958431085e274c05289e90aee05c427189f90fa230840e889a3082e20ac2d588db10d2156c97f88990f5e104c4f68b47106613644f2812f094e252c2c984b90c7113660959608899b10bc0e889a3082627b421689e309b213344fa92dd0b7f0bfc495452b885e10c43a195e4882720ac27189f90fa230840e889a3082e10bc21885a9040a15e429585bf119a234c46d84132bc920ae0e889a3085a10bc34886990d3a27d4aa289e28a5715142a589e52bfe252a271cb4703a2268c20b84e313da16a43ea82050af21c544f2882b13d205c43a08b7917022e7c4f1869d11b6148c29591bb0ab52e7e0e8842d085e132c96e863f22f92de638a89e503a2268c20b8b9f025e04c44a589c50e2e4a1498a4b4783a2268c216842f0172030c49589e31627134496e482b89c627b4216842f086202942c4856727321ef40f584b713c6274c1f3857903121d74216842f136a102c415913d09324512271c1890fd6164c95e95dc89b310b421786a309b212ba0e8c9b519fa138c62489fd12e257344f185f90bce10b421783f9162607444f68b47097627d431f92d920c61c142079149093245025a3cc4919fa25c4218842f162602944f4817113fa07444f687d507f208142bb9271273a0444372926283a3138c0648b4716f207425a3c6a5168d07462718c4919fa103c4c6842f12e227f41fc95cd13c6179c2fa842d03a12c4e62484e319fa25c44fe83f92b9a278c2f380230bea10b4217840b2baa2c4c4c6828d25da07464fa868f0cd644fc8a3849903a12c4e58984e2abab138c6248cfd13a627f44b895cd13c6008c2fa842f13da20ac25c84bb13ea4bb4146868729f94fbe9f795d512fd585e2f385f92c2b1c149314cfd99fa2c663468683163226322c2c585289d33f6271842f0b3e13842464c4989c608540648cfc988f312462356138b2625dab08c37104a9583e2a5854714121c54500560d91ee1ca2afdc42d086216b42d7894d2bf62802b05c7c305cd582621684310a794ac609785472561581eb038a2b0fbe28bab03c7d90fb6289ab02c0b305ad57e62fc85e708621c1428a55d5abaa28b2aeec027002e10c4b0255d58aea2892a27c42f0862513a34dcc0310561a6a9f7d3ef0aee15e450f53ef92ee15cc4ba53a98b4225c238ac715132d308621684310e161c244e28e6713c9138eafc892b2b9a278c21784e313da12f461093a927db137c24653a9841e199c3438683131a27f43ea93ef119e23b49f689712b3627a42b993a8a7db15e49f653ef98064fbcaee4c21ab9a278c49595f909c627b425e820f0ae2308433386870d0626344fe87d50b82233c47693ed12e216444f493a9a7520fdc4da53ed841e1f542e088cf240610bc21883fb2baa12949f6816d13d21cfc2b74c218b4215c4ae689e3125657e427189ed097a083c4b896072c121fcc9aa87cf13fa170446792031841582626f95f8ac0f57e40118017085e02d426f849089c7164c96284e30046005c217848d091e1a1c05a56058252145a610c579085e10c46108490ac07167c24656018b3e124a610c0871842274c05289e9136a0fe49f855ff885a10c4afdc1390a7957e64fa95f5861a24aaaf7c6ff1351573635795ccabcb274c3a080a513d157764f4959b12e15736216842f01aa12daae2c42d085e1a8c25b559f8d4612baacdc17d2731564e495898d05e6268aab4c4dd091d551626784aeaa7b4b1405984892b891e7e06a879e96d70eac5b5552f85da4e5a525cb1d0612292a5f6c3f316592cee5968b3b17d94b4696884faaa371a1c6f15519aa320d446235519aa323e1c19d8f74aa330ce41a99028a9eb167c28d4d6f87ce35ba2b1c563030d53ceaeb84c6a9df08142ba9270a7db15e410292c8878f19841e3828e928357944a0446f8b1211ba0bbc57902ee0fcc9f6886ca86310b422794311a79)) (q (ReplayFast.packedGroup 6 0xd94429886b10b208140b892130b3e03044a144f382e6265c383842d0862399c38a95ff0a7a2c6c095808906ca214c435885903e210bc3e184b703d21eec2b78957143e28142d089770b3e07fc0b880c1242626aa0b9c9970f6610b421881730a7903060e8832d15c60fbc1ed899f26462772044c42d086257fc38a8e67128e27342a5859313910076218801d0e2a57fc3d596170f22146200ec5f90bce0074391808924c61e443824089803a06fc04489730a8a584a044c0890182007213ac59f1435030600b81bf004e04a408883d70ae2073c1cd87dd04061084437887110a220bc3d286ed12e2151442382751449007604483d70ae2009c00b842f086203041c08651022206fc09481cf003a0eac4bd835710e220bc93986ed13b202945114357917e0cb44c18a2b14661f3c971401d837e073c088838107ae15c42fc801d0bde302c12a84f312e625c4416885111e60d5a4b8c42f086249cc37689d5014a283a279c01d0bde095427988f384ce0964750484787ae15c43c692e30b1625dc50f86ed840605c40ce4651818217e42f3898d24c5165e2cb897287331d043eb8772853b254c2a38a1e84eb10bc21880a50b1a102a0eac5f90bce17d42f7894f141e286c3a095c2818302241eb85f9004e179c2fa85ef085e10c41cc85a101820ca419580a503aa28644a78973141e2d4c38b8a1b04ea498c5b586e50432086c4978a13039e103c187939d142a12e4343849084eb283c50d874112e605c42b8842f0222144c39e93f70f9e284c10294ef286a12e49a841d58bf2009c19583bf076e10b414e851303aa09d432886ed108e05dc7a183491e0d211e216842f1fb60d2488c46eda1560d247cb4651885a44341a48fd284eb10b42178f7d209e415c8048f1b007a01b4328829704ea211c43f843483ab10bc218852103aa23cc8288f8120be3c7480791d10dda21d2479c42f08620d247848fd51fbe05dc7cc429d8bf2009c19583bf076e10bc218829d11e614848ba8f6920de43040bb916691e710b4217916f1ec6458c82e817721790a76216842f11e625c4304834b22323d0c855910d00da4f2c14e8651285a21da4b8c42d085e413c82b90091e36181c9e58877232e0a5c91c48f3885e10c429081d50696414482f8f1d201e181c8e893cb0ddb41b443b9199282e1264242906483ab10bc218911d20663d1c856911102ef01b414e865104ea47346a740c1811210b421880c111e613cc2898177069625c20bbc42d086243cc29090ea8183167c04485a1143217d42f783990bce17e44a780c10a264a0c4e3842d0862286c0e7838321a6431c79990c921961bb4a4f93ca81830754931879114361b9494189c712e608140608667039e0e0c0bb48f3885a10c447984f3069225c68648521219513ce21684312042148480e4399811217e42f381450f56498c37287910e0a0e642d08547028a1eac27988f30226584a479c42d08623eac2908fa689e705143d592630bf21e443728571004e10bc218832b014a23cc089897509e625fa479c431085e17e4013832b014a05143d592630bce1e4438286e507ae15c42c98977143e28b40ff95850c7e1f4c51347ab804e005c4d14399811215c42fc8027085e10c41cc832906562d4c0528a1b141e13ce3a095c3039d0e660448399087316844b94399828a009c00b8189022604a41ce8fa0818310bc2d085930b1212444b98a13141e12e49ce4089818206fc044813283ab164c5094133804e005c09495ff137102261eb85f9004e008c00b842f08620224a50896706520cac09980a5137604440ea8398874f22e42d685210a521eaa1ccc171251e54944de81cf09721f84a7741d587562a1447985452b1e26f2044c027002e10c40ea812912ce0514a9280890a42408479c8ebf0c16363c02783a6811310b404484e11249022680e80891e6d0756216843121c6148487040c18182498a0b9c1e1243103061eb85710bf2009c2f3842f08621b943c885130e0a27040608329065602941df89bb0e8205cc1c083ab128a073c3eb8209073105ce218842f014a26ec1db8715137210b40b9852109e6075421c902f1efa053c0b3894488731c544dc8521085a182c4b88f431e0e053c21c49718e2a26e44b889450a8e164c4de497196d60864109892512ce02260448d8e83ab10b4217910d1eba413c85c915f1fa6053c01b829d022e4dc491c4173886210bc05289bb07ae05cc888826520a105ce4e087410ae210c431f89bf2482075448590331e3a3e04434814f007210d42ad888102e64f5a0eac63f0bce17d42188d8f03aa0a44796868f053e3d9a0eac5e70bea10c46c7863f05220a7415b868f217d030606085f90bce25c2060c0c12036099486340c193a607540608fa104ca3dd2060c0f313b6030480b49db8c16363c21c814f05523cca4e9c4312042099486549c585260aa479749b5807e182c70b948e934706fc094498d8f2225c639c870492c71c5c1bc494b8c0e18048b4492b82f60f32378d2e50de122662f38017047d20ae5f68b3a8f5f1ce4a64476f87e6073a34cc3eb039d18e60e8828a8b7f036c0368603054516f628c87910a2d166e30188f889cb179c00b84e503a24a1411f852b9ffa09644b144e5aa4a139426f830b09c224da272d52506120c3417b81d109be26ba271c6990d2e2824ae689b0899b) (ReplayFast.packedGroup 6 0x283a05fc487185102de0b8858b141d007644c8133016e0072046c411082e07444d5401d8b2602342d6801d062610b451385450a8e28bc4ac859f0b4216249418a3112f228844e58171082a04c422b8205097213842658c03126e281c96688cc816f164c05b80bf05f226aa05fc30b03a102de046801d062602fc05b830f039d02de3ef85470a8a16b42b8842d085e247449c92830b3e16842c489271276247c498841502621c3c102874102e2030449684cb096212bc05b8691093903063ef84bb0d2e030a05fc42d09c2115a046c08d01131c54aff80890b2602fc3d2854b0b4225da05fc5a112f5022621689970f8610bc218853d03e212dc0f487bb0ade022420a87072bfe1c542cf8173017e04ccb0380c11456288c5048a33145e138c2d487410976030e46d88d319dd03060ff842d085e12dc20a854b072a287c5028a27145a16ac0b886970e8254ec41d80c310d603044d54133885a03ee26f8456817f10b44ab895d12a62534afd895f0fb61d0422b84b909be33bc4ac93d9119902f631f830b1429023613a875d011a28642d089730b26162405e8a12811b16844b9801d0ae2073c13a83130bf2179c2fa85ef07e626e404689c72506253c08993d126ae25c2046c7d707e610bc21883150706275419680a510e221b4507882f11da1d0437683410ee5008e1f993ab26ae4f4200ec4f3004610e4011801d0b42167c4bf401d8046007404685a10195023605f84610072194403684351102073c40a8093060e0232065c1cf07da259a011c5930046032c00e85450e4610b4218859f145a03ecb0b8513137a1bac8a98521228103ee2a283f91379032e01184f30b26284c2cf8589143602f650780bd07f226e205eca1b040a1c8c0c48431017a146408887a7026502f62fc94cc8047164c2798571085e10c405e80231426283c10280a50b16275450d874326c21f541f392b310ba044448192630dca1dca011c0bd003a10b421880cb01f61184011818d0a423c6c1a8834f1ec6144c783418d9e3a0d441a78f690a263c22011c0230bea10c40c685211e3a3d7c6c7829107de0a6c0e8828b1e59063601185f5085a3d7478d8d8f05360a441f786391e5503ee216842f086206740c980fb031a067c60d91650a42457a0cfc42d085e10c482b852120bd06362178431031a148482f8fdf06a2144c8ba418d885a10bc82b8fdb06a2144c8b740fb832610b407d8521031a144c7be819f1fa50636290842d031a413c8b18351056600dc625418d80da10b401c843510ee21f48cc88e908c6174c2ed818d20ba0acc34c8d88831b4a5c1fc86ee81f710b421881db0a2603ec8b8905922c20d4460d40fb80da064c0c682050b5a10c4293852901f61f541fc83fb047200e46c7843520de21dc94b919924d108e6036843120a238348b380370ec208e46ba883d0bb64664a36846481f710c407d905122ce0d4401b86090dea08e207dc06d0b5a108c2188039086a21dc43e919911d2118c22f85d30bb6177421f84a10dde1fc472980fa83b7064c2188fd51f02067e15986991b1d067621684310ca201b405f8039086a21dc43e9199114e23a423195ed08be174c2ed864d0c9e067489d9151093212148a5419d840a16b42b885210a4613ec6f880f301ee06747e388290a2620ec8a087d50ddd02fe2168431017d032e2c48a1e817f44cc290912e817b02fc05e8a052b9a26ac0e7841305fa289a05ec0bf09e6073c05e8a012b9a269c21780cb125e136c17e8a148197573417d89a6817b007405f81cf0a8e067c05e80cb129a26940ed892d043256820edc307061e263c50384df2a35032eae684a712460c3c20989ae817b0b6417d80bd07d626dc0ed80cb1249076eae284a722f902f61d380b7017a11843f0820502e215c4216842f05e20bf424d88b903b649c425c84b1140e562c49641db8ae2076a230c42d08623d4c2908f5683b705c401a808f1016204440688152332207444f888108c2131c21a81db2079126e466882919de4fc424d9358874f0e9c32887e1082208140b885ab05e20bf441a8801240623349f8935919de01b424dc035011e568c26343a7885a10c429285292275067e50484a72b9a24e417d89b0817f13cc00e85710b3e02fc0e7819f1432286c1d384bb0c7e28521d3c3f30fc208140b892710b820444467926311da1b941cc41db8fc208149389253069250f20cfc7e1082208140b885ab085a10c40ed8651033e0e9c89d85250aae200424d9390874f0e9c24c9390833f19442168431033e12842ab913a83b70fcc1f589c0833f076c3f08411040a05c42d5842d0ca2126c250925304ca40fa05fc171084610b4509891b145a1d040e7841104060fcc328852f105e21a45c0819d033e156c250803501e640fc89780bf10ee1ba2297c3f30fae17e42f385f50bde242c3ba866705ae4e1c299449d8b56077441a88db117614ba24dc651085a10c424c849b093a44ec0ee852311b51946216842f086244e4290914289e710b421784311cce265c29e87152bfe1c1c3dd87c3025607a40f8856f096e2c6c044836510b2214c43584f312ba288c50485a112f607fc0b8921313620744196859f146513ce21684311cce1c54aff8b1b09e6152c32887a58b4224f2328d5ff0a9610b4218853d03e210bc4cb87c3096e25340f487bb0ade254c383812b0112))) (q (q (ReplayFast.packedGroup 6 0xe541b289f1039e0b64aba43958fda4ca21b2c2f5039d0c5618a8357839e0bd44fd4315845e08b41e6817b062a0d5c4b783ed12c90d6601c8cc686af08b418a822907e6262c167898b039e0bdc0558928862b073c1ab824506290d5e18381cf05ea270a18ac22b04523fdc1179081060e0c541c2833f2106425c39c83ae862b08ac1148ff71b1e4232183c22f045608b41e783cd0f764ba217ed07d1fee0a7c84a42fb8152082a14ec0b50415073e0e7822b045a301414e42b3845e08ac62e85fb0bd217dc2f8926b12c6255214ec29d254608ac116921d039d0a760e7822b045a4874184830b12690a6ead6843284eb574c203424d931627ec1f289d08473048c1da41cf9342073c1808980842f2dcc825420b845208b40ed82099e2e0a5c80341db85260aa479441cf839e1a1c4d08beb01560c2449041d5a2b6412419f90da83a302cc9ca41cfaaea26b20d0c229045a1a341684185a12e413412e8ee681870614061419f8ef21e843bb419d802e57220c6c3d1079a19845764173ab9e531429a4133807a519c21d4131802e1d4c3ab863282430f9c5fa40cb840a080c1008a94818708bc116875907a90306a358a44817f4c8c0f58914817b3ab4746833f1d4102e616093ac816f542476a408d8e2e0df2044cf731f220cfc7cf4017802e1392013c39d07522a1200ec3a52671005e01380170862007404495ff0a2e0444094801d01121c54afc80892bfe1c5421684311cce00742fc8027065214545cc86e5070e02dc2168431011214f40f0801d132e1ecc2e595ff0f8610bc0f884b7011a1eec2b3812b0e0e1c5473380b912ba27345118a8513b2082c0ba831506ca216442a9213109e26c4a7383d903a102e605b842d0862022429e81e1003a265c3d985cb2bfe1f0c21781f1096e02342d787bb0ace04ac3838e670a961f6c4a38953128a252420a8747062a53e442a8857109e2364a73869d07b207444a140b7885a10c4044853d03c200744cb87b30b9604acaff87151cce009c00b8957145627241ca85150a2e1b940889181016e28b409489bd1732275c18a94f910aa213ca7383d9039d02de00e843101121c5428a85f90bce51ea044c01d0862022405b80bd0172495c4bb85150a2e03043728111137a28b41fc80bf27de287c061882f12160e640e740c38dda073a05fc0bd003a022405c9257018228b405b8977137a0fe421885170222145437285f9004e10bc05289d706564a0c4e4831526c22184428838529cd02e605e8089017e02e44de40bf817e030c38480bd016e022400e84310a2a02e43728977039e0e7c3ee820307d62b8cb06886e818702f404480b9145502f605f80b7011200742fc85e70862151405e897b0a2a145c0888a850e0a513c511869926b2480c43681cf072e0d5a05ec0b70112007421880bd0a2a145c06086e50222259c4bf80cb039e10bc2188211281a0e5c437946110a225d41ac80a5062625b4941831512d102f605e876f039e0fac06089c0817b02f400e84310a2a1b9428b8111018615d40b894dd2406233c0608205024218fc5184121abd648b425d893b094e282a061c575040a1f54ac240c1803a57ba05ec0c1017a1f840e740c1803a26a205ec6ff0dca02fc044801d085e10c428b8111017a02949cc8567018251d40b6873f0af24a0c4e089dd139e0c54098870f07760e14abd8860817b081400e842f144a26ec05e920525ee4b1a060c1110dca10bc21880a52732159ca3a816d0e7e4a0ca6e8829105e21744858773138227749d289ce817f02dc044801d085e10c44b985150a2e1b9408889b90172284c10280bf0dfe286c2bc87d507f2561450780a513aa51d49599283062a271a05fc0b712e6022405c8a13040a10c400e85171372044428a85f90bce286438287db289e283c0b88575017a1a6493840bd885a093205cc431003a14542fc85e7043604844898704816f022400e84310246145a044c01d011202dc50980b90b3a085cafc40b9803a577205bc01d2bba007405b80b90b3a57e205bc1cf003a566c21784310a2a4fcc37286ff12ae287c4de8a2d017e4f443a083ed10da23b43b88667091a138426f8933061e289a044c01d086216e428a86e50112151c05b95dd0dfe566c4af8945053a073c1cb94608113007421885150dca17e42f385f50bde253c2a58a192bba1bfcacd8a1b1372283c2b981d5039d00762c98089003a02f4513401d8112007405e89bf010e15c42cf85a10b1228c44bc8a210faa05c40e7839717b502f618581ce8173255c2a48a2a816f15142a3895c811b2814b07894c811318fc05e8089016e030418481d1011a151417b89b0811b164c04480b70b5a00742b8808d145626ac243870901721364502859f0b42162434e8a2d12ee287c3e8874104022e0446d40c18b26022405b89330a8a24e205fc7e10fae28b205ec42d09da115a05bc1cf003a02dc05e81bd017e15c42c6926313721b940ea40bf8b4602f613a89730bea17bc2f385f9016e253c104801d010e15c43eb81a1137102de00e80870ae226e405f8a130fc202f450c839b018625cc0608bdb016e286a061c5f90bce06f42d19614817f26e400e80bf003a021c2b88a190fba0e6c061859d0b0a25cc6bb8a0e8187286400e80870ae2286c2cb80c187da1bac1cd87dd085e10c41018bdb0f5a05b40b8873f0ade) (ReplayFast.packedGroup 6 0x2d409184e28853365442d8d72844715c421482230c3e38c2111c429044615c430f8e04844710a42b882230ece38b430fc45511b223ca111c2230c1234ec43e88e9085221bc2b8861f0a2a15c45868dc31a161154479949511a2125230fc609067e3402214c2230852211421385710a2a1f5c2788b0d0d8620e430f8d911b0635e401f833f0e0d20e6304822110d634ec70d8dc1067e1bcc47588390c92192c70494791b4521ae304822110ee21f441c88e90de60cfc43586490c9621b4a3c8d96908b21541118427044215c46ca8e6b1c42187ca9b8d3b10ee1f5c361884490b7097465d442990aa088c21382210ae21f5c36184292a6e1d9c6ca8e210c3e34ec43b8845907219243258e408853088c6c8825d196d088e43788551ae634e46b68cff0c02216c1118899108a35644678429106e21fc2198d5291e715c445f48459ae635b43b3885b0c0215c4a3c8d3f108a355c22a88d9892a1f5c468c5f32961211644c8223084e187c14c884490b31b1436388591abd233e2b8861f1aae22fe22a848c913319243258d5928f234fa437c111251521b62da85b31b8a485c71a486b8b6a16cc6e692171ca1217637985db2325216e36186c5292a357a42ccb0d1a81215696186110ae216d42d98853847e004ca65484f9bc232b40a58d26908f05340a78c90907b00fc94b48359b9214846e148318ece1dac6ff482d905a20c4a3c8daf1ada0a9469f48319c7e0adc414482d99e63314673829f0aaa332a414cd590aaa357a411ce55067e3722406cdfb1ac20d4472f47fb8a2238dc2aa8e4e8fe335847088dcb1c9e26d471b47eb9b9a0d0473547e19b960cf46b047df9caa0d546af47dd8fba34d467f833f1a151f76a6b8dcf067a35ca3ebc51d292a14523d7c3a119ad1eb62cb869c8f574c641aa91fc8d0319e434085248f5319ec344863881a7033c06985ce8f4f03cc27c47078c0e1d9c3fd922a827b1c1c09e853c8f4b183c3d74779ab660dfa3bbc7e51a6d1dd678a8f4f067e3cca3b9c3551f411dc6117822b130e49ac49f476f8b261472196c57706591d8627e853c8ea31d440e782f512511d4617b81ce8e8b149c0b147438c1a1a3a02dc05b29d91cfe31e86370a4912962bb84a48e33140c28a428b8106198c1454715842649640e14713a09a0d0480c470f81a600a2386c3d503f60b7c95a458b89fa4ecc2c591ac865b05c49678e7f06591c260b8820514211c1e29d93a10e320ca237ec741088e110c30d849911ba22ec97f45f18be2189c312805f005102969fd848101491bd62c085cb03c24eca253c6270456129a316c617284a51ca314c6290c591bb628286d7021d005e00b93f88dd3005c37e46a7802e512234ec01727351a6600b8c5a8307005c0c14691802e1d42336c0171951060600b81808ca3005cae8464f802e4d3a326c0172b6918e600b87128237005c08d4633802e1c322fec0172b7d17ee00b86328bf3005c83a45f7802e2c7a2fac017280517be00b93788bd3005c9fa45e7802e49ea2eec0172659173e00b93b48b9b005c9d345c3802e478a2cbc0170b9d161600b92aa863b005c18e4099802e02622b0c01722f5156e00b928c8a93005c9364535802e46f2299c017244514be00b92008a53005c8c64527802e462a014c0170051149600b85fc8a47086c5ef44fb87e60cb4997819e89e71ad4a2a44e585561ad479844e3942e08cc26ccae9150912c68958f22895f1b742b0850a894f005c8dc8661030512863b38670893b0b8416991c08937180c8d94475886a125ca7942fd8bca0bf2231c3d72a3111863e58744887f1d34aaf429d8bf60a7221cc7eb25f910c630393ca885f16c43d4442d8fc2565205cc0770171108e3538474815f02bc6914417815e382a209c0af194d10460578e4687e302bc6e343ef815e369a1ecc0af1ab50f3e0578ce2877702bc72543a7815e38ca1ccc0af1c850e360578e4c86c702bc7124357815e391218ac01705b2073c94340518b560142183c20524e10bf62f68c6885f71a947fd42f3845e2f5a178c29113290b762d6885a853b1c6c8ed426f87b24e0a126c38d27bd082e96a956a8343005c117822b18ba26444c985fb0bd217dc2f888d10a8a0c52061c6030cd9009609195ba8043073ca8281a1004200540128291049a082c14e8cd30416030c1ab826f12de15e44f5426f804a0bc40e7420b849a009417d8025039e0bc417989288187030c01281cf04160bc44e8420b849a00940e7822d04de42d416e820b216d0b761168229004a09340e7826f0556401a105c48b0415030e01281cf05e208b41268025045208ac1cc80c305fa09340128229045a0b74411900685bb0b6c0e740c3845e08b41e6817b010e25bc1ab80c313ce15dc18389c303be05b41e787b10e7e09340e784170456122c24485cd21b642d484989eb06c60b743ea8830873309341058024849b0d5c0128291045e08b41f883fb049a24ac4b74365815e37da18acc2b0b85074605480ab12c100960e79505004a0d940e8896e804b0c54012816f06ca2742012c315031225ac1ab8399004a08a411580150776218c485836513a227ac3a193610faa08142bc877307de26cc63186eb067e270c1d389f687df0d044d943bb905e0c540c4896b06ae0e641cd8229045a0d944f5945927d10e9e7bc8c2b02510e6ea8281ce8733)) (q (ReplayFast.packedGroup 6 0x1384042947908fa11ec0bb8153160620b41698ace82ef327465b8c8923a231e2042c3b70ae216c40f381ef0b66021499580410926196433d8abd02a632746528c8902ee31e2042c1f501861f141bd81010b6a04a4042831d14dd02160fc81ef050a027c04248298ae2145c28a855501864afc0fa87c5109e0deca3a8d5f0a42030c0fa85b10b6a079c2d981691906054c5828b030ae615d44148b09157651e49a6484f8ae2145c28a8555257e46044278d5f1aa6350464194d300664cd2427c84f113309a4655484f909e216e1348c9c909f353c43b88a729a609a4645483d818607d43e2837d1b1634e46c191811a9e35e443b88a729a517662b885150a2e20f4427886b0bb1213e2b885170a2a096c95f8d60907b15c428a8517110621dc41e8e110866353c25686031ac233ac92d8e5a907b220c43b8889110a030c3e281f504860df48c0843d107a20d46e08dc9086610d42ea800509f120f6444888529a6176612d94908aab030c0fc81f503ce07bc6f0884f0aaa36dc2ec8d7d107a20c46ee483d818617646be884f107a375428894951bd617cc303843310ee2204441881510b6376c6308dd928f252c46cd92e719a1216e061883d0a2252542f687c50f6e1cf407484df0c81176606185551b6e07d43e2884f087a20f46ea81ef03f2079c6f080e90f6e115c64884df006610d443b88a729a63774288873d24cd1556427843d107a030c6ea81ef03f207d40f38de10ae216d42d992170a2a3774a3a8521076e4afc6a38d4f10ee220c45384571922013c22385d909ea15546ec947908fa11ec42acd9b19a247446f44853a42e460428a484f8186516c1308c90908b1894229483d81863754687887511021f042b88517161a36dc2da85b3299603bc01e851d01d2030c0f781f903ea079c6f08847022e0cf43cc8d4690631484435933115d51e662b885b50b664afc4294707815202cc53245eb83f207d40f381ef109d0bc66b083491a4d03a63078706818703a406185b50b6e4a242f540c383f2079c3cc92f501d215c43eb85b50b6e4a242f280fb24ce1b0c3cc883101861c8c17888448fe3003c12a4799906203a42da85b7251215c428e87d70bca030c11887bf0f6e16c442a812303761e6447f845709be122493387f10e4630045fe85471079215641880e90b6a16dc94485710a3a145458687bf0f6e16c42d9845709c21224a68879508161fc46008bff0aea2cd2418c0c30ae2145458682670ff732ec19f8c8a8e0f15c42f287d68187030c38387fa8fe315c44188e648e0f030c38385710a3a1f5c36185e5243635cc303843310fa23a4379876b0fe23532061c8550186354a383c70710aa354a3fdc5711aa64b0c28e47078ae21c1c061851d0fae179490d8d730fe22c346a0833b1a991fc606187f101d215c428e87d70bca486c6b98607086621f44748881102a17cc36192670e461bbca52875d1ada1a3c14882cd0586331469f8039283e036c64147f181d216d42db928901f5030e38380e90456189c42a85110daa183c39c8cff0a4a1c1493388750c8619e43ae86b310f635b48eb80c28e0f16d42db80e9251215c428a85eb8c1e1ce407d92668aff16d42d985b70032006ca3e84768447099c63e416b84ba3612074c2230e7215c407487c503ea145c586837f075d03a611188550f7e07bc28880e90e0e01040b584830912216c2f58e110ff61fc46a794750f4a21f43ae878f0d1a231c2bf83d30312469a2f5c85504461444074816b0e0e120c244885b08ae088c39c86252442006444c937b024617aa44cc2230d0e47ea42dc5b10b6635844148d5d0b762aac0708c8282d71c1c02080e90446144439c88550ae21efc3db816b1a7235b46a98d5f1ac22264301843310ee21ec44191d710d6355c312922111e60064a588e1d0eba1e6c33981bb052202d20b5c85b02d6353c43b88a7110610f438382230a22115c23e88d1009e09746c58d8d1b0e14842aa84470bb213d2468ccad190e32ac435c5210ffd05ae42a816b1939216e38380e904461ce42b887bf03ea1edc0f787c510d6189491088f30032006ca3c94b10be638743cd81bb26f649245c983ae8e0f088c28887390c1e215446788d111d6137c48a886b10b61c1c290886c90b7246c42d8d829237353c43b88830c821ffc30c8be3190d245669c8d6d1aae354c6628d5f1ac210dc29094ae91d703a446886bd11d5244e2e783b491d707e43e482eb11d61a3453248eb84461ce49d885ed23f5236632c878f05861a3a468c457119f15c42d985b70c4a1154910801913fd21b66c5825d195517ae2d885b509c503a60fc81e709c203a427082230ae221b424694b10bd61f243db86c123f521b627082230e72183c4368705230e19ec010852510df189422b486d8e7207e40fa87c50dae0dfc94d83b0844707e40f3943b044520f62b887d70d86397c708883d1ac121166c78e2119b600dc6ba422384461f240fc82eb1209088e11186bd108a10f422b47df8b6616d43ee92170fbe3492422c855108a355c435c2591b09211642a85710b6616dc31284552442006428e85150fae27fc58686c3085221146a9949910b7097464e48458c4a488400c800f08aa215430f8d3910730984641461f8c3e1c1e6c6825d1959187e30f8c8b04ba52d230fc1f90b6216d40f3833f1b1e20f4148872301d6) (q (ReplayFast.packedGroup 6 0x3c074804323560a44961826900e20d4c6fc8c971bde33546f9842b01e6181c027843b10ee220440a844b1b3e51e4a268df480e3184411f804323560a449618269010a076468b8c7d1a3632fc303843b10f6475c1788d2f08fe0afc6908d0700e24db2178c6070ed2468467d8ce082c305841788deb06fa374c1a883531a8e4b0c687437d82c20df40bbc1771a8d0df6aed81611922088c6db87991a1e00bc2d985b5242e377407986112462334421587c903f2366c8d582c91bd20ba41be8d7d0c4e15fc11f437d80d60894026842885e305841118db7010a076430782f10b3e5322178c1610b6616d41118db7242e37742aa8d0f03de07e40fa81e71bc21c8c6ea82f11a8e182c64888472ab221f445b855104ba516a178c1611baa088c6db85551a1e07bc0fc81f503ce37840b286d7045e211c31691ab076e0bc4a4282bb05922152178c7bf03f2079c0f783d305e20af413b85fb01c628e2178c7bf03de4d92111c161010a0764111833b06720cdc1be82f10a26343a1bec37d1a690bc639c81f503ce0bc496187e085e3021430f81d884470584111834105e2374c70081110fd71ce40fa81e70fc3058c1da42f184460cf41a0831302c207e40fa81e703de1f14178837b1bd6351c30b8de10fc235f43ebc7d723891f860b0808503b214346ee87e11062375a3f0c61701d21f5e007823e85e3088c1a0811106261f240fc82f10c2246acaed9231047e4d0414882e9001e1f5c3f08cf88faf07d40f381630fad1f8608882690fd636cc7108cbb0c0601ac9b647d7810a07640fa87c50f221ce438283b10bda4c4a178c33d02220c4c3ee87e105e2331439c811103f207d42d885b503ce320c0b1814d01c6036c367ca431482151452342f1810a07646a9803d0a1a357c367873902220c4c0fa81e70f8a122c6b68603087621dc45387a70de2090c1bf81630761088e17885d9044633fa2ecd1ab18fa09842ec44298ffa3042178c08503b2144c178837d258610a46b045eb801e4e32214d2c31aa6320c04281d90a1e357c9dc8877114e534c1c1c83929350df69618d7285e302140ec85130a1e0c4c19f8823010a07642898e210c16397c69d8877114e534c14fc259292d05860f3838103f207d43e287d702c220a441e80e306fa0dec14f8d2718fa32fc2f5815301b60e0c51e429f83ea0e043e2837b08520bc4199829f1916036c0a58a3d070628fa1bec42905e218443e481f906fa189c11e823f001e004c129932328e50df621486d705e207d41c086110f8a0df4a128328907b0bc4416c611298120a63eb82f10c220d1420f94c10bd731f40f381f5070205840fc85b10b6a32fc07180db152a2a4451f85470bd51f5e2aa842985e2184490d84288f3302140ec81bf03ea079c0b49242885310a43cc826319751e661788611047e010c009879907021f140fa842904860df41a68335068e346c6858cbf1a2e0c9415d82c9076e341c8e88d2e8f3346ac178442985e246ac1788429069a0d1c96185d98c221f240fc8d031a2e189c15d823f05d215fe007825288530bc430887c903f2365496186271a6a08fc1a2800f1c02531c12942f18afe0bc42148555010a0764214850d0f321f5c37883490b6a16dc2ec92891a4a148468f47d784c6096c6414799872e0e741c081f50b6a079c2bf816515ed15fe2aa84298afe0e041cb839f0f8a1edc04281d90e7a10a428781f50b6a2bd4618837d04860994378cd5f0a42526a30fc51319fd176668183491a7115fe2bf8d73069a33fa2bfc349069634d22aac0850a260762214ce5f0696358214fcdbb290a333a142c341252909a6134803d006631f2134cd1b005e32720bbc2671921045e14f8cfa8187357ca198cfe810b030c0fa85b50f8a16dc2aa8085022e05dc944837d050a10a428892bf0bb2187c6a7887701da09a46558c8b0afe52ca30fc25b293115fe1b08331141910a60bb80e9119e02142aa85710a2a15fc479842924b61766a4d8263190510a60bb80e90ae21f5c361811701861f140fa85b50b6e4a241be82850032233c0208455010a155411884290c3e216a142c5710b6a16cc4294177822e02142aa85710b6a16cc14280851c0a38a408b85551b8617640bb8d57257e38c439386070d8e1bc22ecc335066238c495f8d56850b485c28a92bf1aae05de1348ca0822f02142aa85710b6a16cca65851701de006c58680e91c0a347c6e18333050a38a2074c5b50b6e2112042c555018615c40fa85b503ce1f142d98085161a0dec0bb81652996006c08b80e91a3637040a7833315ca0d848e28d8281d3045c2da85710b6605dca6580ef0a3a0214586855501d2342c0a7803d10ea0a141a48345110235046dd87c1290a04540ca8cce81d315c40bb851d0aaa03a42ec833306621e6467f45d9822e16d42b885b302ee532c00d80ef0186079c0fa81650f8a0214586837b0aaa0a148e28d0306c22b940a98c7c850b053c01e9470822f16d42b885b302ee532c07780c3010a2c342aa8e111b96349c199803d086a22043e085eb022d05de0428b0d0a221f1406187b70e7a07d41bd855503ce05a41c340858aaa15c428b8515257e02146b08269195902162aa8829113220a407485710a2e14542aa85d901864afc41e822b0c4e07d43e2884f06f61b5c2929475076e10f42da81e70b6614840b4845709be) (ReplayFast.packedGroup 6 0x5aa05dc0e91906358404281d9022202ec2868b0d044235ca05dc0e9190601446b081531aa600bc088800d1abe030c07992a104c620642ea86f129a901460288cad01d2099c6b0405182c205dc0748c83001a02140ec81e70dca182464e803f27c6363c43e88e900a2143c65586c523f203d4391808503b2143c655829101d2320c0fa85b10b6a138c93f80bb0a42155205dc75d052200342da8b3107f6103c64b405181d2320c3728c9d007e4f8c43e88e910ee03b44408c6d18fa146427880bb0d8e03dc07a80512821079e65d873903cd05de0b0817703de079e074800d010a07640fa85b10b6a079c2d98a8515d2058c088850f24fe144c6b98e551c420a7c6c7843d0a42115c5fc8bfb16620a9c25c87db04d305c4a7741ef801a05840bb85b1150a16d457481f503ce058c133808503b2143c08880e903de10a46a94233890a115a111c4570c4a1902110cd4119fe354c0a680f683f3179432041ef810a07646af850f19fd05de391873904ce03a40068d7310b205aeab08d5282c305dc074c16b0f8a03a43db8161044505ae07482210b6a16c40b581ef03f207d40f38de1001a2ba2110c26b0441088e39e800d150908863e280e90f6e058439e800d19762bc4656416b81d207d40f3816882c302140ec850d01d200342898161192231f464e8cab1c9232b20b0c08503b2144c134850d01d200340fc81f503ce07bc1358ddd1baa3784687884728fd03de303828481eb003464e9297197503a60f381f90c2208fc02180e3258607d40f38163076a0034038c63f1505003607a807107ae003496185d90f9207e48d595db0c220b2416382e9047e003c07493111b1a321c6c88d83199236140a6860301b6555a07ac261001a4b0c1ac82230b6a16cc64592170a3102ee2da85b31916485c655400d801a0bc41ac8518801b003405d8071010a07640df85eb01ea03a46ab40f5801a01c405d808503b206fc2f585bf001a01c405d808503b206fc2f58161044603a46e1945302d5003605d82f106b201c40b08223010a076407a800d1b921f7c0df85eb28a621b2006c233017603d400682f101ee01c404281d906fa06fc110437d801a08cc43582f1017603d407b816104460df42f58dc128a6360a1bec00d04660bc405d80f501ee08861ac8e2106aa346a07bc3590a3221ac0388161044602140ec8111037e17ac11080f71916514c46840f78a4200fc9f18877114e1b1427c8009088603dc27a887d116e23a4440880910d6182c03883d702c2088c1be81510706514c639845b0e460ed222dc4470c3a186c04285a708b50e0e223861d0c3602142d38c710706116e2a686ef0e821f5441d86fd27210e0e04281d90b6216d437586cc86fb14842d885b5160a2aec0318551097a1c94a77422186b205841118dcf28a63652006c0f50176220c43b800d1a9e0df2006c889116e221444588090f8208cc29080f50442109c05d8359010a16c42da85b70fba0e0c69a8cbb01e605340178115009e003427c84f7160a2bfc031855108b61b2c25e87db0e110e0e44488850a4201c40b087c903f20d543628c7d09f203bc12e8d0306d20c94a5e924a86fb01c40b08223010a07640df85eb193a3704a29825d1b0503d66a9823319060bc46af8521044635041ac8d7310b202ec0388161010a07649dc88771106229c43587a71a7233fca2981bf0bd502ee11982f106b205141c180bb01ea35cc6af8d531906181c019843b10ee220443e8883114e202445b886b06f903d607a8267193903d6305803f03ea079c0b1843b10ee220c03881610f9207e413388d106d24e8c60583bf0bda0ba412840bb870610f40a2823305e20d6411185a71b9e35046398dc90ff6370441a86c50062013c9dc8877110221f444188a7101222dc223844309f213d403185510a9e186c30e80bb01ea03dc10784bd0e4a226c2ab929c870715fc1c145bf81d232822bfc2670aab0964a5942339ac215546938e11195a00c41118dcb00e205842d985b727c621dc8cb825d046636341b494532746302c9258019077e17cc16c8da908ee212c71b455586b2397c1aa8d6080e301c41acc1610e7202140ec81f503ce144c3f0407186b232ec1ac807104ce35ca1acc359192e01c41338d4c86b301c41a88d53044635040b0857f10ee220c1ac8d3928a6003c2aa457fa772320a1acc07106a235841ac8555001e03a44358d568aab0d4403883591aa60d4c67f82231a820bc404281d9101a10a42d094a08853320c9dc887d116e22044048877114e220c019814504c20df663786c5010a169ca4d86f1009e154427c84430a9e018c39280f501ee02ec25e820f258217021acc07105e2357c72a83511bf10bc604281d909e2143428787de80e3088c04281d900e20bc42868b0d1b9d0bc6038822305e2373c6e48dbb0c2e322c96182231a1600bc079842b235608fc6e08291001e010c0748ccf1b86064c02783591b2e51e415f8dc50b7e3732178c07125861efc0f782f106fa0f4c30891ab047e09a4148800f0026010c07494731c6234d472a8cf91b6632ec7108427009e03cc0c983598896202c1ac437da41609b403892c3235609a414882bf06fa390467c8cbb1c4216fc735437d8fd60582178c07102c202140ec8e010b3e1e92038d2c30b6a16cc178921700e10bc61118dbb06a6342a038c611047e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53dc0b0802105220abc8298e9d20d20c04135803320720fec1d993b706d200a41e892471826418424c905b23d24a2210bc1610e4e085a110c2090916076c26f818d0d4a53dc20e80210522189c31f86bb0d02138c22d82210a3601049bd81af0346176412a85dd076a0a72110c6a525da2e141108cb083b7076c144829582c2544c157952285130824148818d03b62444064829483b7063448880c909c24a6c0b081db051207d42138e952086412c35a9047029a54b2213c18d0192138494d8161055e3a74839814d06020c1457d428983b6063448884e10412026c05380d902c200841448e952086412c81e803324561ad443b8879114e227c263849708ae017494480290a3e040c080904515d64062144c2af1d3a414c01983fb08ae017494480290a3e040c080906d204e4cd457541db92220634064820905222ce40ed82e9083a008430686270512524a0fac1611f0a0abc7bc407780ee07d49bd43fba0d2125c259848120ee10d483943e594a20fec54d41db8042056c158865303b505ee33c817a86b31b347bf40a580ee198c92380a508ed08261ac84e104110d66073820885331074170862705130a1c933420982c20a241568f1902c20a2415695110c1a082432c818d083a0084737803312221a9435d86350a4a1b0c22d84e305e23c8c78e8f130c0e03e419d94ff10ee21f407688e924120f94379428982c25444104865905220634144891102f7183401086a523621aec0bd95de85130584a8882890d7a2442144c1611d2a0d640b09043031a4f0c0b0903f009e109c78b802d01b6544410486590c1a00843138525031a0b8420e8291060a09ac815829905e2138c80c90450512089c07c90410dde01b426388a10fed0d660b090431e2e3a5401680db2a2208240c682e105be40f48238359092e466c21a847f209110d62dd84c52bae10d21acc1612a22082432c860d0042189c292818d05c2107448882a78d76138c43942998c1a1cec35d92668513020c5e1924708fe2e3a0b0c2ab054e05849f241f580ee07d40d78059050905860c6802105220a2432c82990d4a0d64658860d0d7605848d8817b83d6088431a852482c31af435d860d00ee32c43528659083a008431385850a4a0584110871b170a05ec3f880b48c57084c455440da2160d547d9435985520a9c1338e72852b008414a4299831a2444064802105220a6498582eb0f6a1ef40ad82b10b2e1bdc9c04299851219640c6841d00420a44170860d0c4e1a3c1438640852b4c2c17586890562165c37b8b5a850f18e40bb42578f0a116a0edd4e50c561ba45ad418d83b60d6414887132a3e13b40738b85081a0a6414a82af1d3a404c834828b00ee0a1c83084db031a1a8c24c905b04ae09847ff42998e26547c27682910c7e0ac420686c10fda56045c280e72af203640ed83591d2a412c8218299200e0a2c03b828709b6063435186ef04ae40f48238ff70a96013424d440d8e26547c27680e703b625f420686f1052a3a3c1308ff28de310340ed9522881b1c4ca8f84ed01ce25f4206931126ba01543784727852a0abc809472597924a22378c97d03b6547c56184830d461bbc14a90090932402a377d041093240fa104c209052a0ab478841db83b60aac153828912fa4f92144c293054e099c75841db854e0aa414881db05563d6414482591e49095e1b482568513189c01093bb0cb2183400c807f051214948bf875307a1156e1a6904c86b31bc4153829506b21bbc1358e8e86b31bbc20f802105221c949dd8d7f0cb201ec14487132a3e0d64393874f0cfe18e40b0435985221c4ca8f87250cb20a249dd807f00f61bbc14882b1083e008439387e506b20884311855a8e4f0a44ac383fb17360bbc5944725855e1bbc153826b1d391c4e1488a588ddf1bbc1538295055e0ab4802903912fa3c52386c10100511bf627386110ec51bc6377826504d63a52377d02b05260aac15490a7221225f479f46db8a4e477a36cc27d0cc91b463d987c30d811b361a4834d20d51b2e17b83091765128635a84a088e311c4014408583060212351c30105de2f02194c2f1065118a632f84768adb1a442b6408f8d22023a098c4190262030a30fd21525f6485a30ecb6d162e2d9400e8b668ad700b42b5461b883604dc05d429f842a0a7a30bc219019202ea304cc470e263de21f1c4fd07c517ee1df92148bb3016402a80ba8b87043437094268b7f0af458845b78682543a2dac803104253fa2d9c6a3099e466c259958882b3152c3ed8825236a05622d8c07f0175169e05d864f0aa915fe2bf85a702a605347bb45a79d26053c73d457f9f063a6a006c00d0e19016e006805a894f00342534557801a18a2193c00d064d155600695268aa30034a6f454d801a5782299c00d1469046e006811a89f30034a904073801a01ca271c00d0db1116e00686d0885300348d74383801a53aa1bec00d29f50d6600691f285e3003436d429f801a4f3a142c00d0b850886006934283f7003490641f5801a47720f7c00d0e95079e006925483b3003490f4177801a14ca0b5c00d2371058600691c6820f00348ea40f5801a468a074c00d233d030e00687cc817700340fd408f801a1b6408340858c721cf2028c00b000a023a006c00d04ca0142006c0e9010a076405d8cff0a2603a46418d6100a200346b988590e4e) (ReplayFast.packedGroup 6 0x82c24181eb0aae0a9c06c82210caa1d6a0c6c291014a025c0a586b714b253dc28486bd091635c40da94bb0f6e08ec35d860d0ea215fc149863f0c6a115c378854b0172063485740b9883a0a2432c80b900b614943938bcf2421052e0a5809712210c060f8867505d5052e31f814a83530c0c1808a7c82971a3c04b829114b210742c3814b0ea202943898f212306563c05a81a905be101c40181c9034a18aa203c09705224a9c52c41a9827218ec8d881e3019a03440b185dd075e06a420347138d1e025c1488a590d4a052c05294f729761c4c33a81630d4a084c26f880c8e271a94a7b94bb262e46c2350c097060629ea347c5870522029404b814b14b21a843478b628de3025c148830318391b7e0f192ca8d431a94a7b94bb02cd052e04b82912a1618fc2c3814b23061a841da8b628d43161c284814b02a646a2347c26b2351052e0a58291012e18e631f950a8a6f4ebc8d8414b876a0a44158823b012e029417794f72976052c284c303012e0c0451f42ef8522025c52c42ab8b064c720d4c283077e05fe213837e81b31a442b785370185025e95484e1012e4a6c17780c5201a086419185cf012e028e10c8162812f0a44051860d02fe0aac59c80a50d1e036404b878f0f260822051c0a501b20aac04b874b076a1ce4acc841d25e602e40ec4097915e032420e8215012e06a405180bb0a520eb21c3d4db0a121b7a182c7570ea61cfa157c60d0fb50aae0bf951e85330df48fd42218de2041c1b683d482ff03640adc63f0769036605282910fee03640ad862718ea49320adc39b2a5254cc110804102cd036605480d90c1a1fdc148839b014a056c97992ed0b2e101c982817f09161e3ca86851c82b71fdc06c8b390c1a0a441cd80a502b61a3c14c863929b1056e0528291294603663898291047603643ea826b0f05036604d8291014a02e40ad86a101b2115c176874f081d0366148809b02b61a8405387f710420e6c06c954d276e00a408186270c82183c22b88730966120428a40d9814a026c148882111ea0a341df815b0c4e190430780b9201a08ec182840f2a6a53a406c837b0f664bc206cc6270c82183c18289410bfe036412a838700920abc8d982ab0d6a0c047bb81131685056e41087f701920a441cd82eb29b21ed40ad86ad0d520212410c7f705220294276881990061fca3fbd51f0c7e547c0548291014a528c14882b12a3e139c3fb480d8d82200e3f2840e8e5f1f64397460b8c0e182ca9b907a8ca70f543a986528ffb183c22d87048ff7031c2e747f7814a1b043f290008f17116c27185188c731964a4988d90c721e2c39e42098a3a1454081950c829715fc155814b0411023e04780c28fe303142e647eb98ce15e42b98b4e8fc31f0c3da873c8ddf4f248e741078832030c08386ee8fbf1d4c1ea47dd8af22cfa3edc5510d1d1d663ac955a8fab1f54858829320711f56155954885df0bbc0e747cd88d6466a3e4cbef0dd630ea0fbc1e503ee038a3e2c59f09291e0e4c282ab2aa913163c184c48f831a9416c81cf083a1e0633b87e50cfe1e043dfc42701850f0e3dd83c306f51ede180830315291e6602a82548f1b40ec80b83411eed161606885848aaf107406187210aad1d8e180830315350abe81c82af1f811d3e3f184288e970294148840e8e4f0b640e7841d01860bac213862f04a90c16180830517e104d609a805e8e3f0b7c1bf471d83ce0952389c4e109be244209ec1cd02791bc632a86ef8ea61492367cbcf0e3a1492351ca9b15264f5454a4689a7264a22328c2d9039e1942329c7570a49193e92384928aaf10742ab92108297052c744814f1df116ee7858e6d029e39da2c2c5cf02c515962af94768993167c28a44c58f1a030a24cc59f24c910d67858e70884f1c7c38d852487f72aa436743e58cbe030a1e2c7030a490abe19e90d08553398c17342979e9e0aa481d4295938a3c7c14b901085130f1403f949c84431074293861681d707940fb80ea814b161c052421783c64cf2104cfc11daa053489441f5aa3a545a0edc491092a1624a3b41b79eaa037c06d8ede835718bcb08414b82a6052c7f5418d9d6a052c7cd417b8486207c17883750aa214920b0c2550c9e14a405d40a5814a0a540528291031a05ec0ed40a583b6137c05240b586060a4460e830114e902960ed8221031a085c16f86270c76082435294f70d66058420e82912b6e02d40fa8e95209640f482180e1006648ac43c889f098e132424b80a50dde4a241769047028616ec82481b7035602ea0fac0b5031a088410b82df0c4e058415790691d3a0384829803303b6063435295b70c76085c10494f7083a0a441fd80a504d6123481c81b7035613e205ac1db031a1a9411086c10fca1eccadb82170c4e18ec10494f70d660584148828926f602d40fa800f005609541af83e51d2a412c81e904301c248ac13588792056227caa59441098e406424b80a50dde1234944853f208e05348db850d209902963318477014a159421343e586020c0c1f2428983b6063435282210d821eccadb82170c4e18ec10494f70d660584010829101b2029c8068b8505123a54825903d208600cc9158879113e131c24b84270dde017494491e90051109e3319247014a237c1e84289831a088410b82df25362e148068209014e03640ed86a50d821f943d995b70c7e)) (q (ReplayFast.packedGroup 6 0x2a5237ec6370d4d1bc65a58a57097a2d42367c50b0a291b362cb82ea8d434edc2f7469d85ea2caa34cc2f91651092e12585248d1f4d74318820a8d034dcc5d4467f83c2070a33cc5b90fd501de6c9807682631fa409846058aea1c22279c1371725068604b84f2802f19a400b411b8426046a0a5c14b034116d601e85b4822f181408b466f8bc61a6217ec5f305f914d633485348623025c18842ef97720bba1f1c75507c5007600e87508cd322bc3a8428d877e179415d85e3230a0a320f3c24303cd1956a188bc6854700cc15144cd8c96133227cc41d09f10ab6156935a8c67529c9d0462b8fb219a230ec4d7195d185e17a8a728bbb473c12588de853f0d3c1a88fc281af0a7c248407d80fa035a2ded1b114b116ee32583a0817302e489245b3892211dc2c484948b4b0d4419d90248b0f099c778456f86f652b429440b5816a08ac1bb456d95b62f445e5455785a61424147454d9d9a099c818450985a60efc16b44ef8f9230f2276c56f0a1e15b2274d4ad0c65139e20092150b79136e271853e87ef0aec5df43eb8dd21cf21f4d08904c23b42084c10901750bbe40f8261191d04e609c939f0f8e0bba1d9c7030a9104860908be884df09bc60b401d803a02ac9ee418d831a1472191c4e726be0072181c6cf01850a5632681d8821f106c3f2810f0d8106861f590231711007600e81a10c4e31d414a423b98ea08642ec861704a506860d0801d0476096c31f8145012e0bec1f4835f0ee20864276958b25360364806832300e60104386837685f709d47fa8e92834300740d086270cea0a562738243103e08645c28294849b1f943cd41a1803a093409b841b043213b4ac5958f064601cc0d042b188361aec33c8681084e0bc41bf41a1a356007409b8219012e058c29581a10b9d093631f83ae847708ec8ce90c5049909d612c826704ca3a8a126c04524dd05661cf8435170d007631d801d09da1ddc0ac95a705f505660ac863f003a13b480687770f8628720e8c63b0a49007600e8095812e025200ec4e701ce13bc00e40a59dee099c838401d89ce0294adb81590c7e039c04d80a70562025c00e81d101522e1413a824900522064126830308ad0e0e762826720550c0e944850110e509d627380a502b218fc37e80e70136029c158809706b202a435983b5081e09d4ac3830307d6408a181c38327c902960ac863f09ce039c04d80a70562025c00e81d10c6a18ec80686bb0cf205ec05241d18c6a139c8068a9f0d021b4450e401d931626744cc8993003a0742158c09703420c0c9d084510b4a470a14fd24726764972052c3b50149093626d9393244a0c741e84245881e0a7c2044159a63e025c122863f15962dbc5c38b83122e09840ac424589da18fc12287e5056234da122c4e7263e0fdc04b863f07660934122927924ea12be7688267206909161fb82450c7e569404b82f52b0e2d7400e8b1487ef091431f8097142e0fdc17a84af16b90fde45780c924f20bb4aa8863b0c6a005cab386d10a81091631f95a5012e0fdc12244af8a962b12126c3a307162b22122c09715a62e945b8824d0486091493c8b58886b0e5c1d28a84880f1ef43cd43f7aae22e9a1f5c3ed07d62c921c1cec521fe00cc301922b10f6475ca2391e507050fd6a1b91e08707429c145910084eb1874542425d903e325412e8d4884c709d4207425b903e0e0c131825b18fd0fa6ab78b8707162dd21d0c60312b619ba1c1c81f191e09746a24359aae62e1c1d18ad683cf207c0f34303812e4c7c50b4215863e0eb2072c0a9042a481ca958ab101ca0e0c3f842ef8a9a579c29242b7807a3bfa013c027056e0e5c1cf8afc856f2a141d483a515cd06a657a81a8854f57649e541818a52149c1d940818102060423b4297a9e648aa14ac617256d0a4e027804d211d0a267388e93056e3b52110d15d226a3f3c07b90dc820f0dc408341a9950a0e9464c418d895e14620b2c7e50f2d052e1f483f507ee2d12087c6770cfe14bc3df40a586f602d43d987c32311025e04b80a5122102e61ac86cd06963f9a05ac42706f502960a586b70d76183404b8751014a0a4417780b90c7e18d408780b525ae48740f581f101a247143e0817b06f61eeca5c410f8d6e0c041da83af02be4edc3e0811b081d02d60a586bb05de107435b80970ea2183431a86590a4a116c1788291014a18fc05c86150526563c08795e3275a2f3c05a81a90d424332087c427264902e6177814b0d6e1aec30680970ea2029414882950c6a02e496b921d03d603448e287c1031a03660f881e302c902e61778291014a052c14482970d76107435b80970ea2183431a86590a4a138c1788301021e4d0405c8635083a1adc35d86bd0c1a115c02383150d3a036402e81ab04410a5e0b382958a120a4c2c382ef25ae078c31f86f10172025c14a84e90a961eda149c63f0de2142431a82ef083a052c35b86bb0c1a025c3a886590a4a116c2c383b50172052c04b81a907420a5c37586830ec508860839392836b16ec21a418d8442102206cc6350d6e183400b82a7236102e60a58097014a0a4452c80b90c6a1adca7b94bb02ce0c0420e86bd0c1a1d440b1845703c6005c96b91b10be60a9c24185b281730a440a580970d6e296420e86bd014a122c6b886bb0c1a1d440da818d0c7e18d422b83b301721a0c96a92d7243a) (ReplayFast.packedGroup 6 0x4941568017086a03ec235c6a50d4103ee9ae80fa886b0ab417680fa87f7406c19a905486f30de41a583351d210de676183311d3d0bbe863902d067e445a156c17b04ff059c109d2c305f505ee31f8213004e18ec35984df1da205ec88291212252444c0198267245640d4440921b105a20547de82ad1e9105ee768801704ce40d441682bb02f501e603c827f0cc9084e0138212856709941358e98853b02c4023421389be084a11dc11f0bdd084e31a863b06461d4400b821308ae08ec9ae82ed00ba486c9aa86a505664844944820b264612cc3a9846b053a4f1c058938485675644adc86ef1516142211dc63b002e115c9ae935516ee0c8c11d83fb251212cc240866a847718ec00b845726ba4d545bb86a505b20bb4adb83230ea21acc148853d179256e490a850d0c8609ec1db82b30476445476a91231e9a42c40708e1484770e848878ec72152243c7a042138da218d431d83230ea21acc00b829105f608ec90d9227001e0044021845704260e84321852505fa0de417788450d3a15b2177ccaf0b6502e69d080b884773b54130908a84273b1c130908482f7444c76891291e92133485741599d9a05347dd4017802e13741ca950b23fe209a087c4dd08ad035e09181668103211422b4077886a05645b240178102130c313923505de08eca8580170986017407d40178986189c00b8081246a0bbc11d950a802f130c98891c50102189c63a816903c618ec03b86a50c4e08ac35d801702f61c6c9924077810248d417784c30c4e08ec63a816903c6059c98886a505d201dc31d91c5042608ac26f95b701ae043c20744c38102059c26182fa8d13471417d4681895e200c13584ae85f70bec13a95648cd72bbc7a2461f8be611e423686ce8c3b0df429245dd8c4e313a2b9c5190a3a162490b44bd884e0de2252d59724950f4e0198062872300cc01e8e8086b3183c32042b3931219920a8c73f0cba19840b5414ba74218ba0a1d35d08ad03961e481868173559c2a040a78d124d7204dc66b0fa61292040c143012e0d640a5808109be02041918097013628dc56991ab0286285c1ac8caf159a12f42a6409b812e026c2a580810646298c1848b828137050c04b8a1706b202041918ad7174a299c03084df0646299c6578ecd097a2e42040d1ab0286025c1ac80a70286025c50b809b15aa2b1c569893f06b223d405c839105f6499c29e860f09fa2b440a880e501022b620a8c4b90976115c2248acc8173050c47a8097142e026c56a8ac715a60d6451b84c10172499c29e860d0c1e13f456880e515b214f427e859f0a3a1e74a8387c5092611542658477274200648e240e595ae2b4c3758573273a44b42d08ab68173025c0a1835905f5026e0a1809706b2026c34080a68137050c04b8359014e025c0a1809b150a152c5b3409b8286025c50b88a311ea026c2a580e505660204159854b06b24a7c5d681510a7a140427e8ba10ae60f4c270861d24fa02e21e9c50f225a40dc1a8910709c2225c24a415189c2187493e8ea681cb050c395409b8286025c50b8359114623d41e9839101ca0206040809a81cb2e94451929f174e1bac76b814d02a225442708b9d01ca494459043d3812e553a053c27124ce421a04dc4e10c3a167c28b87c5091a13f404d84768103138430e859f0f8a0394246809b014e17ac040846f08ed0e460a182b3a54a1384437425b8c3e14520a1c097028509163db824515ce0e2c572424587460e445f2414382861efc0a5d1ab095d050e04b863f048a050c04b87bf0c7e0acc3e4814b04b50ace31b91ab1019096e31f95431745050e04b91ab04b618fc15981430bba09141e987c98f922e8a1e9d5430297151c0a542b3aaa62da20a1c0970c7e050c122d53915a9050e15991ab04b618f431b87170fc205dc04b87bf0c7e542c1228ba30a8e2e5c0a187e6848b18fc04b82b32a1620642a391ab0f7e18fc413825b0c7a18dc38b87e102ee050c0a5c30b16fd050e064848f0c7a050c8e793a12386091422a8bc9242a0a0c1e993cd1562029c0a54819812e550a406c62f05f5177631e82b321221f9c8e786ef23861774a3986a9060a05aa317c2ed2ace2f1a29ed1c305da14ec29e862f2acd200e1328e9a82973d6c0a594a1081b103481547c1820a0caa3dfc7bf0f811f6628c855f0a39022604487d9067a0d5485247f7a1ae0cf47e547f1a42a118a304c4e30e7d118e23186088fd71abc9a3455982e215623f4c4bd16f919fe0f4867e8fb706e40d680ba82130c8c41380951acd041608281088adb0fec18482f70ad916f62de950a8fb3400c80a47d595062c3c59683f9183d1f262a38b968f8f0b4c3b182d68f832d941d18ac685bb1f4c34b82dc8f7f0e741cb8aca8f6f0e741cb838515e51e6e32d865f03b223d23c9c6430b651dc63b8830b05f22eca3c7c63701090f9632d83e486430c841bf4783812a4bcc413477786760d4480f477197e20bd45db471d88521c723b1c27708151d5608094b68a131424195475384964d723a7c5fb0a311d2e20d87170aa100de01f80368d3b54bc9e146998d3a0c2c34c424b84f6092a39ec0bb05be0232393c76d0332239a38cc90d11f91c261868708856f00e415b4037806e00ec782469d8d3a2d0a2b2c4910aca1252155c2ab092907e62f681f8831b06340ec47138b121c6435347098616))) (q (q (ReplayFast.packedGroup 6 0x2afc9e98ac08de32a042a28a7e8db729f417a8a6a8d17293c5408a7d26722a1a2e6c6db0d161bc42e688e28de31b6c011868b1506241414f8f5b0a6a09dc0fc948c8db718fc3a886370d4e1b6c15f860d0de2115c961940b10762412378c48511c51b6e30686370cfa008c38686db08fe1bc2386c4850de3145446f8f5b15051b6e22b8a83120a3d6c25988df10e60bea366c29f291a3d6a336c66d13351a8e9df829e8d2319a4366466f8cd219ba329c22f0e190ac600e82b082c308ac0b042478682091a276c69109d9003620c800c8c67181ca5545cd890a088a067c4cb019d08ce02d8456819f033c119444d853e52847ad40cf889a033a093c6f10e2a130409345a78b0a06640cb8f00824f1bc43bb8714823f049c08f80288b0b3ecc88381951e7d053e0a781531d0d156e2cb82e8881b4edc12487c309d10d0e17f8a8c853f0a7c1a1840d0ab63de2206c347068a3e1a14fc40d053e40ec1a98f76896f115425b4535a4ce07e429a450ba4ce0bea26dc20f2b190d0e1a4834306963f4225dc6db15f1109e0828324870f0b84988430790aa455a17ecc1f2809085e2e382170b910b8e21383ae85bb0f04205425da84e17b4a2040cf819e12d211fc419064908ee13c8858846700a406787cc804b009454b41d583c646920d3c51510ea142a087cbcd14f1008e0119281021e008a0c2ceed067e3af20b6c66d273d029607080df1ce9008e01180ab004602cc0524139835e136a052c023059a008416282cb0d1a183409c873b0e6a18dc05285510912028405886a7070e2412052c77904b9024e77a82612135015613082591d31009625d8a9480474aa43a8813900460eac39c868d120a18dc02a802505861612012c905012610745418751059e09e413b80250e262034092811d030e0c5407a4093a5860afc98b82e480ab1d44482841d0c6e1a9c1d5873b0e7218341c082430cea0954176862f001e006c02a8457046608fc25c84cb01260f5c93f87130a3a145407a811109e205b405282dd085a061413483070e4a30da0c2ca51061a2d0a052c30906160294556832d15690296184830b14ad024e482841d059e0b8443c4023a5f21a3404982c3004618341d68751120a0b9c29a82e52b3a07ac0f180cd01a2173420540238ea204e439d83ad0e96183439f83690c4e19d404982c305921a3420d87390cce0e0448292d504921c4c5b0870f08ae08cc25c851d0a2a18241718023024e06c42d34023950603041eb875108162f54329816d014a008c184830d27c1008e351830b14ae2ad4556857700450296052818506120c3462087dd18710616351830b25bd024e1d681390e761d2c39c81a70126489c007860d120a4e5c31988450466238a09fc30507a1024e16781a70ea21a341d6841b02721cec3a587350e721c8c3068291120a2a0c9cb827904ee18dc319873f0d861c4ca3b809311be0bc428a85a104661fac2f582fc81271d441bf81e903c204fc29485cd08a600ac3ea8233030a209c79a81d5278253fc3928881102a024c048806d01b63b720d3c75102721cec1d6874b0e7218340d382bf244e003c98892d511c61c3c11941a78ea204e439d83ad0e961cfc1b486750e6a1ce4167841b120a2a0c170824908c6138c28a823b043e069a09cc68d253e1a34952862508ae11ec47a860d090a188c96d929111461fbc1da813904b61ac243cc4e30a2921d69b1851c90df003c913438788ae0e1c105405f80be00a23fbc7f7069e0cdc7d4486d90aa455c7f6833921ed216e29a850510b30c54172483d907a3f2c8a7834121ad215642a83530682436242acfad06763f322b1d21105d5087610e95a0834f090c40f827704f20b8416f80c3034e02ec074856290a702c4014484f806600f473d4847800e0a8a11dc1270475109e21386b090771a3c41d483d907a3ea41a990ee907b0ce419d8fe6907714d42f6820a85bb0b746198741187920e60f581e303850c86b058320906b0c54174482b8bd24c9a2c2c2e503c607c40668584864314d417281f106420c523bcc419024109be19c8f7e82430484596882b04dd12ee25d84c1151d04864158121165907368c081cd0a2d1c962bc857718ca30cc1878aaa8e1f1c9417640258b42009225fc4bf1845079e0f380c2819f033c38747778976294a358c779075d06ce3bb8adc834f06cc0d380ba83cf079c3584831a55e115a414c06b0545209e81e90d5067e44da412c52906fd043e9528625021d16966a591c3075d0c0e3d9830285bb30f46118c0918720b7461643038f761f0c18141d58b4a0752085c10b2b55208e74f833b1d21203628c81cd08c51dde3bb8ade8b4b169483c833721f51c563788a55097e2d2204ec09d0e2903ee40680fa9043107452c481980325272409ca9b0af22942406c687002d1b6e36d834d066a3e8a36dcfd10666437a293c03d00663a0a0dbc1b701be0384739405f8a4e017a2d8c26b04be3a9204ec0ad013a1b6a03dc07b0b61200e00994648fcf01cc9bd47c9820214ca3dfd1cb1e911ede2a486c08ea7204c048472b9d560b6c75b46cf812a1b02332c039260516ce32593028adb0cec1a98fa089b7047c0d1805b00511336059957e898708045214435806600fc74943c58df60f121cac963048903ee1ca80fa855b4984292866d09b505ee76b83551d0103ee0bd8167023a) (ReplayFast.packedGroup 6 0x1636961806e8adb207c121841d021105d60ba93748ab32a740908591039514ee97c80b4855f1f2c3da87c30d6e0aba158c0730ea2179a07fc0ff0561141603983b484133b5c19f8eb8815313842cf807301ce02a4104426384c63f5a11fc7b306da08fa27fc709155d13e69a9890689df0c8c05a82f3002d0c0e181853a89a7471440c85dc8987189c17d44b59d8612d41339028896b3b0c25a826b21a512de4379310896b12d438a91aa896b4b0c76190fd096a437c9698f3d2356576c14890a521ce01ac06d81da896b20b47d88ec321fa3cf415c819321ce180c47c8881102a036c048410982122962254c7e52a15128e2ec91c488e3542c0c686590e850ca621d88f90651112624984cb28ed109e2b690b31f85108e25b919a884302d416b4405880a4cfa204c7870efa116c30e4165ab6e0592203ceeb07ef098484c4295ab5a10ea12bc7e50c1e1dec33b86b704ae1872001c6c50016000c968843a82630c8c3a88735052a04c420441d587ee0752006c323001909be1378b1d06460c2c59141d589a6112455181d509690fde26984490f6a1f0c5ca4395872a009a1f5c7e125b50ade01b82b687931f8c3d4867b07d50e863da8406870b137c48243378b0213f437a85cb0f76540a183c76d0ce50bd61a0951485e70c8c053426f812e292a131c1931ec108ce1fb840e843310fc314879483fb1ed43de879680ab015427f41db8c060a8a0e4c6371d5207620c6c3230f05061e3d590fd20f60cf47f841638c163fe20adc22b00ba00a20abc397070a2dba083d451022901ce08380a900e5041e039951d16f501ce039815704320c8c0838125023a228c2f4943a820f04dc0b141059dfa0d4c74440cf819e3f5a072c3c9084d033e1a9916c814718046de407381460084067821909c2403494d80eb02c601cc3fd40e190460cdc1a88ec2818f1bfcade40c580661fe41e940a3819e02acaa081eb018a031c051812505e6173c1168262814755040f880a281a70c2c59740cfaafa033c08e812501a608a441540d3819e047409283232a3a20ac116822f0042098c01182d2819f0864abb40a58e720632049c41b0c36041404940999d823a7419f8efc812701fc072407d8fee407c137904280f30264071405783fe130a006c00d0fca029c3a885fd2321003600680a70ea2015c03c8755287e056c091815f024a102c1e080f501a60c5426f823300f9015e03c80a709be00340ad815f02ba048ca1f92c30c7618d402b8515242a237c04987e70929024e13e82d080af01e43aa800d014e137c3a8863f02b604941d7836908ae057c091943f258618d428785a50b12015c6bd80ce80af006402d8057030e0f2416885bc80f3003426f80a70c7e1d440ad80790a2a115c08e812502be0ebc31a86d10d4e1ac43da935d0492158441a85cf00fe13e203cc4df001a029c0ad84570c7e18ec31a87510a1e0ebc36895b70d621b8c9ae88730492149421185ce801b029c26f863f001a1f9428c87510d821fcc31a863b0d3e050c46f82e2801b01e431d823d001a056c28c93170392103c08385c30b7901e6148800d075e4e84228843d107e056c93b851909fa4dac09b958f09e214742b884df0d66029c1c087512b6e1a9c31d87cf0f6a19b49ff81c92476190c0fe807908e212440ed845907ae0fdc38785c30506024c17a80e101be02941d08e7885eb0c1c210887110d20bd4526855914e10c1e54d8a51152629b454784a92601024e04986fd061213bc2e088cd112a128c17b8bc08127024c18392530c2d0c1e54d86eb15310a0e36586da80f301e4429400d860e029c26f863b02b60ebc09b85190a3a1b44adb86350de20a0c2078409035a06e42c69217001a14da141c23d020e485c90a88df0506515a183c15b075e04dc28c84df014e1a9c3da83070a0a1c3e98b927f0d174c8c205450589be029c389815a860f1d4405384df0a32056c1d786a70c761b443a59337242a1ac418382d705a2092c28280b108d50c1e26f80a70da214643a8815b075e1a9c3a59337242a1ac431d835f2b1e05143598381244e20b401582d52696115c13d81210e1e06dc1108497060e0b2441e8297226e43548db8fc4860f0c1c345474b89be029c389c6d1026e1bc622b935d0ae60dfa353c63b0c6a1b4436087f30d3e237c0a186b08aa344dc86a83411f8911c60238471092112fe77c82612139114e85d806b1ec10ca601c8e6c83b7076c16a413da74204f2012c025184a130425f40cf819e114a11fc23f0651029e05380b50c710ac60d28128814f029c3538830820f118c04b8a5a814f1a9c22b86b70c6a183405a83b50ea20ebc09b82b10d6e1aec31a860d0aa2041c05346bd8fd22e0a2a8c60d0486552c2a8881f05591546121881f0cb215441b885dc8d4f137c05a950a8cfb28a455c45cda22e0cfc86342c98de22a120a5c5a90b5a16bc62240b58ea21734161871502960b2430680b50cfa1a9c3da878e8d4f0bec31b85dd08ae37b4347837311be34f2159c2b30a99052e05a860d0d0e088a05ac74b0c6e121422a86bd0e2a173416482fb02961d4431b86a70cfa183438a85cd058624143c786f90e2614543da92170bba0ba40f880b48e971af430687150b9a0b2428547258e724a7a37ecef501b63d922e6c68d0b9a1a1c94f86f90ea21bf238ac6870045173634385cc8e1b)) (q (ReplayFast.packedGroup 6 0x489c015882d25863a247eb8f0d01b6012e2838090805f20b4961802f1d123c3406d804a809b18441148739017d012e961802f1d12012c1308f8c809718449619227001e00bc4168f0d00963f3c0268f9d23563f5c69591c528a606ac988838706be3ebc12586c301e63f747f580f7028e3fa407c84ad10ee03b418d83df062d051e33a86d509c61b74021873b0676499c92f8323085e0b2207bc87308aa1592079d2c3005e01347ce91ab0c22489c00791c52622092ca29804b1f5e3a244168f0d1f9e06647f78fd7052200ac21e804f01e603dc7f0806d0ad60a8c4058607044e010c36a8fe881ef489c0079453105a4b0ca3b858f0ab103ce26993c2809b20b402591ab04da0b52025c82d258600bc7868fd71d1246ac1489227001e576c7ce80db1c2a0b6416d93111f1900be913802b001e46ac41692c3005e03cc189804d0dca051c02595db033e3bac07b814506821b1c8e4953f10ee1c8c0768389076103de07b8eea833f0d040788291029a2f9c8db881d06be21f48e293b9048e114c06d819e8097012c17141478682051c131404d905a089402682f4817f4a7c23088f508110136913800f0e724b0c0159419005e03cc41682e30c260c4c0c491ab0c2208a416a804d238a0e1c9889267049602fc13d86b30daa116c20491c30d7e04848a681b7010211d489a42e3a5323b92026c14d048e064c06d9095226a0134062422581e60c4c9619419244e003c41695db05c63dbc39c82250f121dfc1da829900e64c5c96b93110d620e1436842e3abb603cc18991ab0522489c007819505c63bf48b690c301b6109498882d91c290b8eaed92c32832489c0078739044a1e443c4877f076a0a6498b92d72622427c1308efa844b1ce4aed86112586506411487050e4a387436a822108ae0b8c29e868e84431afc35c87fc81e700bc913802b105a18441108367096a3b048728f3b0bc21ce40ca95db21f2428c3c8822500d61c1428686c321e203cc45690e908aa43b428392e686cf4b0ca0c92270026003c8d5882d0c2209741b3844b084a3bf2225d47308021e92212c26121410d9e309823305eb45740c98f6e8467081436b87a525de51cc3c3877d018617dc14c4221a44e004c007882d04420f5c0c985e11cf209741234221805e489c009800f105a0d9caed823305ea06541108e7886cf178477291351eb2161412e814d212a036ca314233805e20b4aed82f5044208cc77d42f59d82439479d90a3029a181c06d8633236643b4027845521d108ceaed802f23560a449138013001e20b412e82211dd639e475b872b239218cc43b8ef3232e212c23c8eee8443489c007801304ba576c8d58291105a053412380db046601ac110424784c23c9a110c14d033e101c1108f26846742ec83f82218c0e518a0cfc4070c0e0a8a017d2270026003c01790f504ba12fa017c82d1ed6064c8aa8ef90c22036c0ca917703124b0c1c08313005e45e43c887390e0a1c9436983230442044c0cf8a49247608ca0cfc323033e13ec48488f70e5a2a62110ca8722062a12017cf6b031e06540c98e571cb245a44a58341005d062e027844a828f181c6c0404b829a0882017c4250d8e00bc07891c9290221dc43e814701da23a417a941d0de61f44025412d807a109436380f108e210dca408dad0eca1d7c43b887d03fe062c07688e90b6e0bd4a0e812d26661c2c430886310be215c0ee88dd06ce019c322824688970c24031404b82de501c98d8d6f1216112c02581dc8c27184c0cb81931ed9184e7ac819522b1178686e81931e7516ee36392b88b4f192c1ae4449889212522c2c6010c0e44d22adc4cb2785136e3b4860110b9028e23885db014511c630086f311de10da215c0dd005a202440a8063000e47b21fac6b50b750d7635a930286b70d741ad838126ed0fce20d872103dd0f9e3d091ee87130d7c2db41758e8e05d2113c42b044d000e3038002850b180c8f2423f8b1a0a12102c7c3047d015e1028056849f09542f6822b0bc2156c1274211842216e45ea807309b504e602081388633107439e413f804204fa167c2b90e4d092e116824a84071bfcaae40a986460b5c05482ce840307fc1008203147d02a605492f908e102a618c80a88653169c2c28f4b03263efa18cc3190f0a1dec3098659045a1a346bf837d0a4a1ba40fc43198c264be4a4943118712194a15ed3970c624f0a021ce8b04ce3e1c308804329823c3a021c0431d1609ac7e182671f0e09847c784b705b21844933873b0c4e025c7ec82bd1fe2180c69880db054638540368f9f1fc64974170878a857b094433b8f8684a314ec98640439d1618a435986731fe2025c0218f0f1d1600b406d8fd9057a3e7c130826b1f1e3f0c31395db1fa2010c78786731fe2180c74580db005a025c3598329288a0a8c43b888110f6176c00580ed102a21248eb80910ce20fe41f383f306320c4425a82d906d2094215ec60307e9010e33b8f87008619cc7f88e8b0d6618447ec82bd231d19de1338e8a8ce73a2c13582f31f850af63018291006651143258f9f057a18a61338f868c3b076400b44d388f21e7a198c33109690aa626982a88c2f07c41bd87988c1719e46354227844e50a22f4c48708ad172e0de879c897b499c47a84bc8b83047418a43a1a6920e840bb45bd8f4601cc5708a6f0a8a29da1dcc3b91761) (q (ReplayFast.packedGroup 6 0x11fc20882f70eba18343a182af003a18d435d81e50a490c4e17885af0b5a105c66c84551936380c0278443110e224423d8c811c0d0c0e2d785ad111e46643fa8877297e110a17bc5ab0b5256bc21842f585e203dc17885af0b5616a405a84d708aa13ac862814b0ec23132178c2e3058a16ac2d484890906122c1f783a7082e104446188932332231c43b857b2392353c3b580af07b218541b242c5812e12244be82c50b5e16ac24184b3171632c424592fa85c70b8c734838d0b5e16a404b84e109ba132c05a8b8c85c70e3422a8e2f197216bc2d6804f0886220c43b859b1c3d0b262d785ad19ed0af612286ab004d043e3928789021d0ab697581c485475084169408b94a2022c53e402380460b5a14cc4e127890a2e35e8a5c84671e341198043067a12d2119c33f0ee501be0378232844301bc110428780de0e8203dc06f00f50a0e037840884af01bc12b427380de0c0a098c06f0261098e03784a281cb01bc07241c980de0722052c06f0149097e0378780827301bc09c41e780de079a12ec06f0f91093603782ac849701bc3e0424780de1f6a121c06f0f3508ee03783e4845b01bc38e422780de1822112c06f09890806037878a83ff01bc3fe408f80de023a0fbc06f050d07d603785d882c301bc0b0405b80de016a0f9c06f064d07be037855483db01bc29941e580de138a0ecc06f06f9072e03782f0838f01bc0ec417780de05da0b5c06f02d503d603780f481d301bc07440c380de030a05dc06f0175070e03787e50e9a0df20e0d3b309fa56c20d5c06f06461d448f881ef0789067e03782e1094d0546037822d02a1065e03788b109c505e61a5804282b70c241858a6906462eaa0a7c14f1fc9051e135825f1cf9046619c833b00850456037861c821f01bc14c877f0e49007e008801f0475042692e82bd0515041e10186ff0e9a1d240d341058f22103c13b8d6881470d4c3b480a281f30ae48c940f19f8a3a0c1338f790c22025c01980f11f9e180c6888d15004223e443b888110f603b4404881523ae03e478180db0ad60144048944b283e0984003806900ce3f247ca8f8b07a6198c313826b03fe14947d986c30cea489c00791c528a606ac1af8fa306360c5c7e6814910024ab440b81dd10a2218c1ad83bd0c8e246207cc267105a3de207bc0e7016903c60788fb304d63a0a079c0971c7503c60538e830646008c98682671ef103ae13b83cd03d613e2069c6ef02b503261008be10cf902a6054842081170f7c546406f8192022c075806f17e6034c0fb80f10841034e0fb8421083a1064a0d942b03ee106420e849109be034c2028179021e0f841f68bd906862ef2069c4192c020482037c0d300dd03ae04b841d01e63674410832301d607dc2c68707090e341413781971b5503ce20e8c8503ee2962067c71505ad022e2c680c9103e10640f281ed083a025c16d80f301162d545ab83db07ba09bc0e38b5e811703cc037858d019e032440f82db011603dc6958cf51bc903de20c81e503da0b2c0e1868d024103ce03780cf019210746fe856d059607dc343890481e3022c5dc8dd0819f1634037808b0cce09b4064881f0836107416d80cf010e07040788d131ba236e41b08333175d03c640f82db083210740788d0d1b6a0ce41dc40f1903e106c20e841f19ea2eec1b08d08819f032416a856c819301bc04580c903ee03ec06740d381162ee46cc40cf883a2412064c81f048610741638108817f50bc608408b83e6079420d92c32829013631384a48097530416a402f827a15ca004d227001e004c0048eeb005e439412e83f6805f0024017916d105a46ac775804b244e00acaed80bf001e067c8b4402f905a00247b091ab05223bac02580db244e00ac01795db08a6022c408881d017e004c22590e501e21ce41da81450229012e41680091ec211cc77580bf005e489c00991ab2586184489a804b0396032439c804d01b603cc8728339149e101c1919266819345ac89a916d0f3a033c3b58b34809b20b416a91aa8097002489a882d08e602fc017922700264b0c308804b04660134872833906461ce47b08eeb01b603e4527404b801220b47b08eeb017e00bc8d58291244e003c8b680db04c242648e2945306be43942db87531099002641680091cf200bc8d58291244e00ac007804b2bb63adc0358cc726ce202c2e9919704e60b64988872a80970024416802f25863b940258efd020a03dc08380d30192293c1848b2e81930c8c0648b3305f22c9a069c119149e0c8c0698b3282330bdc1868b2723622cca083c1f510722a0c8d8828281ef02fc01792270056003c8e2945306be16ec760404b905a46ac16a80091dca39e465980bf005e0a44913802b00264b0c308873901e63b0407883390232206c433804b01ee03e633f81c50769012e39c92c30c22499c026804a81ef32cc1918a4f01be0c2477983fd0eba0882079c23328e61e940e582770796093434c404b966e4d243584009a44e03cc02580bf005e46ac148802b01b6002425f40f3809620b4123404b817e00bc913800f105a4b0c31391c528a64c441af804b1ed63cec0a685b501e204cc7b785d50e7247ec66086a506723d64aed82e9262e0ed2004c14d01e6018c0038009020e022a079c807100a2074407889d0229012e8d59227005600bc06d8291009502fe01791ab0522) (ReplayFast.packedGroup 6 0x5a0f2c6ff0e061b5c117836d0186152496d41dd880251d427341d385b2073c2cb401d803a10140e98b0b002d074e00e86ff025b048c156411b82ba046a000c00102590556000815482fb00040ee4157800220ca0a5c00111b9033600088da81871e243bf80c2815f194c2b740778e9a4e3a00ec405015e5704202829909520a642028077003a100c0df814b29c2055c52c849325aa033410c415785d229620a5c1bf0c9d04c60139325035101de04b807681df07d412a40778262101414c950b012a2964077840307ae1d442ce814b0c7e542c25486cf09721d4403b81570ae217f43ca4157a4a6054e1848a628263101414c84a9012a542c07784030ea216745c18a5d026248540f681f304be1b3c25c81530c9a10a20a9c20f00ee2e1c4328b7f0a7a4f6a098c4050532542c8d58a5b012a296407784030ea2052c09881530a6e168c9324153880a03bc14c950b012a296c25491ab14b204c43a8824902a601dc11983710bfa030a0a9c64d045904c60ab823302620eba0a5c25f055103be20295c1015f0a64341950a803b06ec2e54005a25a40dc19f90ce80030004002845506ad00060008e27000b001400e94c301de02bc22a83d8815f03bc0578455082502be057814b029a05f2077c001193e00041b180af029600f400285ad0b5205342a788b3116e466443e843b0c0638ac16280ef1b4a230c711414b882e326c0a580af029a16b42d495f1112502be0a980011a3a1154057415382a6099c000841308aa327a0bec5ad0b5222d46a7415382a64b0c1ec415380024b0c22a8d548003054c000814b111e1fd414a4001800a054c23e817d0002220c43b81d3110e22442d785ab18f6174c22e41d3a90638f2000c00502a611f42d785ab0b5a0b242218441000e00042e8843b10ee466422f8ca282a705f40a983ba82fb00142d785ab0b5a12242418417074e05f42e985d108ba4654220417d8b5e16ac2d68c7b0606110c003845e82a7105c209860323d60b220a5c005091211f40a98e1881df11f4002c2f50b5616a42d782730b12025c00284e101dd00160be814b01de16bc2d484cb05362e3405a800482fb199c249846703a60abc28b400583a6001469681951cc1052e0f2817d0b5616a42d78c4d0296074c077847909fa145a0bec5ab0b5216bc626817d029616442a141d385420bd40e980ef003a16b42d485130a22159c2b487bb03d24ecc0a584d1099e2a9462f830f18590a862d585a905ea16bc139c1e51899074e07784cb01de0a8400e851105e213748e185af0b5616a46068c4d14064fec1f18c1905c609cc2d485af01de0a8400e851105e213742d58c4d27f630641f18a03238630342278183078a074a0e0c3370f660702178c2f105eb137407742f18b5616b42d4814b08ce315a171c01d0b5e16a4380870303a72fdc62981d318a90a8623c80ee83cb132c077c01d05c602bc28982e3015e079400e85ab0b5a16a498483bb05420d9430a851107b20e646a78877114e13d427b8d630d8603bc1f89187230251cc47091c327f6315a150d309077610440f282e3015e001401c801d0b5616a40cc857d1192231c40a887d0542353c1f7948b07b10b8e00e82e30732143400281e5007216ac2d48411032a15f4463946e85c700140f28db11152221444888c510fa10dc1dd85ab0b5232041d3847f252610420e0c7b10381079620b84cb05c6105c2d785a903ca2a8426f8c51061e308a0f2c1e50b520b8c2d78d1900e62c0464d814d1c1d0b8e26e8416853716bc2d484dd09962d2214ac2c91935079664d801d04ce4afc6a8400599b2001466e829b052a33940f28cbd079e00742d785ab0b5a0b8c6618d4f10ee46644538d6309ea13dc66685db001651d40e6846527f6470c66f84ab18850016178888310ee222444281e5197a00742d585ad0a22339427a84f70baa001421d42f1859231da171c1e5258632f214dc1e5197a144c00e429583ca32f4288801c83cb33a41e7845518ee33742d685a9029a316416441539a66381a00ec2f5003a054c14a401d85ea0bc40f2801d05360b8a14ac2f505e2079400e82e3052a0a6e66c8e191c26210423e8e06852b0a6c17a82f1003a0a5473083131a524b0c6b2803f05ed0c4e00e82f51cc20bc401e82f785ee0c4a14ac01d196a0b8c303829485370b8c30382f503ca00746788ced052b0a6caf9415382a600cc17882e3062e0bdc14a831388fa38e214ac6070529054e00e82e31cb20c4c0a98de70012099c6b5431785c6181c0f2801d19e233b414ac2952be50c4e2d685a9116a4ee217bd4871a650bd617881e5003a0b8c243847919e2336466f8d33112646644428877239232f4afb95fc85e3105c17882e3003a0eec30081e5079e0bdc1ec803f05ea10ea17bc1e5079e0bc4171801d07764b0c05791c905eb21dc8cc8d3309020e9a178c2e3003a0eec20884172be6231c43e8d4f23920f6496180ae83cb007417181e507760bc4208876705ee105a178c1e505c600741dd83570c02105c01c843b10fa22dc17882f507b10bc620b80390c0210ec440884305e20e64465850f015d0bd62d685a90a9e4b0c209814d015d0bc620b80391cb90abe27e814a83cb16bc2d585a909ba132cad48c4c803b0b8c17882f5062600742d785a909ba132c04b8b8c803b181c1e78039111a36841d383990cae))))) (q (q (q (ReplayFast.packedGroup 6 0x3c02a8041008a0b4c1c3827705ae0414009948d06e6072c0fc87e30f8e06940d8831882ab011417d414f84a6155c07d8377218a241209dc2d30be609ec284825301f6258c47a412f866a3c4a082c105024a0eb2082c045001e1a2207ec7bb078609741bd40378c6a074201ac2b7006e3c6401a8f7a81ef0bb4350935c81a74244069814080f719a409285cf023a01ea079c5ed0bca094c0bf40ed83c657a2071c04502cd023695f8166810707343d240799fca053c0ac4057811a0912027c21101962d02019c347068a010a016ced10d0200b4019925b225100ce34091130066025c0168603087621ec8eb801724160b1c85791050c960c1c1ae9127090e4482016c4af012e00b4894804f01ee005a027c02d225203cc00b402d802e199c7a4802d0f7e013c88d911300ae42bc22a82612242422435a8297092e041202bc6031051013e33380e3215e0aec88280ed03e6013c3df86671e9200b46ef91130106180c24d88f926060194034806d00ce051443b88810bae190c88f807911062054222844708f2024424b812f0556015c0c9815481db038c85782bb0f7e199c1148f4904e21acc35a91212226020c30188f900da0fa41858881223e01e49338627102a11e414384dd0122449c38481891025038e3df8f4900d6020e7a481db222501e604392a880e308ac03c8a82808f19d403880470c22020a023c05900aa189c12a813b26220214071822b03c207c402c80550c4e095409d8079008e2a0a071c29d08d501c6313805904aa015409d822b03c207c403c804700e1021633a80fb008e07c40f080850082038c5414085845603f402c80290cea189c12a83732622005c13c80850c1a18449c44085a622005c2f786a90f6a08ac3138255010a12f205ac05127ce036c799833f1e2901461048e92808f189c02c825506e64c4433a81f100a2011c30891ab016a109c25d82bb05d24b5c1f540b583e2011c3088059262219d40e0808381f6499a023c67500a201f4313822f00b209541b9813b262207c480b82330672183c0e08055008e40aa028c62718ea08bc02c825506e604ec1af93110cea07c40f0812b258601540e28e9305223d6c44b80e31e2a02d4174826d0586001681c80db005a40ec80b86c7065e350c816843710ee220443d80ed114e20548eb8091289601442b5831b00ce020c00281750a1e358c8194083832224643238082816b02d424e4047a4ce4b5c23582c1008d070630781c0845f189c02c825506e619d40e282670411071602c93110cea07c4313860f01f619040e0c19f0df206ce0e982e8831b06940d880ba807b00fc427403b807a00ec74b417d857609020b7c5810381056e1aa8eac82a70b5c02a4147869e0d44021411b86960cc208ac32b05790426119877080f701ec41a40dd81660b4a041c16f02fa218c1de407d9f6a020c06e8fc100fa12147dd40dd810601f47dd80dd090e3c0206ec039010601f47dd8e81002e0a449158881102a036c23c944b1f71020e03e8fbb0106138405a805481073ed47e0860301063c0401c809701ba01f47dd84e109be10ec44088150c223a040a3926701b6507c4828f93033e1472079c4e10169020e7df8fb501e63f0402a807d1f760a4423e8fb90c9203741638fb30eda0e448e9407d9f6a015403e8fc10972037416580f680fb1ad474080831f2601f4780826724163dda079ce8124b608ba041c08301bb08bc74040839d02025c01980830b4e3f02041c07d24b63c0203ece8101ba00e404384b904ce3ddc03e8fb701e63e4c0418fc1052e098424b8f89020b159443940f381e60b6416d935d1f1101f674082671eee01f47e081051d02099c7bb80f304c20b6425b8f88820b3e4c041c2bf00a901f6740804f012e037401c80870972199c301922b06ba126c24a82a710ee21ec2eb85711106475c5f194890ce1015602a818d0736025403e81150cc2020c18294e281074aa402a407d80aa141400b4055aa16137c02a405d8e424e7a02ad50b0736025c02a863904be1b3c36884a90fda18ec03e828b02a60c245348a67074a020c02e826f0b42041451b87af14b504160918b768107025c1d285450a96297c51b939f247e14e49d984f114c2179c196826e80fb542c12f86cf14b218e41cd84d509664b54041863b0212005cadb93930d3a0c7c04a830100fa003436a89130a2d01f606a807d001a144c08283b524760f4203ec2470f71017604b825702b50156a858a5900aa13bc6f1405584d60ed413591ab00aa542c27786d1012a296418082730a820174907853d0d9e12a41cd809714b601f408d8511081e06ca03ec1c5081e01f2139c26b235609cc02a950b09de1b3c3f684a9012a2964180839b012e285c22b927f2512483c02e868f081e4e4c1408a5b0b9e01f2139c58720cd09ae8d582b284bf13bca854257a672054a117c26704d63dda0a3c1471d0209847c4422d807200cc01f8e6e82f71b1c1a0953e82f308b40bc817a845b3a4ca788e7a83cb079473d82591cf905b603987510cda18940b6421b812e128210cd2bb0c1e1f9412b87b683e71efc7a49129224e0b3c882403180623a12056c0ad008d072e0e5850882f30d240bc41ed8436186a0f4c4ed28b9079613382611ee1022e1eb81dd178a0c34185808a83bb542c482827705a1045e8ec8116839b1e440e681e503ba) (ReplayFast.packedGroup 6 0x1b601c873911e90196291803a808f00dc30787390072499c29540398e7200e40418080807300ec39c83af026e01cc3a8860f0072011c11092bb1c3a1cc40bf8065055a1ce401d860f075e04dc01c804704424aec39880730ea238740bf8065081e102c91d923d04ee050a032c123023a049422b840f261e03da023c03b0e7201cc3a886fb09be086201bc739008e019403692330f2200da036c0470c1e00ec39c83af026e504c009806500de4b0c98b800f235601cc3a885f301e6020435294c680cb183c9618739166e011c1d7803b00ca0fcc0b640658e72183c02392c3166e00ec91d9413002601cc3a894cb038605549704047a58600ec98b87390c1e01cc93381f90d22241201dc739076900e639c8080802b00ec7bd400b80163b3402a82910a763b5476380150c0639c401c866b0d6a4dbc14b930300ca125c3c9400b80aa0a4464686e51d8e00547388039005a002c2b8848508f23b54765806d0c92115421b91d326063b2443b88810fa646644538815288657b424f87410a26143403e8ecf071e14843d392410d920702005c055001614ec76a400b802a199c0058492802b011c23e8ecb09123b543248ec70c1e025c02a80b101f6489c749803f1a9e4c0c43b850b05f2465c42580151d5d011e0238ecd1d8e3b2c04b80550a763b5432486b5050a239443f93031a9e0e449618e92808f015405580b101f61d4402392271d25011e307823104ea142c31380470e6e1ccc22b81430476067c32a820a801739c476386030c1e199c23c8095279621dc453800b0c4e497436a86d71d9e3ae46b185530891002e76386031ce211e476993cb10fa231c43b8883012a025c3338ea301724d9c0058455089200b4764855310d61ffc2be8ecf0a8e1444099807c817339c40cc81951d8a01f40be82fa812b11f473880fb0072180c3338eaf012a02fc75140958c1e08ac31380470212149436b80950da602e204ac60f0f860254169837b0fad0426307865f0cb602e60b581930a1501de03b80b900e618ec48240b9aac6012203bd409039e012411585e50bc61cfc1d78371044a0ed4124860d0c4e042405c80768213115424a82c101620ba435081e303f64c5a03bc51d034e01dc2e74049839618342f28109291a012424c804c8093072c2f281cf021252340d486110c1a17fc313840503a20bbc26480050206158409481450a1e538417485ef0582012402880b52365074608480050c7610140e8810303da04a20e8c1a9005a1794084863b0456178c39f84050a7a07440f481ed80e62a0a0f4d50d09b2165443a41d1950601cc10e84d8821307b431381e904aa042431d822b0bca178c39f81a9039e072c308860d05a60b840f98043239e2a0c039821d03a107ce90a8375044a146a0f6c63b039618440558a8300864854a7a41e98c22042412481cb00360c94021863b03b74be45414109835218ec2f281cb0c224c4400d832b0211074626c802c839b10a42ee41a9839618f42f281a90eaa0caa0d4c1a9039a1ecc3dd92f0839f1834ade41cd8bca178c115837b264a011c39f80268397183420095bc83931c5c92541af905e21a49f8937d2601052635487e10d5a060a082c1050c6e029c1e440eb8e221b8a062c00f00320924274408185e6137c36880810292050c00687a50d6100de0409227096e20b4008801309be015417982d50c7e0c8c3a886d1076a0ebc35880c5006e09f427940c58be60c7c1474081801a0154343805502921e9407586a5060218fc14886b303fe1afc0d78009244e48cc41683af076a003c0159591028a49fc0408121092e06dc0e491311eaa3b7c30188470189072614b84c71ea23b6421588a4835f0c8c3a880550d4a18fc18082d723ce0b4413d8037075e0ed49db85cf24761bb40d1c0b10bdd052602a868506461d440a440a7814e065e97c805482ab11b41e2413f89ba2382021c23300860d2c0aa4033806612ea061c2d9039e17d40614139a46a1b7c0f6411f8b124dfa04ec1230139027e073826280af015c0134041816606bc0d181bb0042027c08f81f504721ce40de81390a2a010439a84df08aa050431b863d0e7611f409f84cb03d2216c0cb413f837600840d18123010a538c39f8215027d04e60dd802108ae027c09c41c585a206ec16941c191da052a0d2c7570db10676007840c806700cc2134031807e00c20c9c61124cd03960f580e48237046c2e641918c1e0a0a0bac3810729059631e878e82b319a43d640e583be03920aac335069a3dd2021c043096a0ccc119414f83c207c4125412f8eea046c0978f228293137c3f281650d821bec1d9413b8bd60014188411583a655b2042c65d0cc2071a00ac6f902a1001602a80050e2a0054008800f023e0212073c36f05be02ea042c11500aa010402282d305ae001404280110f8e0f1c31f890501ce135c0e44115810a0054082c19d0b3e080a042c005024a0ed2038c1f10e3d001602a853b000a01142614005801e0044020804500aa0414009813b029e03ec0aa82d305be00140f090c5026e0214038839d0181001600780110082011402a8105002604ec0a780fb02aa056416b837b0d561ecc3dd8359000a06c48c887c6800b041407d815906f61c6c02a8041008a0b4c16f827704da0d7c04b8013001e56840b48071018204540288775219a099c0a4800482b3)) (q (ReplayFast.packedGroup 6 0xe41ff80590c5a1be40e14059803600e4029d2c32a6100e631f801b244e003c8e28717018a015415d92d500261844961882d0a7600e49fb80590352102c0e4817f063e06cc08a817b01b2069406081b5015e146405f807909e2009409380df06160e8c1968052815f11549d0861e80b3006c062805505761f8c0d3401b80aa14ec00d819f05a602cc01cc63f0c1e189c3998039018a102c0bf814901e5006e02a853b00b20b4c06e8005014202bc00d87e1106902be31380af238a02540e040dd80aa14ec02c82d301de028406e40ef80aa189c02c87e30092052c0e686a902c9037631f80550c4e14ec062817100b2037402182d308160f0407781e30fc20ba2077c04301de02c418e40dd81ba015202cc05504f605ec062805505820b7c170827b04f218fc0b886270a7617940be87c700b2235c0214059800a06340d8805902c1031631f80550a7605c40cb81ab23ce0b440cf86cd053e3d6c3518711000a031432941978c7e05c402a853b105a4b0c16a8277033e065c01941c98c6e070c2f987110c2e0ba43da81648387074c0d985dd03831c5c30b41a7891e1f840e682e68243069c046830b0241069e184830d185d019602a815704ee09fc03282fb0426065e9138013176901960b8805501820bec10982bb00ca00ca057c2e505d2093c3e180ae81e30284014403d824a1702018c20d01e1005601e80310029063e0d3818f280103de2e28456810b03dc0ed403f807e021201cc03f007101e60cb8078829300fc0a44105807e041202fc03f00bd034e01f80d2809f065c02741b7832e533a045c197011506ae0cb81dc813b00fc04e40c9832e03220d4c19705f9069e0cb84fe832300fc0c841a1807e2092012c1970049059601f81648337065c3ea4199807e09320cac03f0789063e0cb8708830700fc1134127832e049a0c0c03f030105fe01f8304811f00fc047417d807e07da0bdc03f0e7d05de01f87448197065c0654175832e2aca060c197018105c60cb8a8282d7065c60f4159807e060a0abc197120905560cb8a3a82a700fc2e74151807e11ba0a5c03f0a5d050601f8528827b065c10f4029807e00a2099c19714b904c60cb8a8c8257065c5474121832e2a9a08cc197152d045e0cb8a88821f065c5284109832e295a078c19714a902360cb8a9080db065c54a4069832e2a62033c1971535014e0cb8aac809b065c549403f832e1d4201ac17126024c840cd402f8c221902010c03f0ece01fa001c035005e000c76c845500423a5401b8ee7012e363c19f8ebb08fa04f4243825a806b00840848e94805f000c01084e108420152010c00309be008439192c301e23b640018455006a3b9c0bd802f1d7500d641691ab006e02340368ec4804320b47398ed9244e004c96191ab0c22000c22a92670c8207e476d8ea50a7618640298ee5086e21dc44184470a3e47dc01b808d004e3b12001c00300423b92001c0550cce043c74a861100063aec649804d070200dc41692c31dce00d473980f10c023b641368000809b000c762804d0da218fc098404d821e3a540018ec50b62064c0268723021e3a5430892c3006a067c07880031d763b9c0bd8ed8809b07240264003821e3a5496180030043043c1288e948007043c74a86111dbe00847728ed90a4e000c36b80970d6a4c0c22b86430c4a1492001ced90a4e045c08c84811db2149c77380f11dca3b7c8e4811908b2220440a81170ae2043c74a86111926008473981b7012e1ad4a54936901224c0c758806900ce063c32186470256055c46088f100063b84370856511be04842fc86252b9504ae7728ee701e23b7c76c91c910f6475c08b852710ee046404b86b50ce21d9498186470c8a190c73981b726d201a422c88a70ae2043c74a8611192604ac0908ee1281e46fc298855d1176052a090c6e1021a237c93091f682333b9476f8ed903423b7208bced91dca3b7c771810f1d2a149c915887b23ae125404b86b5043616cc77385bf1d61043e76f8ed9007e043c77282651d8a00dc77381171dc653fc43d91d70435045e08b810f0462054a08bced91dbe043c772848109ca3b72087c0a70213099476240f78b3e137c27783230ea217f431a86d1035501fe08b922a80eb01d403f82d2807700ec1c983a5180d033638580cc81e705ac1ac40ed8176063416e837e81ab17b43139468817f05ac3ec40b98816048407840858e76021411340ab8f8e103a03cc07902ce0302006c00d01f502560028652801b00dc00640838a760152000c341000102062e380ed0b9101ce5f58627093a01dc0bb404b8aa20464039403580960b42015c02b244e00d2039c4b506a63e92037c0412a1901b629d8733006e0b540a886d702ea067c0264065806e002c016814d00f9011e06a84228077303c1c58c2680731bdc0e98176806f01bc2cf8047246e1ce401b801d257500de01b8047247600ea01bc0650c1e1ce401c8705006e043c01d80731006011c30787390072029c9a4808325c21234a658455273d00de01d860f0e721c1403280470072499c01b80730ea2029c040934905a2479c04a92e10a2e02c4246845502824c5c90b8691249e01b4a11409580721ce4307808388fa088a040c039021d019601c8037014e043c0a940478076049408e85110c1e1ce401c9267008e01940fc85a502b216f2037c0390e49) (ReplayFast.packedGroup 6 0x277c09580e10fa616e445e88b910d223dc481802b01a61ca431586930d2a1b9c2ef8837116e21fc2c9854f08660184774409b81ce03840959307167a026c5be808309ba4e848e1845127fa140405880f081cf03843a080830fa61a5c02a8011061a039c434802b022e4e848e1845109ba4ca49fe85010f6a068a073d307021e038404180e589ba4c0422c8bd281c31664022830d00cd037e2ad801081bb0bbc08d83fa806700cc05140db9eb6028a007c74107f2003c922405387c6014a06cc2770095034e38583930e5d034625c805100a9033621e81728097012c16a40cb801248bc0084039814e0b4c0508005038a0b44021840b007200241d783b50492054a01cc2e705ca21643de81eb007100360068120805f0034017408b801a022a063c00d035503160068192818700340c740c1801a142a012c00d004902fe00685348177003411140b9801a079a05bc00d253d02be00681f8815b00344864047801a011a052c00d0181028e0068170813f003447a408f801a560a042c00d178901fe006922880f300349334077801a1fba03ac00d023101ce0068b4280e3003461f406b801a30e2032c00d1829018e0068c3480bf00344f7405b801a27ca02bc00d15f501260068c2e808b00346204043808a0b041668057008602c42cf800900220ebc02494e1106a047428e40498e06030c1b88320808720b402282c1010a015c006800900861e243bf81d906b1010e02484e7008501260068009000a047400885350092216202bc00d105a04141da850b00920bea025c82d05a10116041882d2b7a1c0c006804b006e142a01fc00d0e3100c6006803116860c240844031861a0c2c087402381c2000a010c0231eb5006e16c801080033b1c00080831da9000601f800125863a4c0108003056a006c6c7402180024b0c74980451da606dc757802100610116000866700ae3b2c02292c3037a002c74984351dae353c43b8881232e210c8fa8003036e3abc05b807f24721d741db840a808b015c7658649000239c428984371dae21ec8eb80f90089015e240803e808b0114001403f807e4b0c000404580ae000401f804505764672000c0010063002c76b400180b601f47638c8d0062000c02f8e7100ae09b415d80011d720a3411e403180fa3b1c0188e7100bf016c03e8ec700163b5c8e4887d10f623a48eb805f25a6000a02fc353012e136a02dc0971d263b1c6c7800b02f1015e7578ec71ce201ac32582a5086e19949b48877232e0bfc9de403f8cce0a24004801100aa0b4c13b8e931d8e002c76b943900fa03ec0fc8d8f291a00fa029d277032a2542024c60f009101063d8804080a314ec266400b806e002a027c60f00ed006600c819c8097020c0634047801205d2000c601000101063de80fc807f0de4028403d8e42034a018c2b9014500ae20a80cc8053032c1088031009d008e14f86a3000a0674329401b80160d4476b40138dd623ec48583e7248900460068156801f06bc48540098c7e055c02a801b014e002402b800f002209e400e873500260014020812305ae0eb407f81b10282194407380ec802718fc02b851d0036029c004800f0022004c0dc81ad013e006c004863f014e015c00780130e6a14740dc8055014e004413c80ad02ee0eb43a781a08027011c28c401180aa0714151851c801f015c0298009803600dc02a863f003600240078011014e090c35481a50815004600d863f0052147428c800f0022015401e84b9035200241eb8571014e0e0400982d302e2102c308863702f6237c3ef940b247603043b7818f024210b492994892562044c030810e8027003c004876300a9004600d873b007a00a4053863f00aa1244121855f00221abc96a81c7040209dc3ad4011814e11dc2b28011244e0b4a007c0292689002601e80290036029c31f805500460b5413d873b244e1844009800903fa0c040cc80a48013006c01e80550c7e008c913800f0c22029c0048029005605c416a827704f6066c05c80030a324854436804b029a180caac80c111020eac0b68637007e202412a87eb0526018c13080db1e49015e01b801a807b006c01b863f02e200a400d80a7007a1464416804782e206ac3f8403d8a3a029c02a809705820b1c05884870a3200f44a0818701120fd4a74403d8b86043442c40298036001408880a7070218fc02a803d00b2040c1d5815f02ba0c5405d85110a1e495c39d87352586022c03a85f100520bb4038862f08ae021c08384b9035218f404781d30a06011c305818f17ba494c5a14047831e0c2c1868bdd021d00a603a8029062a04d442c8277021622fa01ec01b014e015401b8735258600f4357939700e214542408046807b006c39a8037000a00f40ef81e103c6057c09e853f01ea17ac43a884501ed00f600d8735006e1cec02a8065075605746a5803d05da015c3f5866f0f7a016c0bd80eb0c4a0394105403d8036115c0ae92c30e6a00dc00280a700aa00f407480bb00ea145402f848700e301cc3e34065a58600dc00280a700aa0eb4a5081290bd607bc8e1887500e221142f482d280b30014480405785da18943378563030634f201cc10107a9006e02a801b0cde00e431081590fc200e631f803900360b9c17581f100ae019201cc0550036007c01c80d102a6036201cc01b02920baa00dc0550c4e031400d86110576))) (q (q (ReplayFast.packedGroup 5 0x29c067804b00de09dc9d1948d075602ba001c14704ce000a00bc0a3002200641188083002e479c02582770086008200cc03d0032302c01ac009015d006601e801906d60044022803d0032004402a802b86d20dac0808205006e020c002813b0d42216418a815f0f6a024c21f80ec803300f404181010462005c002802b0276010409b816900321a8446a809505c24e22015c03d010608c40df802b008600d2020c03d002e04ec09b813900820024109837526ba003c04f807701be02e2022c651031900f601e8037007a010e11882fb007f183c0048078807b00ec051803d0b86146201ec267046209640ad81e48077099c1328000806b17ec28a4031805a0534000402781060024961801d004e00ae0e28016803b007405b4027a586028c0918189010600240b1802b01b603740dd822d0876005c09788810522205401380b5012100ae96180af291a0efc06340298106035c0b384b908ae00a430880310056001417d800f25120bb405580a1007900c625c80290c221b7c06b802b272e1abc007868a8057050c17d4029897202ea012c623029e0352009c0bf0c220b4a006c0470a960292005c009001a02940058025001a011c015854b07520ed4016400d801a011a007c04f00f10036009800b001e028c1cf8035003a00a4018886500a60032018c00b00fe00d42cf8025001e020c02a830d0062010c026849308921164025860508021d1c098402b861a01b2009c00b0186004c1588030802700940b5800f0af2300c46980a3073e0fe40094025801e002c04b806b00be016c0388025025a01cc051839f0076011434d95470dd601942a2939d0056012201dc07101460e7c02a8025025a002c03f806b001e020c021803b005a059c91a85450222049402480730b3e0544031844904d24924042403b80aa010c04183af0f8a01c4051839f004a002c0358075041e003c22a886500ba0122015cb4d00c500960388075015a00ac02b400f801612e4012803f00e2034403980a300aa002c0358083023e018c2ba800f0076011201fc035098201a405180970266002c01284b90106047c028804d021e15d400780670077010c3e240358016030a015c0610075002e015808100c61664022807509ba4c1c21c8469019201cc0418057007e15dc9fe8bd300c2021c22c80350222002c3b740818b3200ac02280750b0604fc291807100ae1f440b78207009100ae01581d501c21f4c26e830d011a10e42c9846900d202040528155019900ee1da8000805700ac00884dd0b2614b410b402b808e00ac0b7830d009900ae28f8083260e03843a080e7167a15dc04d80e5180e1c2c391803b13c2) (ReplayFast.packedGroup 4 0x220402188090316002a006c00d0b26030a007c003105a0aec004853b0025000e003816700060292003c009000e0ed40af83af000a14ec00792c323ce0604054804b00420054011803d047d003e003800f001208e2007c009001e001c1da815f02ba0ebc002801f005600560d087c3008e0132007c007001e102c96180310071001e00480a30a76001c1da9317002a00dc23180c7160d001e1da9317000e005606286110195001e05183b5262e0514005803700360c2428c80070b8617ec0224007802a14ec0b18291030e54d44a0843b236621dc003919726d2540402482c10111013e00583a30149004606c801080430084008402b80560042009c013002100e601c8010809b01ec008401f803e0042001c0030afd012600184b0808f4edc008404585ca0042021c003205d0106001902c807b0b7c008403b800640e2018c2770021008e1248010802f00c403e4003810600ec02a80030462005c01b82670046028a00bc097000608c401e8037014608dc11a80110012099c12c8099017a19d4007809f030a10ec43d91d70082028405982c125aa099c05182370006002c205830b0eb211dc00b404185a60b7c0c687c6807b028c01b800304ce075a00cc3970015005ea2391e51d65000e00b8037002e028c00880190462000c02a80218202)) (q (ReplayFast.packedGroup 2 0x11242c5870c801f001c00180010066001c004853b006a00bc0088024801b183c060400b800e002c07192268017028c0008007013a14ec00c808b070500060078005244e00040278007001e00b4000802704260164006803f0a2900060518007001214ec0a280290032000401d80410a9a10d430188f908aa) (q (ReplayFast.packedGroup 1 0x40038009001a0014003853b2c0a1132001c53b0002012c051800b000e000c416800f0012006404f808f005e007405b8017005a188c2cc81910652) (ReplayFast.packedGroup 0 0x5500064b0c00180a30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29580 : (runProg 6 (evenMask 217) (s29580,get4 s29580 0) p29580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h68 h88 h90 h96 h100 h102 h106 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29580 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z7187,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4628,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1535,(R Z5583 u90 90),Z1535,Z1535⟩,⟨(R u49 Z2546 49),Z6532,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3641,Z7321,(R u65 Z238 65)⟩,⟨Z1063,(R Z4822 u90 90),Z1063,Z1063⟩,⟨(R u102 Z1959 102),(R Z5963 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2791 102),(R Z6736 u68 68),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7635,(R u65 Z440 65)⟩,⟨(R u24 (R u20 Z1193 20) 24),Z5032,(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨(R u106 Z2113 106),Z6106,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3005 106),Z6889,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z657 79),Z4254,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1394,(R Z5368 u96 96),Z1394,Z1394⟩,⟨(R u106 Z2375 106),(R Z6254 u98 98),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3212,Z7047,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,Z7221,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4700,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1629,(R Z5727 u96 96),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6568 u98 98),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u102 Z283 102),Z3691,Z7397,(R u102 Z283 102)⟩,⟨Z1084,Z4879,Z1084,Z1084⟩,⟨Z1990,(R Z5996 u68 68),Z1990,Z1990⟩,⟨(R u127 Z2837 127),(R Z6766 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z496,Z3990,(R Z7668 u108 108),Z496⟩,⟨Z1277,Z5084,Z1277,Z1277⟩,⟨Z2191,Z6140,Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6915,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z697,(R Z4326 u96 96),Z697,Z697⟩,⟨Z1410,Z5410,Z1410,Z1410⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6311 u98 98),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3232 63),Z7095,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z7240,(R u65 Z66 65)⟩,⟨(R Z915 u90 90),Z4745,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1786 u36 36),(R Z5751 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6628,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨(R u15 Z318 15),Z3741,Z7478,(R u15 Z318 15)⟩,⟨Z1110,Z4919,Z1110,Z1110⟩,⟨Z2050,Z6034,Z2050,Z2050⟩,⟨(R Z2909 u88 88),(R Z6816 u68 68),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z556 79),Z4060,Z7704,(R u79 Z556 79)⟩,⟨Z1298,(R Z5144 u96 96),Z1298,Z1298⟩,⟨(R Z2240 u108 108),Z6184,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6972 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z717,(R Z4420 u90 90),Z717,Z717⟩,⟨Z1479,(R Z5456 u96 96),Z1479,Z1479⟩,⟨Z2478,(R Z6412 u98 98),Z2478,Z2478⟩,⟨(R u127 Z3256 127),Z7116,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3593,Z7270,(R u20 Z158 20)⟩,⟨(R u24 (R u20 Z976 20) 24),Z4794,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R Z1894 u38 38),Z5859,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),Z6695,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3811,(R Z7588 u98 98),(R u24 Z372 24)⟩,⟨Z1168,Z4963,Z1168,Z1168⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6072,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u113 Z2958 113),(R Z6833 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z612 u68 68),Z4126,(R Z7735 u98 98),(R Z612 u68 68)⟩,⟨Z1343,(R Z5327 u90 90),Z1343,Z1343⟩,⟨Z2327,(R Z6216 u108 108),Z2327,Z2327⟩,⟨Z3184,(R Z6999 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z743 79),(R Z4523 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1507,Z5507,Z1507,Z1507⟩,⟨(R u113 Z2525 113),(R Z6474 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),Z7150,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z7193,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),Z4644,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5604 u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),(R Z6540 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z261,Z3647,(R Z7338 u108 108),Z261⟩,⟨Z1071,(R Z4827 u96 96),Z1071,Z1071⟩,⟨(R u102 Z1966 102),(R Z5972 u68 68),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u102 Z2796 102),(R Z6746 u68 68),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3876,Z7641,(R u65 Z449 65)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z5046,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2125,Z6118,Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z6895,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z671,Z4264,Z671,Z671⟩,⟨Z1398,(R Z5372 u96 96),Z1398,Z1398⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6270,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3216,Z7056,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,Z7226,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4714,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5731 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6584 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3701,(R Z7424 u98 98),(R u102 Z288 102)⟩,⟨(R u24 Z1088 24),Z4892,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2003,(R Z6007 u68 68),Z2003,Z2003⟩,⟨(R u127 Z2847 127),(R (R Z6774 u68 68) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4006 u96 96),(R Z7680 u108 108),(R Z506 u90 90)⟩,⟨(R Z1285 u90 90),(R Z5091 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2198,Z6155,Z2198,Z2198⟩,⟨(R Z3093 u52 52),Z6935,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z705,Z4354,Z705,Z705⟩,⟨(R u20 Z1414 20),Z5415,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6332 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),Z7100,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z88,Z3551,Z7244,Z88⟩,⟨Z960,Z4750,Z960,Z960⟩,⟨(R u100 Z1796 100),Z5826,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),Z6640,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3749,Z7569,(R u79 Z334 79)⟩,⟨Z1120,Z4939,Z1120,Z1120⟩,⟨(R (R Z2056 u36 36) u38 38),Z6040,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),(R Z6820 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z574,Z4076,Z7711,Z574⟩,⟨Z1302,Z5168,Z1302,Z1302⟩,⟨Z2252,Z6190,Z2252,Z2252⟩,⟨(R u127 Z3151 127),(R Z6977 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z721,Z4456,Z721,Z721⟩,⟨Z1490,(R Z5461 u96 96),Z1490,Z1490⟩,⟨(R Z2502 u108 108),Z6428,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3260 127),Z7120,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3613,Z7276,(R u1 Z199 1)⟩,⟨(R u20 Z984 20),Z4798,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u102 Z1900 102),Z5869,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,Z6711,Z2764,Z2764⟩⟩,⟨⟨(R Z403 u88 88),Z3823,Z7603,(R Z403 u88 88)⟩,⟨(R Z1179 u88 88),(R Z4973 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u100 Z2073 100),(R Z6083 u108 108),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2976,(R (R Z6844 u68 68) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4140,(R (R Z7761 u98 98) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1369,(R Z5337 u90 90),Z1369,Z1369⟩,⟨Z2343,Z6226,Z2343,Z2343⟩,⟨Z3195,Z7026,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),(R Z4536 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1511,(R (R Z5521 u90 90) u96 96),Z1511,Z1511⟩,⟨(R u113 Z2529 113),Z6488,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),Z7161,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,(R Z7197 u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z4678,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5638,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R (R Z6552 u98 98) u108 108),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R Z271 u38 38),Z3665,Z7346,(R Z271 u38 38)⟩,⟨Z1076,(R Z4853 u96 96),Z1076,Z1076⟩,⟨(R u102 (R Z1973 u98 98) 102),(R Z5984 u68 68),(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨Z2806,(R Z6751 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z459,Z3881,(R Z7646 u98 98),Z459⟩,⟨(R u24 Z1206 24),Z5053,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u106 Z2172 106),Z6125,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3045 127),Z6902,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z686,Z4290,Z686,Z686⟩,⟨(R u20 Z1402 20),Z5395,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u102 Z2383 102),Z6288,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3222,Z7069,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z7231,(R u1 Z38 1)⟩,⟨Z864,Z4728,Z864,Z864⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5741 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6600,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3719,Z7432,(R u102 Z292 102)⟩,⟨(R u24 Z1092 24),Z4899,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2025,(R Z6016 u68 68),Z2025,Z2025⟩,⟨Z2855,(R Z6782 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z531 15),Z4032,(R Z7690 u98 98),(R u15 Z531 15)⟩,⟨Z1290,(R Z5109 u90 90),Z1290,Z1290⟩,⟨Z2205,Z6166,Z2205,Z2205⟩,⟨(R Z3097 u52 52),Z6944,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z709,Z4364,Z709,Z709⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5419 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6347,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),Z7106,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R Z7251 u98 98),(R u1 Z100 1)⟩,⟨(R Z965 u84 84),(R Z4757 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u100 Z1800 100),Z5832,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2719 49),Z6668,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,Z7576,(R u79 Z343 79)⟩,⟨(R Z1124 u88 88),Z4947,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u102 Z2060 102),Z6056,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2940 113),(R (R Z6824 u68 68) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z583,Z4100,Z7721,Z583⟩,⟨Z1306,Z5187,Z1306,Z1306⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6195 u98 98),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6982 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4470 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1496,Z5495,Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6450,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),Z7127,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3618,(R Z7283 u108 108),(R u1 Z213 1)⟩,⟨Z1045,Z4808,Z1045,Z1045⟩,⟨(R u102 Z1907 102),Z5890,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2777 u38 38),(R Z6719 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,Z7621,(R u1 Z414 1)⟩,⟨(R u24 Z1184 24),(R Z4978 u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2083,Z6095,Z2083,Z2083⟩,⟨(R Z2989 u42 42),(R (R Z6864 u68 68) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4148 u96 96),Z7786,(R u15 Z622 15)⟩,⟨Z1376,Z5348,Z1376,Z1376⟩,⟨Z2348,Z6231,Z2348,Z2348⟩,⟨Z3199,Z7037,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z751 79),(R Z4542 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1515,(R (R Z5539 u90 90) u96 96),Z1515,Z1515⟩,⟨(R u113 Z2533 113),Z6497,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,Z7172,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z7216,(R u65 Z24 65)⟩,⟨(R u79 Z789 79),Z4688,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5683,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R Z6563 u98 98),Z2594,Z2594⟩⟩,⟨⟨Z276,Z3686,(R Z7360 u98 98),Z276⟩,⟨(R u24 Z1080 24),(R Z4857 u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1978,(R (R Z5990 u68 68) u98 98),Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R Z6757 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3886,Z7652,(R Z484 u42 42)⟩,⟨Z1260,Z5075,Z1260,Z1260⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6131 u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3056 127),(R Z6907 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z691,Z4306,Z691,Z691⟩,⟨Z1406,Z5406,Z1406,Z1406⟩,⟨(R u102 Z2388 102),Z6302,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3226,Z7076,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,Z7236,(R u1 Z42 1)⟩,⟨Z889,Z4736,Z889,Z889⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5747 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u116 Z2684 116),Z6615,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,(R Z7444 u98 98),(R u15 Z308 15)⟩,⟨Z1096,(R Z4910 u96 96),Z1096,Z1096⟩,⟨Z2030,(R Z6027 u68 68),Z2030,Z2030⟩,⟨(R u116 Z2891 116),(R Z6806 u68 68),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z545 79),Z4044,Z7697,(R u79 Z545 79)⟩,⟨Z1294,Z5135,Z1294,Z1294⟩,⟨Z2230,Z6172,Z2230,Z2230⟩,⟨(R u116 Z3112 116),Z6965,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z713,(R Z4400 u90 90),Z713,Z713⟩,⟨Z1452,(R Z5430 u90 90),Z1452,Z1452⟩,⟨Z2454,Z6406,Z2454,Z2454⟩,⟨(R u127 Z3252 127),Z7110,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,Z7259,(R u65 Z128 65)⟩,⟨(R u24 (R u20 Z971 20) 24),Z4784,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨Z1871,Z5854,Z1871,Z1871⟩,⟨(R u113 Z2733 113),(R Z6683 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z353,Z3765,(R Z7583 u108 108),Z353⟩,⟨Z1129,Z4951,Z1129,Z1129⟩,⟨Z2064,(R Z6063 u98 98),Z2064,Z2064⟩,⟨(R u113 Z2952 113),(R (R Z6829 u68 68) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z590,Z4112,Z7728,Z590⟩,⟨Z1311,Z5323,Z1311,Z1311⟩,⟨Z2317,Z6204,Z2317,Z2317⟩,⟨(R u127 Z3166 127),Z6990,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4508,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1501,Z5503,Z1501,Z1501⟩,⟨(R u49 Z2515 49),Z6464,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z7136 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3633,Z7289,(R u65 Z227 65)⟩,⟨Z1052,Z4812,Z1052,Z1052⟩,⟨(R u102 Z1952 102),(R Z5956 u68 68),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u102 Z2782 102),(R Z6729 u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3861,Z7628,(R u1 Z426 1)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R Z5008 u96 96),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R Z2107 u42 42),Z6100,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2994 106),(R (R Z6876 u68 68) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z646 79),Z4180,(R Z7848 u108 108),(R u79 Z646 79)⟩,⟨Z1389,(R Z5352 u96 96),Z1389,Z1389⟩,⟨Z2364,Z6244,Z2364,Z2364⟩,⟨Z3203,Z7042,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z755 79),(R Z4548 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1519,(R Z5572 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2537 113),Z6512,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3322,(R Z7178 u98 98),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,Z7189,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4634,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1536,(R Z5584 u90 90),Z1536,Z1536⟩,⟨(R u49 Z2547 49),(R Z6535 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3642,Z7332,(R u65 Z239 65)⟩,⟨Z1064,(R Z4823 u90 90),Z1064,Z1064⟩,⟨(R u102 Z1960 102),(R Z5964 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2793 102),(R Z6737 u68 68),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,Z7636,(R u65 Z441 65)⟩,⟨(R u24 (R u20 Z1194 20) 24),Z5042,(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨(R u106 Z2115 106),Z6108,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3008 106),Z6890,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4258 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1395,(R Z5369 u96 96),Z1395,Z1395⟩,⟨(R u102 Z2376 102),(R Z6256 u98 98),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3213,(R Z7048 u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R Z7222 u108 108),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4704,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1659,(R Z5728 u96 96),Z1659,Z1659⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6571,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z284,Z3694,Z7421,Z284⟩,⟨Z1085,Z4889,Z1085,Z1085⟩,⟨Z1999,(R Z5999 u68 68),Z1999,Z1999⟩,⟨(R u127 Z2840 127),(R Z6767 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u106 Z498 106),Z3992,Z7671,(R u106 Z498 106)⟩,⟨Z1280,Z5085,Z1280,Z1280⟩,⟨Z2192,Z6143,Z2192,Z2192⟩,⟨Z3071,Z6916,Z3071,Z3071⟩⟩,⟨⟨Z702,(R Z4328 u96 96),Z702,Z702⟩,⟨(R u20 Z1411 20),Z5412,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u106 Z2393 106),(R Z6312 u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3233 63),Z7096,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,Z7241,(R u65 Z67 65)⟩,⟨Z917,Z4747,Z917,Z917⟩,⟨(R Z1787 u36 36),Z5823,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z6631,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z3742,Z7488,(R u15 Z320 15)⟩,⟨Z1111,Z4920,Z1111,Z1111⟩,⟨(R (R Z2051 u36 36) u38 38),Z6035,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2912,(R Z6817 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z557 79),Z4064,Z7706,(R u79 Z557 79)⟩,⟨Z1299,(R Z5145 u96 96),Z1299,Z1299⟩,⟨Z2241,Z6185,Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z6973,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z718,(R Z4426 u96 96),Z718,Z718⟩,⟨Z1480,(R Z5458 u96 96),Z1480,Z1480⟩,⟨Z2479,Z6416,Z2479,Z2479⟩,⟨(R u127 Z3257 127),Z7117,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3595,Z7271,(R Z163 u36 36)⟩,⟨(R u20 Z978 20),Z4795,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1896 u38 38),Z5860,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z6696,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3813,(R Z7591 u98 98),(R (R Z400 u68 68) u88 88)⟩,⟨Z1174,Z4964,Z1174,Z1174⟩,⟨(R u102 Z2070 102),Z6075,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2961,(R Z6835 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4128,(R Z7740 u98 98),(R (R Z613 u68 68) u108 108)⟩,⟨Z1356,(R Z5328 u90 90),Z1356,Z1356⟩,⟨Z2331,Z6218,Z2331,Z2331⟩,⟨Z3187,Z7008,Z3187,Z3187⟩⟩,⟨⟨(R u79 Z744 79),(R Z4524 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1508,(R Z5509 u90 90),Z1508,Z1508⟩,⟨(R u113 Z2526 113),(R Z6476 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z7151,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,Z7194,(R u1 Z12 1)⟩,⟨(R u15 Z765 15),Z4648,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5606 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),(R Z6543 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z268,Z3651,Z7341,Z268⟩,⟨Z1072,Z4836,Z1072,Z1072⟩,⟨(R u102 Z1970 102),(R Z5980 u68 68),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2798 102),(R Z6747 u68 68),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,Z7642,(R u65 Z450 65)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z5047,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2135,Z6120,Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6896 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z676,(R Z4270 u96 96),Z676,Z676⟩,⟨(R u20 Z1399 20),Z5392,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u106 Z2380 106),Z6272,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3218,Z7057,Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z7227,Z35⟩,⟨(R u113 (R u65 Z853 65) 113),Z4716,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5738 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6595,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3703,Z7425,(R u102 Z289 102)⟩,⟨(R u24 Z1089 24),Z4894,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2004,(R Z6008 u68 68),Z2004,Z2004⟩,⟨(R u127 Z2849 127),(R Z6777 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z512,(R Z4008 u96 96),(R Z7681 u108 108),Z512⟩,⟨(R Z1286 u90 90),Z5099,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2199,Z6162,Z2199,Z2199⟩,⟨Z3094,Z6937,Z3094,Z3094⟩⟩,⟨⟨Z706,Z4356,Z706,Z706⟩,⟨Z1430,Z5416,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6334,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3240 63),Z7101,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3553,Z7246,(R u1 Z89 1)⟩,⟨Z961,Z4752,Z961,Z961⟩,⟨(R u100 Z1797 100),Z5827,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),Z6647,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,Z7572,(R u79 Z335 79)⟩,⟨Z1121,(R Z4941 u96 96),Z1121,Z1121⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6044,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u49 Z2929 49),(R Z6821 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z579,(R Z4080 u96 96),Z7712,Z579⟩,⟨Z1303,Z5169,Z1303,Z1303⟩,⟨Z2261,Z6191,Z2261,Z2261⟩,⟨(R u127 Z3152 127),Z6978,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z722,Z4460,Z722,Z722⟩,⟨Z1491,(R Z5462 u96 96),Z1491,Z1491⟩,⟨(R Z2503 u108 108),(R Z6432 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3261 127),Z7121,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3614,Z7277,(R u1 Z200 1)⟩,⟨(R u24 (R u20 Z987 20) 24),(R Z4799 u90 90),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R u102 Z1901 102),Z5870,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2768,Z6712,Z2768,Z2768⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3842,Z7604,(R (R Z404 u68 68) u88 88)⟩,⟨(R Z1180 u88 88),(R Z4974 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2074 100),(R Z6084 u108 108),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2978,(R (R Z6846 u68 68) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4142,(R Z7764 u98 98),(R (R Z617 u68 68) u108 108)⟩,⟨Z1370,(R Z5338 u90 90),Z1370,Z1370⟩,⟨Z2344,Z6227,Z2344,Z2344⟩,⟨Z3196,(R Z7029 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),(R Z4538 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1512,(R Z5529 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2530 113),Z6492,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),(R Z7165 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7200,(R u65 Z21 65)⟩,⟨(R u79 Z785 79),Z4680,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5655 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6555 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3666,Z7349,(R Z272 u38 38)⟩,⟨(R u24 Z1077 24),(R Z4854 u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5985 u68 68),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u63 Z2808 63),(R Z6752 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z471,Z3882,(R (R Z7647 u98 98) u108 108),Z471⟩,⟨Z1235,Z5054,Z1235,Z1235⟩,⟨(R u106 Z2181 106),Z6126,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3049 127),Z6904,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z688,Z4298,Z688,Z688⟩,⟨(R u20 Z1403 20),Z5403,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6290,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3223,Z7070,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z7232,(R u1 Z39 1)⟩,⟨(R u20 Z875 20),Z4732,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5743 u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u116 Z2678 116),Z6603,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u102 Z293 102),Z3725,Z7437,(R u102 Z293 102)⟩,⟨Z1093,Z4901,Z1093,Z1093⟩,⟨Z2027,(R Z6022 u68 68),Z2027,Z2027⟩,⟨Z2859,(R Z6785 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z539 79),Z4036,(R Z7691 u98 98),(R u79 Z539 79)⟩,⟨Z1291,(R Z5112 u90 90),Z1291,Z1291⟩,⟨Z2212,Z6167,Z2212,Z2212⟩,⟨(R u116 Z3099 116),Z6959,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z710,(R (R Z4378 u90 90) u96 96),Z710,Z710⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5420 u90 90) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6348,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z7107,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R Z7255 u98 98),(R u1 Z104 1)⟩,⟨(R Z966 u84 84),Z4760,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1817,Z5833,Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6669,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3762,Z7577,(R u79 Z344 79)⟩,⟨(R Z1125 u88 88),Z4948,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u100 Z2061 100),Z6059,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u113 Z2943 113),(R Z6825 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z585,Z4104,Z7722,Z585⟩,⟨Z1307,Z5191,Z1307,Z1307⟩,⟨Z2295,(R Z6196 u98 98),Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z6983,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4472 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1497,Z5496,Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6452,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z7128 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3619,(R Z7285 u108 108),(R u65 Z221 65)⟩,⟨Z1046,Z4809,Z1046,Z1046⟩,⟨Z1911,Z5902,Z1911,Z1911⟩,⟨(R Z2778 u38 38),(R Z6720 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,Z7622,(R u1 Z415 1)⟩,⟨(R u24 Z1185 24),(R Z4980 u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2096,Z6096,Z2096,Z2096⟩,⟨(R Z2990 u42 42),(R Z6867 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z631 15),Z4168,(R Z7787 u108 108),(R u15 Z631 15)⟩,⟨Z1381,Z5349,Z1381,Z1381⟩,⟨Z2351,Z6232,Z2351,Z2351⟩,⟨Z3200,Z7038,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z752 79),(R Z4543 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1516,(R (R Z5540 u90 90) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z6500,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z7173,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R Z7217 u98 98),(R u65 Z25 65)⟩,⟨(R u79 Z791 79),Z4692,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5693,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2606 49),(R Z6564 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3688,Z7382,(R u102 Z277 102)⟩,⟨Z1081,(R Z4858 u96 96),Z1081,Z1081⟩,⟨Z1980,(R (R Z5991 u68 68) u98 98),Z1980,Z1980⟩,⟨(R u63 Z2824 63),(R (R Z6759 u68 68) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z486,Z3958,(R Z7655 u108 108),Z486⟩,⟨Z1261,Z5076,Z1261,Z1261⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6132 u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3057 127),Z6908,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z693,Z4308,Z693,Z693⟩,⟨Z1407,Z5407,Z1407,Z1407⟩,⟨(R u102 Z2389 102),Z6304,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3227,(R Z7077 u108 108),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,Z7237,(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4737 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5748 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6616,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R Z7451 u98 98),(R u15 Z309 15)⟩,⟨Z1107,Z4915,Z1107,Z1107⟩,⟨Z2038,(R Z6028 u68 68),Z2038,Z2038⟩,⟨(R u116 Z2896 116),(R Z6807 u68 68),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z550 79),Z4048,Z7699,(R u79 Z550 79)⟩,⟨Z1295,Z5137,Z1295,Z1295⟩,⟨(R Z2236 u108 108),Z6174,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u116 Z3115 116),Z6969,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z714,(R Z4404 u90 90),Z714,Z714⟩,⟨Z1470,(R Z5432 u96 96),Z1470,Z1470⟩,⟨Z2465,Z6408,Z2465,Z2465⟩,⟨(R u127 Z3253 127),Z7111,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,Z7263,(R u65 Z129 65)⟩,⟨(R u20 Z972 20),(R Z4785 u90 90),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1886,Z5855,Z1886,Z1886⟩,⟨(R u113 Z2738 113),(R Z6684 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3771,Z7584,(R u24 Z365 24)⟩,⟨(R u24 Z1130 24),(R Z4955 u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2066,(R Z6064 u98 98),Z2066,Z2066⟩,⟨(R u113 Z2953 113),(R Z6830 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z591,Z4114,Z7729,Z591⟩,⟨Z1313,Z5324,Z1313,Z1313⟩,⟨Z2318,Z6207,Z2318,Z2318⟩,⟨Z3175,Z6991,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z735 15),Z4510,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1503,Z5504,Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z6468,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),Z7137,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3635,Z7292,(R u65 Z232 65)⟩,⟨Z1053,(R Z4813 u90 90),Z1053,Z1053⟩,⟨(R u102 Z1953 102),(R Z5959 u68 68),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2787 102),(R Z6731 u68 68),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z429,Z3863,Z7629,Z429⟩,⟨(R u24 Z1190 24),(R Z5009 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2108 u42 42),Z6102,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z2997 106),(R Z6879 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z647 79),Z4184,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1390,Z5360,Z1390,Z1390⟩,⟨(R (R Z2369 u38 38) u42 42),Z6246,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3208,(R Z7043 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z757 79),(R Z4550 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1520,(R Z5573 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2538 113),(R Z6516 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,Z7181,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,Z7190,(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4636,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1546,(R Z5585 u90 90),Z1546,Z1546⟩,⟨(R u49 Z2548 49),(R Z6536 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z244,Z3644,(R Z7333 u98 98),Z244⟩,⟨Z1069,(R Z4824 u90 90),Z1069,Z1069⟩,⟨(R u102 Z1964 102),(R Z5966 u68 68),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2794,(R (R Z6738 u68 68) u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R Z7638 u108 108),(R u65 Z446 65)⟩,⟨(R u24 (R u20 Z1195 20) 24),Z5043,(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨(R u106 Z2119 106),Z6110,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3013 u90 90),(R Z6891 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4260 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u20 Z1396 20),(R Z5370 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2377,Z6260,Z2377,Z2377⟩,⟨Z3214,Z7051,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,Z7223,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4708,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5729 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6575,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z285,Z3696,Z7422,Z285⟩,⟨Z1086,Z4890,Z1086,Z1086⟩,⟨Z2001,(R Z6000 u68 68),Z2001,Z2001⟩,⟨(R u127 Z2841 127),(R Z6768 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z3996 u90 90),Z7672,(R u106 Z500 106)⟩,⟨(R Z1282 u90 90),Z5087,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2193,Z6148,Z2193,Z2193⟩,⟨Z3083,Z6921,Z3083,Z3083⟩⟩,⟨⟨Z703,Z4340,Z703,Z703⟩,⟨(R u20 Z1412 20),Z5413,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u102 Z2394 102),Z6315,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3235 63),(R Z7097 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,Z7242,(R u65 Z69 65)⟩,⟨(R u20 Z922 20),Z4748,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1788 u36 36),Z5824,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2701 49),(R Z6635 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3745,Z7567,(R u79 Z328 79)⟩,⟨Z1112,Z4937,Z1112,Z1112⟩,⟨(R (R Z2052 u36 36) u38 38),Z6036,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R Z6818 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z565,(R Z4068 u90 90),Z7708,Z565⟩,⟨Z1300,(R Z5147 u96 96),Z1300,Z1300⟩,⟨Z2248,Z6186,Z2248,Z2248⟩,⟨(R u63 Z3138 63),Z6975,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z719,(R Z4428 u96 96),Z719,Z719⟩,⟨Z1481,(R Z5459 u96 96),Z1481,Z1481⟩,⟨Z2495,Z6420,Z2495,Z2495⟩,⟨(R u127 Z3258 127),(R Z7118 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z194,Z3596,Z7272,Z194⟩,⟨(R u24 (R u20 Z981 20) 24),Z4796,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨Z1897,Z5863,Z1897,Z1897⟩,⟨Z2750,Z6700,Z2750,Z2750⟩⟩,⟨⟨(R Z401 u68 68),Z3816,(R Z7595 u98 98),(R Z401 u68 68)⟩,⟨(R Z1176 u88 88),(R Z4966 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2071 102),Z6079,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2965,(R Z6837 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z614 u108 108),(R Z4134 u90 90),(R Z7742 u98 98),(R Z614 u108 108)⟩,⟨Z1364,(R (R Z5329 u90 90) u96 96),Z1364,Z1364⟩,⟨Z2339,Z6219,Z2339,Z2339⟩,⟨Z3188,Z7021,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z745 79),(R Z4532 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1509,(R (R Z5510 u90 90) u96 96),Z1509,Z1509⟩,⟨(R u113 Z2527 113),Z6486,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R Z7153 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7195,(R u1 Z18 1)⟩,⟨(R u15 Z766 15),Z4674,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1550 u96 96),Z5628,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6545 u98 98),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R Z269 u38 38),Z3661,(R Z7343 u98 98),(R Z269 u38 38)⟩,⟨Z1074,(R Z4838 u96 96),Z1074,Z1074⟩,⟨(R u102 (R Z1971 u98 98) 102),(R Z5981 u68 68),(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨(R u102 Z2799 102),(R Z6748 u68 68),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R Z7643 u98 98),(R u65 Z452 65)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z5050,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨(R u106 Z2168 106),Z6122,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3036 63),Z6899,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z679,(R Z4272 u96 96),Z679,Z679⟩,⟨Z1400,Z5393,Z1400,Z1400⟩,⟨(R u106 Z2381 106),(R Z6276 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3219,Z7066,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,(R Z7228 u98 98),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4720,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5739 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6596,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z290,Z3706,Z7428,Z290⟩,⟨(R u24 Z1090 24),Z4895,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2016,(R (R Z6012 u68 68) u108 108),Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R Z6778 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4020,Z7684,(R u15 Z518 15)⟩,⟨Z1287,(R Z5103 u90 90),Z1287,Z1287⟩,⟨Z2203,Z6163,Z2203,Z2203⟩,⟨(R Z3095 u52 52),Z6940,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z707,Z4358,Z707,Z707⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5417,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6336,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7102 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,Z7247,(R u1 Z91 1)⟩,⟨Z962,Z4753,Z962,Z962⟩,⟨(R u100 Z1798 100),Z5828,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2712 49),Z6651,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R Z7573 u108 108),(R u79 Z340 79)⟩,⟨Z1122,Z4944,Z1122,Z1122⟩,⟨(R u102 Z2058 102),Z6051,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2930 49),(R Z6822 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z580,Z4092,Z7716,Z580⟩,⟨Z1304,Z5178,Z1304,Z1304⟩,⟨(R (R Z2263 u36 36) u42 42),Z6192,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3153 127),Z6980,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z723,Z4464,Z723,Z723⟩,⟨Z1494,(R Z5463 u96 96),Z1494,Z1494⟩,⟨Z2504,Z6444,Z2504,Z2504⟩,⟨(R u127 Z3263 127),(R Z7123 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3615,Z7281,(R u1 Z201 1)⟩,⟨Z1023,(R Z4802 u96 96),Z1023,Z1023⟩,⟨(R u102 Z1905 102),(R Z5874 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2774 u38 38),(R Z6713 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3847,Z7616,(R (R Z405 u68 68) u88 88)⟩,⟨Z1181,(R Z4975 u90 90),Z1181,Z1181⟩,⟨(R u100 Z2075 100),Z6087,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2983,(R (R Z6847 u68 68) u98 98),Z2983,Z2983⟩⟩,⟨⟨Z618,Z4144,(R Z7768 u98 98),Z618⟩,⟨Z1371,(R Z5339 u90 90),Z1371,Z1371⟩,⟨Z2345,Z6228,Z2345,Z2345⟩,⟨Z3197,Z7032,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),(R Z4540 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1513,(R Z5531 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2531 113),(R Z6495 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R Z7166 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z7201,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4684,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5660 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2574 113),(R Z6556 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3680,Z7351,(R Z273 u38 38)⟩,⟨(R u24 Z1078 24),(R Z4855 u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 (R Z1976 u98 98) 102),(R Z5986 u68 68),(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R u63 Z2811 63),(R Z6753 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3883,(R Z7650 u98 98),(R Z481 u42 42)⟩,⟨Z1236,Z5073,Z1236,Z1236⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6127,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3050 127),Z6905,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z689,Z4300,Z689,Z689⟩,⟨Z1404,Z5404,Z1404,Z1404⟩,⟨(R u106 Z2386 106),Z6292,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3224,Z7071,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R Z7233 u108 108),(R u1 Z40 1)⟩,⟨(R u20 Z878 20),Z4733,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5744 u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6608,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨Z294,Z3726,Z7440,Z294⟩,⟨Z1094,Z4902,Z1094,Z1094⟩,⟨Z2028,(R Z6023 u68 68),Z2028,Z2028⟩,⟨(R u24 Z2875 24),(R (R Z6788 u68 68) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z543 79),Z4038,(R Z7695 u98 98),(R u79 Z543 79)⟩,⟨Z1292,(R Z5114 u90 90),Z1292,Z1292⟩,⟨Z2214,Z6168,Z2214,Z2214⟩,⟨(R u116 Z3106 116),Z6960,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z711,(R (R Z4380 u90 90) u96 96),Z711,Z711⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5427 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6402,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7108 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R Z7256 u98 98),(R u65 Z126 65)⟩,⟨(R Z967 u84 84),Z4764,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5834,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u113 Z2731 113),Z6672,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3763,(R Z7578 u98 98),(R u79 Z346 79)⟩,⟨(R Z1126 u88 88),Z4949,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u100 Z2062 100),Z6060,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2946 113),(R Z6827 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z588,Z4106,(R Z7725 u108 108),Z588⟩,⟨Z1308,Z5315,Z1308,Z1308⟩,⟨Z2300,Z6199,Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z6985,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4492,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1499,Z5497,Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R Z6456 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R Z7131 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3620,(R Z7286 u108 108),(R u65 Z225 65)⟩,⟨Z1048,Z4810,Z1048,Z1048⟩,⟨Z1913,Z5907,Z1913,Z1913⟩,⟨(R Z2779 u38 38),(R (R Z6721 u68 68) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z421 1),Z3859,(R Z7625 u108 108),(R u1 Z421 1)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z4989,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R Z2104 u42 42),Z6098,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2991 u42 42),(R Z6868 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z634 15),Z4172,Z7807,(R u15 Z634 15)⟩,⟨Z1382,Z5350,Z1382,Z1382⟩,⟨Z2352,Z6234,Z2352,Z2352⟩,⟨Z3201,Z7040,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z753 79),(R Z4544 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1517,(R (R Z5541 u90 90) u96 96),Z1517,Z1517⟩,⟨(R u113 Z2535 113),Z6504,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z7176,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,Z7218,(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z4694,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5706,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2608 49),(R Z6566 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z281,Z3689,(R Z7390 u108 108),Z281⟩,⟨Z1082,Z4877,Z1082,Z1082⟩,⟨Z1981,(R (R Z5992 u68 68) u98 98),Z1981,Z1981⟩,⟨(R u63 Z2826 63),(R Z6762 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u106 Z489 106),Z3976,Z7661,(R u106 Z489 106)⟩,⟨Z1273,(R Z5077 u96 96),Z1273,Z1273⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6135,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3061 127),Z6911,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z694,Z4310,Z694,Z694⟩,⟨(R u20 Z1408 20),Z5408,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2390,Z6306,Z2390,Z2390⟩,⟨Z3228,Z7080,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R Z7238 u98 98),(R u1 Z44 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4738,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,(R Z5749 u96 96),Z1765,Z1765⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6623,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R u15 Z314 15),Z3737,Z7460,(R u15 Z314 15)⟩,⟨Z1108,Z4916,Z1108,Z1108⟩,⟨Z2039,Z6031,Z2039,Z2039⟩,⟨(R u116 Z2897 116),(R (R Z6808 u68 68) u98 98),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u79 Z551 79),Z4052,Z7701,(R u79 Z551 79)⟩,⟨Z1296,(R Z5140 u96 96),Z1296,Z1296⟩,⟨(R Z2237 u108 108),Z6175,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),Z6970,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z715,(R Z4408 u90 90),Z715,Z715⟩,⟨Z1471,(R Z5443 u96 96),Z1471,Z1471⟩,⟨Z2475,(R Z6410 u98 98),Z2475,Z2475⟩,⟨(R u127 Z3254 127),(R Z7113 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7264,(R u65 Z130 65)⟩,⟨(R u20 Z973 20),(R Z4788 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1892 u38 38),Z5856,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6687 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z3773,Z7586,Z366⟩,⟨Z1142,Z4960,Z1142,Z1142⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6067,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u113 Z2955 113),(R Z6831 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z594,Z4116,Z7732,Z594⟩,⟨Z1314,Z5325,Z1314,Z1314⟩,⟨Z2319,Z6208,Z2319,Z2319⟩,⟨Z3177,(R Z6992 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z741 15),Z4512,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1504,Z5505,Z1504,Z1504⟩,⟨(R u49 Z2520 49),Z6472,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3271 63),Z7143,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3637,Z7296,(R u65 Z233 65)⟩,⟨Z1058,(R (R Z4815 u90 90) u96 96),Z1058,Z1058⟩,⟨(R u102 Z1954 102),(R Z5960 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2789 102),(R Z6732 u68 68),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,Z7632,(R u65 Z434 65)⟩,⟨(R u24 Z1191 24),(R Z5010 u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2110 106),Z6103,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3002,(R Z6883 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z648 79),Z4186,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1392,(R Z5365 u96 96),Z1392,Z1392⟩,⟨(R (R Z2370 u38 38) u42 42),Z6248,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3209,Z7044,Z3209,Z3209⟩⟩,⟨⟨Z758,(R Z4552 u96 96),Z758,Z758⟩,⟨Z1526,(R Z5576 u90 90),Z1526,Z1526⟩,⟨(R u113 Z2540 113),Z6526,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z7183 u108 108),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3355,Z7191,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z4640,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5600 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R Z6539 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z247,Z3645,Z7336,Z247⟩,⟨Z1070,(R Z4825 u90 90),Z1070,Z1070⟩,⟨(R u102 Z1965 102),(R Z5968 u68 68),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u102 Z2795 102),(R Z6741 u68 68),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,Z7639,(R u65 Z447 65)⟩,⟨(R u24 Z1196 24),Z5044,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2122,Z6112,Z2122,Z2122⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨Z669,Z4262,Z669,Z669⟩,⟨Z1397,(R Z5371 u96 96),Z1397,Z1397⟩,⟨Z2378,Z6264,Z2378,Z2378⟩,⟨Z3215,Z7052,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,Z7225,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4712,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5730 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6583 u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u102 Z286 102),Z3697,Z7423,(R u102 Z286 102)⟩,⟨(R u24 Z1087 24),Z4891,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2002,(R Z6003 u68 68),Z2002,Z2002⟩,⟨(R u127 Z2846 127),(R Z6772 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4000,(R Z7678 u108 108),(R u106 Z503 106)⟩,⟨(R Z1283 u90 90),(R Z5088 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2197,(R Z6152 u108 108),Z2197,Z2197⟩,⟨Z3087,Z6930,Z3087,Z3087⟩⟩,⟨⟨Z704,Z4348,Z704,Z704⟩,⟨Z1413,Z5414,Z1413,Z1413⟩,⟨Z2401,Z6323,Z2401,Z2401⟩,⟨(R u63 Z3237 63),Z7098,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3524,(R Z7243 u108 108),(R (R Z87 u68 68) u98 98)⟩,⟨Z937,Z4749,Z937,Z937⟩,⟨(R Z1789 u36 36),Z5825,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),Z6639,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3746,(R Z7568 u98 98),(R u79 Z331 79)⟩,⟨Z1119,(R Z4938 u90 90),Z1119,Z1119⟩,⟨(R (R Z2053 u36 36) u38 38),Z6038,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z6819 u68 68) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z567,Z4072,Z7710,Z567⟩,⟨Z1301,Z5166,Z1301,Z1301⟩,⟨Z2249,Z6188,Z2249,Z2249⟩,⟨(R u63 Z3140 63),Z6976,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z720,Z4448,Z720,Z720⟩,⟨Z1482,(R Z5460 u96 96),Z1482,Z1482⟩,⟨(R Z2501 u108 108),Z6423,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3259 127),Z7119,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3601,(R Z7273 u108 108),(R u1 Z195 1)⟩,⟨(R u24 (R u20 Z982 20) 24),Z4797,(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u102 Z1899 102),Z5867,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2753,Z6710,Z2753,Z2753⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3817,(R Z7596 u98 98),(R (R Z402 u68 68) u88 88)⟩,⟨(R Z1177 u88 88),(R (R Z4968 u90 90) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2072 102),Z6080,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2966,(R Z6838 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4136 u90 90),(R Z7758 u98 98),(R (R Z615 u68 68) u108 108)⟩,⟨Z1366,(R Z5336 u90 90),Z1366,Z1366⟩,⟨Z2342,Z6220,Z2342,Z2342⟩,⟨Z3194,Z7025,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),(R Z4534 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1510,(R Z5519 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6487,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),Z7157,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7196,(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z4676,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5630,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6551 u98 98) u108 108),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3663,Z7344,(R Z270 u38 38)⟩,⟨Z1075,(R Z4851 u96 96),Z1075,Z1075⟩,⟨(R u102 (R Z1972 u98 98) 102),(R Z5982 u68 68),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z2801,(R Z6749 u68 68),Z2801,Z2801⟩⟩,⟨⟨Z455,Z3880,(R Z7645 u98 98),Z455⟩,⟨(R u24 Z1202 24),Z5051,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2169 106),Z6124,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3037 63),Z6900,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z682,Z4284,Z682,Z682⟩,⟨Z1401,Z5394,Z1401,Z1401⟩,⟨(R u102 Z2382 102),Z6286,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3221,Z7067,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,Z7229,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4724,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5740 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6599,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3716,(R Z7429 u108 108),(R u102 Z291 102)⟩,⟨(R u24 Z1091 24),Z4898,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2024,(R Z6015 u68 68),Z2024,Z2024⟩,⟨(R u127 Z2852 127),(R Z6781 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4028,(R Z7688 u98 98),(R u15 Z519 15)⟩,⟨Z1289,(R (R Z5104 u90 90) u96 96),Z1289,Z1289⟩,⟨Z2204,Z6164,Z2204,Z2204⟩,⟨(R Z3096 u52 52),(R Z6941 u108 108),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z708,Z4360,Z708,Z708⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5418 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6344,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z7105,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R Z7248 u98 98),(R u1 Z92 1)⟩,⟨(R Z964 u84 84),(R Z4754 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1799 100),Z5829,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2717 49),(R Z6656 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,Z7574,(R u79 Z341 79)⟩,⟨(R Z1123 u88 88),Z4946,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u102 Z2059 102),Z6052,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2932 49),(R Z6823 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z581,Z4098,Z7717,Z581⟩,⟨Z1305,Z5184,Z1305,Z1305⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6194 u98 98),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3154 127),Z6981,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4468,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1495,Z5484,Z1495,Z1495⟩,⟨(R Z2505 u108 108),Z6448,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3264,Z7126,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3616,Z7282,(R u1 Z206 1)⟩,⟨Z1025,Z4807,Z1025,Z1025⟩,⟨(R u102 Z1906 102),Z5886,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2776 u38 38),(R Z6714 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z406,Z3848,Z7617,Z406⟩,⟨(R u24 (R u20 Z1183 20) 24),(R Z4977 u90 90),(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨Z2076,Z6088,Z2076,Z2076⟩,⟨(R Z2986 u42 42),(R Z6861 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4146 u96 96),Z7775,(R u15 Z621 15)⟩,⟨Z1375,(R Z5341 u96 96),Z1375,Z1375⟩,⟨Z2347,Z6230,Z2347,Z2347⟩,⟨Z3198,Z7036,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z750 79),(R Z4541 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1514,(R (R Z5538 u90 90) u96 96),Z1514,Z1514⟩,⟨(R u113 Z2532 113),(R Z6496 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3316 u96 96),Z7168,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3403,Z7215,(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z4686,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5662 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2576 113),(R Z6562 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z275,Z3682,Z7352,Z275⟩,⟨(R u24 Z1079 24),(R Z4856 u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1977,(R Z5988 u68 68),Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R (R Z6754 u68 68) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3885,(R Z7651 u98 98),(R Z483 u42 42)⟩,⟨Z1259,(R Z5074 u90 90),Z1259,Z1259⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6128,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3051 127),Z6906,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z690,Z4304,Z690,Z690⟩,⟨(R u20 Z1405 20),Z5405,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u106 Z2387 106),Z6300,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3225,Z7073,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,Z7234,(R u1 Z41 1)⟩,⟨(R u20 Z879 20),Z4735,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5746 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z6612 u108 108),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨Z300,Z3729,Z7442,Z300⟩,⟨Z1095,Z4905,Z1095,Z1095⟩,⟨Z2029,(R Z6024 u68 68),Z2029,Z2029⟩,⟨(R u116 Z2886 116),(R Z6791 u68 68),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z544 79),Z4040,(R Z7696 u98 98),(R u79 Z544 79)⟩,⟨Z1293,(R Z5127 u96 96),Z1293,Z1293⟩,⟨Z2229,Z6170,Z2229,Z2229⟩,⟨(R u116 Z3108 116),Z6962,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z712,(R Z4392 u90 90),Z712,Z712⟩,⟨Z1447,(R Z5428 u90 90),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6404,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z7109,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7257,(R u65 Z127 65)⟩,⟨Z969,Z4765,Z969,Z969⟩,⟨(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108),Z5853,(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108),(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108)⟩,⟨(R u113 Z2732 113),(R Z6681 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z349,Z3764,Z7581,Z349⟩,⟨(R Z1128 u88 88),Z4950,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u100 Z2063 100),(R Z6062 u98 98),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u113 Z2947 113),(R Z6828 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z589,Z4108,(R Z7726 u108 108),Z589⟩,⟨Z1309,(R Z5316 u96 96),Z1309,Z1309⟩,⟨Z2312,Z6200,Z2312,Z2312⟩,⟨(R u127 Z3165 127),Z6986,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4500,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6460,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z7135 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3632,Z7288,(R u65 Z226 65)⟩,⟨Z1051,Z4811,Z1051,Z1051⟩,⟨Z1923,(R Z5955 u68 68),Z1923,Z1923⟩,⟨Z2781,(R (R Z6726 u68 68) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z424 1),Z3860,(R Z7626 u108 108),(R u1 Z424 1)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R Z5006 u96 96),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R Z2105 u42 42),Z6099,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2992,(R (R Z6874 u68 68) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z645 79),Z4176,(R Z7844 u108 108),(R u79 Z645 79)⟩,⟨Z1388,Z5351,Z1388,Z1388⟩,⟨Z2358,Z6242,Z2358,Z2358⟩,⟨Z3202,Z7041,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z754 79),(R Z4546 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1518,(R Z5562 u90 90),Z1518,Z1518⟩,⟨(R u113 Z2536 113),Z6507,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,Z7177,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,Z7220,(R u65 Z28 65)⟩,⟨(R Z810 u96 96),Z4696,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u24 Z1617 24),(R Z5726 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2610 49),(R Z6567 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3690,Z7393,(R u102 Z282 102)⟩,⟨Z1083,Z4878,Z1083,Z1083⟩,⟨Z1989,(R Z5995 u68 68),Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R Z6763 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3980,(R Z7662 u108 108),(R u106 Z492 106)⟩,⟨Z1274,Z5082,Z1274,Z1274⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6912 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z695,Z4312,Z695,Z695⟩,⟨(R u20 Z1409 20),Z5409,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6308,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3229,Z7081,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,Z7239,(R u1 Z45 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4740 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1783,(R Z5750 u96 96),Z1783,Z1783⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6624,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3739,Z7477,(R u15 Z315 15)⟩,⟨Z1109,Z4917,Z1109,Z1109⟩,⟨Z2040,Z6032,Z2040,Z2040⟩,⟨(R u116 Z2902 116),(R Z6812 u68 68),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4058,Z7703,(R u79 Z555 79)⟩,⟨Z1297,(R Z5143 u96 96),Z1297,Z1297⟩,⟨(R Z2238 u108 108),Z6176,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3124,Z6971,Z3124,Z3124⟩⟩,⟨⟨Z716,(R Z4412 u90 90),Z716,Z716⟩,⟨Z1478,Z5450,Z1478,Z1478⟩,⟨Z2477,(R Z6411 u98 98),Z2477,Z2477⟩,⟨(R u127 Z3255 127),Z7114,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3591,Z7266,(R Z139 u68 68)⟩,⟨(R u24 (R u20 Z975 20) 24),Z4793,(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨(R Z1893 u38 38),Z5857,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6688 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3810,Z7587,(R u24 Z369 24)⟩,⟨Z1167,Z4962,Z1167,Z1167⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6071,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u113 Z2956 113),(R Z6832 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z603,Z4120,(R Z7733 u98 98),Z603⟩,⟨Z1341,Z5326,Z1341,Z1341⟩,⟨Z2326,Z6212,Z2326,Z2326⟩,⟨Z3182,(R Z6995 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z742 79),(R Z4521 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1506,Z5506,Z1506,Z1506⟩,⟨(R u49 Z2524 49),(R Z6473 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),Z7146,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3639,Z7305,(R u65 Z237 65)⟩,⟨Z1059,(R Z4820 u90 90),Z1059,Z1059⟩,⟨(R u102 Z1958 102),(R Z5962 u68 68),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2790,(R Z6735 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R Z7633 u98 98),(R u65 Z437 65)⟩,⟨(R u24 Z1192 24),Z5030,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2112 106),Z6104,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3003 106),Z6884,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z656 79),Z4188,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1393,(R Z5367 u96 96),Z1393,Z1393⟩,⟨(R (R Z2373 u38 38) u42 42),Z6250,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3210,Z7046,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z759 15),Z4626,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1534,(R Z5580 u90 90),Z1534,Z1534⟩,⟨Z2541,Z6528,Z2541,Z2541⟩,⟨Z3326,Z7186,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29580 ok29580)
