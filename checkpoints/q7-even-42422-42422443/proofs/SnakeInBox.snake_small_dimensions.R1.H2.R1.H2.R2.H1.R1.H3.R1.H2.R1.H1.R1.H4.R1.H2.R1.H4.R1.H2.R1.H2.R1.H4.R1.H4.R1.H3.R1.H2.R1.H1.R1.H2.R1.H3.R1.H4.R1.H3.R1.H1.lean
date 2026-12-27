import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s31535 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244363) (lf 90117) (lf 90117)) (node (lf 56628540153895) (lf 9298122867041077215256) (lf 56628540153895) (lf 56628540153895)) (node (lf 100949364644900102929465358) (lf 1117010363385823308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211051) (lf 8117414162626811232298) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 1116978477548699676) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929188018558074372242) (lf 1099000914557960212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 891820490707484728) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408787) (lf 79169937801232) (lf 14295408787) (lf 14295408787)) (node (lf 66524279021593) (lf 1135026961187029032) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003542139091) (lf 6936606350433440595976) (lf 138003542139091) (lf 138003542139091)) (lf 139105067180253)) (node (node (lf 121506572230797) (lf 783709901133512728) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933595545760) (lf 9150566945342316298294) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892547) (lf 882806691430072332) (lf 1892547) (lf 1892547)) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3277145) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128487) (lf 963856087935942684) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 1135020364117311566) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 909828284765110320) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175837705) (lf 116553870237736) (lf 26939175837705) (lf 26939175837705)) (node (lf 12550824083) (lf 864791188308672552) (lf 12550824083) (lf 12550824083)) (node (lf 134704470319301) (lf 134153237332016) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 936856487249707068) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 9150368766067990708240) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 7822284274044454305838) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 765686706665242632) (lf 53332555817037) (lf 53332555817037)) (lf 1056879)) (node (node (lf 8117414155484147122316) (lf 7895990173451506008088) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023109831) (lf 954865382027067450) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 801722100888240148) (lf 16040911047) (lf 16040911047)) (lf 3391773))) (node (node (node (lf 2751668233) (lf 3539297) (lf 2751668233) (lf 2751668233)) (node (lf 15772016811) (lf 819740900531290140) (lf 15772016811) (lf 15772016811)) (node (lf 62127843418129) (lf 1117010363385905238) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731837160) (lf 114362363281456) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 720655664502898824) (lf 116561319559252) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2007225) (lf 927847081589604392) (lf 2007225) (lf 2007225)) (node (lf 118211661586583) (lf 122608835657798) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 936859786321461322) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 828746454143238280) (lf 927820693310636048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559227) (lf 9150539919346505515054) (lf 12953559227) (lf 12953559227)) (node (lf 51132995575837) (lf 8560117987306438590472) (lf 51132995575837) (lf 51132995575837)) (lf 2023663)) (node (node (lf 1564827) (lf 7896044216647034552344) (lf 1564827) (lf 1564827)) (node (lf 860169) (lf 1116998268757835840) (lf 860169) (lf 860169)) (node (lf 16644907238) (lf 990899680093896724) (lf 16644907238) (lf 16644907238)) (lf 3506479))) (node (node (node (lf 11476787339) (lf 3539313) (lf 11476787339) (lf 11476787339)) (node (lf 129754989936780) (lf 981870486714155036) (lf 129754989936780) (lf 129754989936780)) (node (lf 102158438020456222141603906) (lf 1004413776705437704) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 1062970465587003440) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 684626314640162832) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 113256140750888) (lf 135801968418983) (lf 135801968418983)) (node (lf 794709) (lf 129755526299743) (lf 794709) (lf 794709)) (node (lf 16846250171) (lf 1062977068562481256) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 1080943082923098128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 7600923349557583544374) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 8117504215927661133832) (lf 1826911) (lf 1826911)) (lf 8657838145)) (node (node (lf 4362346513) (lf 1080947480969445400) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173196812426) (lf 1135012667535917120) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 882808892198191142) (lf 1941613) (lf 1941613)) (lf 3277117)))) (node (node (node (node (lf 155659) (lf 3391821) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1080947480969609240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858300559) (lf 131948912312396) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 1062957275608350762) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 35737416572945) (lf 9298275991627431346204) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820755) (lf 107764958707754) (lf 6241820755) (lf 6241820755)) (node (lf 16980549845) (lf 990899682509815864) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474325) (lf 79171279978512) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 1117024657037197352) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139035) (lf 666607514862911496) (lf 138003542139035) (lf 138003542139035)) (lf 141304224653533)) (node (node (lf 121506840682645) (lf 83567984312344) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 9150666024534118629430) (lf 614467) (lf 614467)) (node (lf 133056612319426) (lf 891820487754694668) (lf 133056612319426) (lf 133056612319426)) (lf 3293453))) (node (node (node (lf 13355786375) (lf 3490139) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 1116978477548240924) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523155985) (lf 981901273442500692) (lf 44535523155985) (lf 44535523155985)) (node (lf 111225898279995991999184976) (lf 1044936275599491120) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82209907356971112272592904) (lf 878307492130979886) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1089973376620322962) (lf 100062001020968) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510330671253) (lf 122608701292594) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 1062957276816310332) (lf 2039929) (lf 2039929))) (node (node (lf 1677893641) (lf 9150404794865009737744) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150620029098) (lf 8855301942174068244526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 846751500763267080) (lf 68725718605909) (lf 68725718605909)) (lf 974959)) (node (node (lf 778273) (lf 9297942723055982067736) (lf 778273) (lf 778273)) (node (lf 1035941177349128326) (lf 981886979791339578) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 909808493555744788) (lf 15503777959) (lf 15503777959)) (lf 3440927))) (node (node (node (lf 83572548509830) (lf 3309923) (lf 83572548509830) (lf 83572548509830)) (node (lf 129204361715851) (lf 837755299040804892) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192721) (lf 9298276023513268551766) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011597586640) (lf 129755526299696) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 936836693155233928) (lf 119853210615843) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16443220117) (lf 105559559241768) (lf 16443220117) (lf 16443220117)) (node (lf 1108007568553951382) (lf 114362364190800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410180968632) (lf 1098989372907094090) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3959660571) (lf 1080943082922934288) (lf 3959660571) (lf 3959660571)) (node (lf 12685107357) (lf 981880382721572910) (lf 12685107357) (lf 12685107357)) (node (lf 105180088500219139439820828) (lf 8117414143935113560072) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 1958079)) (node (node (lf 1826967) (lf 864774696439644184) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 7896161332227578953792) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 7748542319452104507412) (lf 7315742763) (lf 7315742763)) (lf 3195187))) (node (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060971) (lf 1134992876326453276) (lf 61026184060971) (lf 61026184060971)) (node (lf 102158438020456222074355730) (lf 122608700981260) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867123) (lf 882808893003497522) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46731190509587) (lf 702640709391581200) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 981901273039798312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696345) (lf 134155385471092) (lf 696345) (lf 696345)) (node (lf 68727732019293) (lf 8117504252211544850506) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129237020685) (lf 702645107438092312) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 8855301946572114755638) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 8560280116893024223240) (lf 778319) (lf 778319)) (lf 17249018097)) (node (node (lf 10805813393) (lf 7896134288639582126104) (lf 10805813393) (lf 10805813393)) (node (lf 59929625469003) (lf 954876376337989708) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 936856485773312038) (lf 68727060930637) (lf 68727060930637)) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 9298239960631389061144) (lf 127005875298439) (lf 127005875298439)) (node (lf 113813078204559) (lf 1135039055815114828) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 846774590507466800) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 963877532842246168) (lf 11745239183) (lf 11745239183)) (node (lf 11215908654132681310224) (lf 95662612267048) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995624981) (lf 105015977410608) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896951) (lf 8117459206319666413624) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893331) (lf 6862972500923845558288) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 7084369475098456277038) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 8559955857719852957704) (lf 138003407790235) (lf 138003407790235)) (lf 139104664395965)) (node (node (lf 103914386137229) (lf 83569326489624) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 864793389479493690) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 990899679557025804) (lf 1892455) (lf 1892455)) (lf 3490065))) (node (node (node (lf 13355901063) (lf 3293533) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786378440712) (lf 783712102170083356) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62128917192783) (lf 1080980466318442580) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279994892218925104) (lf 936852081955274800) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849055752) (lf 1080969471201902627) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548467) (lf 864793387331960872) (lf 1548467) (lf 1548467)) (node (lf 990909030104334484) (lf 990896933730746424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121032761) (lf 8560280145480326545468) (lf 8121032761) (lf 8121032761))) (node (node (lf 84122774184073) (lf 864770298393133072) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 95663954690094) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 1044909887320358920) (lf 68725718605853) (lf 68725718605853)) (lf 2105591)) (node (node (lf 86441664369572614215221262) (lf 7822239225953552613400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047094343) (lf 9298239979323086733370) (lf 7047094343) (lf 7047094343)) (node (lf 8121098345) (lf 8560090972305744085012) (lf 8121098345) (lf 8121098345)) (lf 3424553))) (node (node (node (lf 1138699) (lf 3260781) (lf 1138699) (lf 1138699)) (node (lf 1941675) (lf 7822284264148849655836) (lf 1941675) (lf 1941675)) (node (lf 131955422773392) (lf 1117024657037197408) (lf 131955422773392) (lf 131955422773392)) (node (lf 7718199347) (lf 1098989367538040880) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 1117024657037197347) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 116553870311464) (lf 31339772796967) (lf 31339772796967)) (node (lf 712789) (lf 115461875032146) (lf 712789) (lf 712789)) (node (lf 8255135803) (lf 1098992671441977424) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 927820694518611984) (lf 10537361547) (lf 10537361547)) (node (lf 16980123837) (lf 1135002771931267118) (lf 16980123837) (lf 16980123837)) (node (lf 139103053766813) (lf 891820487486259208) (lf 139103053766813) (lf 139103053766813)) (lf 8658067569)) (node (node (lf 1318945) (lf 8855301930079440338968) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 9298113881832055013440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 936839987327270950) (lf 15906726091) (lf 15906726091)) (lf 3359031))) (node (node (node (lf 9887797105876965343236) (lf 3424633) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96218744414351) (lf 954848889352650780) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361361107) (lf 107764958527508) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724918087124272316500) (lf 1062957276145221682) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046451145187346) (lf 702640711807500304) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953558553) (lf 1135023662652096552) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120967193) (lf 990906280049344592) (lf 8120967193) (lf 8120967193)) (lf 68726792364093)) (node (node (lf 85837127663781805736280084) (lf 7084252369413516525592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 1116992771199696950) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095471648) (lf 882786900220477452) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3162371)) (node (node (lf 12953329809) (lf 7896161310237346398232) (lf 12953329809) (lf 12953329809)) (node (lf 51132727140365) (lf 981901273039798348) (lf 51132727140365) (lf 51132727140365)) (node (lf 13429788191944845590604) (lf 8560226090190170095654) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3547567)))) (node (node (node (node (lf 1409359877) (lf 3227987) (lf 1409359877) (lf 1409359877)) (node (lf 126456052375686) (lf 837755296490520604) (lf 126456052375686) (lf 126456052375686)) (node (lf 8191291231262545068174) (lf 9150548944137946316878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 1098976173398310960) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 85767007789084) (lf 11745222791) (lf 11745222791)) (node (lf 11289920815357025861650) (lf 1080959575597105192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852433429) (lf 14966882352) (lf 7852433429) (lf 7852433429)) (node (lf 16712130791) (lf 9003002001051137835064) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 7822203192758487072784) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 8855274920576303972398) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 882796795556839432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513900345000124)) (node (node (lf 6936696433977169445004) (lf 6715398552731947221016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14228693186) (lf 102261024456762) (lf 14228693186) (lf 14228693186)) (node (lf 16040927463) (lf 882796796362145812) (lf 16040927463) (lf 16040927463)) (lf 3277077))) (node (node (node (lf 22541666164743) (lf 3440993) (lf 22541666164743) (lf 22541666164743)) (node (lf 10994736874783047434250) (lf 9150368772665060474908) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583965261) (lf 9298239993616737894484) (lf 7583965261) (lf 7583965261)) (node (lf 141303419347177) (lf 1062952873400696880) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88520417976457) (lf 136347495530531) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443138197) (lf 1080966172666970152) (lf 16443138197) (lf 16443138197)) (node (lf 1098999269653250196) (lf 990896933999181884) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956283625) (lf 936857587298205766) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715631349897) (lf 864770299735310352) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311901) (lf 9150512897748741242926) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057741) (lf 6936804508817045258248) (lf 68725987057741) (lf 68725987057741)) (lf 2056439)) (node (node (lf 1564833) (lf 9150404799263056248856) (lf 1564833) (lf 1564833)) (node (lf 7047012361) (lf 963875879145537600) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803303) (lf 891820488291565588) (lf 136905372803303) (lf 136905372803303)) (lf 3260715))) (node (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 1548429) (lf 9298023790048298139676) (lf 1548429) (lf 1548429)) (node (lf 1728595) (lf 105012487651336) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1098992666072973360) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 6715299469142098378768) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 131948912148520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272537) (lf 127556503724136) (lf 6510272537) (lf 6510272537)) (node (lf 16980598971) (lf 1098993770953605202) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 8855401004873196158992) (lf 14698111123) (lf 14698111123)) (node (lf 1548445) (lf 7084387493895012302902) (lf 1548445) (lf 1548445)) (node (lf 1135028616763703452) (lf 990899679288590344) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658034785)) (node (node (lf 6509830173) (lf 954846689524023320) (lf 6509830173) (lf 6509830173)) (node (lf 129207314768011) (lf 9150566950839874437184) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 882806693174902822) (lf 16846250187) (lf 16846250187)) (lf 3391803))) (node (node (node (lf 9731940491) (lf 3219847) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664227982) (lf 9150548916650155622428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 1004418175557320724) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641320661) (lf 8117414170323392626744) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86321931657363) (lf 783705503087001616) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524279136281) (lf 1135024762163740712) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 1099000918718709842) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672121417788)) (node (node (lf 86322065875085) (lf 702645111196188696) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288176160) (lf 9150539923744552026166) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 942187) (lf 990868890009862156) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 417827) (lf 9298113859841822457880) (lf 417827) (lf 417827)) (node (lf 12249052440094493458444) (lf 1135023662652096588) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980484331) (lf 107763548422186) (lf 16980484331) (lf 16980484331)) (lf 3260743))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (node (lf 30239724199943) (lf 981868288093667352) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 119853210615884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 909834888277475370) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973579) (lf 3539325) (lf 1140973579) (lf 1140973579)) (node (lf 35737416622097) (lf 1134992876326617116) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206032956583854226) (lf 107764958674982) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 909834889216999480) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537345173) (lf 927820693310341136) (lf 10537345173) (lf 10537345173)) (node (lf 11511056563710617518104) (lf 131948912312360) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 121510733439131) (lf 882782501905465352) (lf 121510733439131) (lf 121510733439131)) (lf 139105067180221)) (node (node (lf 121508719730843) (lf 819738698689347608) (lf 121508719730843) (lf 121508719730843)) (node (lf 1153027620231151776) (lf 1080963973644025910) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990891) (lf 7674674273965792755724) (lf 1990891) (lf 1990891)) (lf 3178765))) (node (node (node (lf 9597689991) (lf 3293529) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 981870486713860124) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465229) (lf 963886874932985940) (lf 5436465229) (lf 5436465229)) (node (lf 62129722695729) (lf 936849882931986480) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361882121) (lf 131954482479144) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308986035) (lf 100060658843688) (lf 16308986035) (lf 16308986035)) (node (lf 117112149942421) (lf 134155384815664) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 945863686504464444) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 9297942718657935556624) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260109995) (lf 7896071250339426730030) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 882798994580127752) (lf 68725987057755) (lf 68725987057755)) (lf 1056863)) (node (node (lf 8117414157133615890572) (lf 783709904489005080) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393151111) (lf 8855392020763685584954) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 828743699055116308) (lf 16040911015) (lf 16040911015)) (lf 3490077))) (node (node (node (lf 79790579942186610048679940) (lf 3162467) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12550758539) (lf 9150404801462079504412) (lf 12550758539) (lf 12550758539)) (node (lf 7584096337) (lf 1135024762163822678) (lf 7584096337) (lf 7584096337)) (node (lf 1085498367919587536) (lf 115461874925616) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7674566190327676371080) (lf 1117009268907638868) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443187349) (lf 954868679756480552) (lf 16443187349) (lf 16443187349)) (node (lf 135804116066455) (lf 111063829307466) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 990902981850005578) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828750302635278472) (lf 954842291477512208) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548475) (lf 9298113871936450363438) (lf 1548475) (lf 1548475)) (node (lf 68725718556701) (lf 8707691939896383438856) (lf 68725718556701) (lf 68725718556701)) (lf 2023647)) (node (node (lf 1826971) (lf 8855274908481676066840) (lf 1826971) (lf 1826971)) (node (lf 1477237857751449608) (lf 1135012667535753280) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16644964585) (lf 1044942875622440980) (lf 16644964585) (lf 16644964585)) (lf 3211569))) (node (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 85768350040092) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 1004423672310235144) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 1098999263142838320) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 8855121781696298680336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1080977167783411752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967253) (lf 129757338959980) (lf 8120967253) (lf 8120967253)) (node (lf 16846119099) (lf 1099005865581510760) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 1116971880478933008) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 7822284278442500816950) (lf 516155) (lf 516155)) (node (lf 794719) (lf 8560226073697495678984) (lf 794719) (lf 794719)) (lf 17249050873)) (node (node (lf 6509830161) (lf 1116976278525280280) (lf 6509830161) (lf 6509830161)) (node (lf 51132727140427) (lf 9150666030031676768320) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129722712141) (lf 8117414160427787976742) (lf 62129722712141) (lf 62129722712141)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1116976278525444120) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 136347495694412) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 8117504234619358806058) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 783705504496336912) (lf 5301985295) (lf 5301985295)) (node (lf 62126769446953) (lf 819750793317302312) (lf 62126769446953) (lf 62126769446953)) (node (lf 7852433491) (lf 107763548807210) (lf 7852433491) (lf 7852433491)) (node (lf 1135043461982863572) (lf 1044942878038360120) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 954848893111279762) (lf 1080943082922639376) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 136901614297241) (lf 1135039055815114792) (lf 136901614297241) (lf 136901614297241)) (node (lf 138003407855819) (lf 6936642379230459625480) (lf 138003407855819) (lf 138003407855819)) (lf 141304224653501)) (node (node (lf 103914654638221) (lf 927825091356852248) (lf 103914654638221) (lf 103914654638221)) (node (lf 680003) (lf 9298276005921082507318) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 909834886264209420) (lf 7315726437) (lf 7315726437)) (lf 3326221))) (node (node (node (lf 11208351879) (lf 3178845) (lf 11208351879) (lf 11208351879)) (node (lf 57728186064937) (lf 1134992876326158364) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510223439) (lf 8855419056655101018196) (lf 6510223439) (lf 6510223439)) (node (lf 111225344864161882050265136) (lf 1062950674377408560) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 82209907429028706310520840) (lf 1080971124630487086) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1515699) (lf 1080963973643681832) (lf 1515699) (lf 1515699)) (node (lf 134705007206549) (lf 107764958822456) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131113) (lf 1098986073835339836) (lf 8121131113) (lf 8121131113))) (node (node (lf 3825410069) (lf 7084387473004291375120) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 9150449847353957941294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 107761266720776) (lf 51133398294557) (lf 51133398294557)) (lf 974943)) (node (node (lf 221199) (lf 6863008534118911098904) (lf 221199) (lf 221199)) (node (lf 1035945575395639430) (lf 1080966172667281466) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 990873288056373268) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490079))) (node (node (node (lf 9664798854) (lf 3342691) (lf 9664798854) (lf 9664798854)) (node (lf 1053944579064422538) (lf 8855274910680699322396) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 132505178595473) (lf 1080983764853325914) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 134153572876336) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155217544) (lf 119859854442586) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 2007189) (lf 1080969471201902632) (lf 2007189) (lf 2007189)) (node (lf 1108007568553853078) (lf 114362363404368) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 990906280384888912) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 1116971880478769168) (lf 6107144219) (lf 6107144219)) (node (lf 16980091067) (lf 9150566940944269787182) (lf 16980091067) (lf 16980091067)) (node (lf 105181121531399715726983196) (lf 8560136001704948105224) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 9445859000902036996286)) (node (node (lf 1564815) (lf 7822284261949826400280) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385855918146) (lf 954868680561950784) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7181262891) (lf 828753594659766310) (lf 7181262891) (lf 7181262891)) (lf 3227955))) (node (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 927827291588378652) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 120410953392339) (lf 860285395295158292) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 891820490304831538) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944596496389) (lf 6420169578360718196752) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 116554675683368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120868889) (lf 1004413780866187334) (lf 8120868889) (lf 8120868889)) (node (lf 68727329366109) (lf 8560280153176907939914) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 6420169582758764707864) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 9150449851752004452406) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 8707854069482969071624) (lf 1827035) (lf 1827035)) (lf 17249018049)) (node (node (lf 12953329821) (lf 927825092565123096) (lf 12953329821) (lf 12953329821)) (node (lf 51132458688525) (lf 113256140750924) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408036) (lf 1044942876830400550) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473729)))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 1597579) (lf 1597579)) (node (lf 100067236438150) (lf 9298275989428408090648) (lf 100067236438150) (lf 100067236438150)) (node (lf 131405532717199) (lf 1135043453861691468) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 107764085309488) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 107212585041944) (lf 13892722831) (lf 13892722831)) (node (lf 11216124826914795094032) (lf 954858784151683112) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 64327135158293) (lf 122608163455024) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798647) (lf 8560226100085774745656) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893319) (lf 7084333429808762830864) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184537) (lf 7822239238048180518958) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029675210) (lf 747672308155727880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139104127525053)) (node (node (lf 121506572181645) (lf 1080947480969150488) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 8855301948771138011194) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1044942875085570060) (lf 7047274567) (lf 7047274567)) (lf 3522833))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 89464347826477860678582280) (lf 7822203199355556839452) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 53331750412305) (lf 1117009263874277460) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 945859281344233520) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 1080969471201927232) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685041813) (lf 102259682132008) (lf 12685041813) (lf 12685041813)) (node (lf 1098999269653364884) (lf 107764958855228) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950943288) (lf 8707854098070271393852) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715094462601) (lf 7600923328666862616592) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222026781) (lf 1080959575597350958) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767885) (lf 1062924286098276360) (lf 53332555767885) (lf 53332555767885)) (lf 2105583)) (node (node (lf 1319067) (lf 7896026202248525037592) (lf 1319067) (lf 1319067)) (node (lf 5436399625) (lf 9298276008120105762874) (lf 5436399625) (lf 5436399625)) (node (lf 66528037642281) (lf 882806691966943252) (lf 66528037642281) (lf 66528037642281)) (lf 3162411))) (node (node (node (lf 2885787659) (lf 3309933) (lf 2885787659) (lf 2885787659)) (node (lf 12684976269) (lf 864776896805077020) (lf 12684976269) (lf 12684976269)) (node (lf 131955422773392) (lf 1135039055815114848) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577896691) (lf 990906273405468720) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 5756068777307456864272) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 117653516156968) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839167513) (lf 122609640964178) (lf 5839167513) (lf 5839167513)) (node (lf 16980599027) (lf 990907379896516690) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 954842292282884112) (lf 12550643867) (lf 12550643867)) (node (lf 12953559197) (lf 9150666020136072118318) (lf 12953559197) (lf 12953559197)) (node (lf 139103053717661) (lf 909834885995773960) (lf 139103053717661) (lf 139103053717661)) (lf 8658067553)) (node (node (lf 2214830105) (lf 9150449835259330035736) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 963875879816708160) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 990883183661023270) (lf 15906726059) (lf 15906726059)) (lf 3424567))) (node (node (node (lf 9887797112474035109892) (lf 3449251) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 8855392004271011168284) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 107762072412180) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936101522781798484) (lf 1098986073164251186) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981044251920580612) (lf 702640713149677584) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023607) (lf 117654187327528) (lf 66524816023607) (lf 66524816023607)) (node (lf 991257) (lf 1062963868517261392) (lf 991257) (lf 991257)) (lf 114852675792889672658419804)) (node (node (lf 85837127663781805736280076) (lf 702645109854011416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222010417) (lf 7896161326730020814902) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 828739301008605196) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 864779649611399312) (lf 954846690329395224) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 59928820162573) (lf 116554675683404) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788193594314358860) (lf 8707854085975643488294) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3162439)))) (node (node (node (node (lf 1409392645) (lf 3277139) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 864776894657396764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125297806) (lf 981897974907617358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 846777889042399280) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 107214061027368) (lf 13892706439) (lf 13892706439)) (node (lf 12550856883) (lf 1116988373152940072) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045589) (lf 114362027737136) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 9003074058645175894072) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 7895990169053459496976) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 9150422825756193669166) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 7674593206973476683784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445872513899808129212)) (node (node (lf 8117288054694580748428) (lf 7084333434206809341976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 1080966172667117626) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 765693303735009300) (lf 16577798375) (lf 16577798375)) (lf 3293461))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736881380117200906) (lf 9297942725255005323292) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436448785) (lf 981902372954128470) (lf 5436448785) (lf 5436448785)) (node (lf 132507057856721) (lf 1098981670956531760) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697043081) (lf 136347495530563) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548473) (lf 1116994970222805032) (lf 1548473) (lf 1548473)) (node (lf 1761367) (lf 990895278490615868) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 1044943978355294278) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6789122479188201341064) (lf 8855301925681393827856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1423205656265465914) (lf 7896161322331974303790) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 53332555702301) (lf 882806691161636872) (lf 53332555702301) (lf 53332555702301)) (lf 2056431)) (node (node (lf 1826977) (lf 9297978751853001097240) (lf 1826977) (lf 1826977)) (node (lf 860241) (lf 981890277923455040) (lf 860241) (lf 860241)) (node (lf 136355549880550) (lf 909834886801080340) (lf 136355549880550) (lf 136355549880550)) (lf 3309867))) (node (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 1941693) (lf 927827290380402716) (lf 1941693) (lf 1941693)) (node (lf 50033618231379) (lf 107764958429192) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 1062964968028782640) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 7084234350616960499728) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 136347495530536) (lf 101717107957927) (lf 101717107957927)) (node (lf 991319) (lf 127556503011423) (lf 991319) (lf 991319)) (node (lf 16846315739) (lf 1044956072983199836) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 9150548910053085855760) (lf 12550627467) (lf 12550627467)) (node (lf 2072765) (lf 837769591349788726) (lf 2072765) (lf 2072765)) (node (lf 138553297944732) (lf 1044942874817134600) (lf 138553297944732) (lf 138553297944732)) (lf 8658034753)) (node (node (lf 2214797329) (lf 963853888912982040) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173398212802) (lf 9298140903429819285568) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 7674674288259443916838) (lf 16846250155) (lf 16846250155)) (lf 3506491))) (node (node (node (lf 10537246859) (lf 3375485) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 981870487116922908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 990873288258060308) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114419) (lf 8560136028093227171896) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876947) (lf 819734300642836496) (lf 10268876947) (lf 10268876947)) (node (lf 35737953443865) (lf 119853210615848) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357961242) (lf 1099008066416705644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792886373586534460)) (node (node (lf 103914386186389) (lf 8855139800492854706200) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268019740704) (lf 963870382258569270) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106994141370981130044981282) (lf 1044912086343614476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 1368103) (lf 963853889584152600) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 981902372551442508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980517101) (lf 936842186350526506) (lf 16980517101) (lf 16980517101)) (lf 3424585))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 9150566928849641881624) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300615) (lf 1117012562409111628) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 936856486041747498) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973575) (lf 3359103) (lf 1140973575) (lf 1140973575)) (node (lf 62126769446959) (lf 9150666010240467468316) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206034056095482002) (lf 107763280371750) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 936856486981271608) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108525703317) (lf 954842291477217296) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526455) (lf 136347495694376) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139083) (lf 8117197971152999383048) (lf 138003542139083) (lf 138003542139083)) (lf 141304224719085)) (node (node (lf 88521223348365) (lf 837753097467265048) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 1116992771199860790) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925315) (lf 8560117989505461846028) (lf 1925315) (lf 1925315)) (lf 3244301))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 85768349745180) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412365) (lf 8855401042256591503444) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722499121) (lf 945857082320945200) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398541) (lf 136347495235619) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602945163411) (lf 927841584031383592) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 107764958773298) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 990899682778251324) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 7084369458605781860368) (lf 1253401) (lf 1253401)) (node (lf 138001260044443) (lf 8043645202929371578414) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 801715503818473480) (lf 53332555816989) (lf 53332555816989)) (lf 1007727)) (node (node (lf 270363) (lf 8855220865286147522584) (lf 270363) (lf 270363)) (node (lf 1035945575865442498) (lf 9298113878533520130106) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 846758097833033748) (lf 16577781959) (lf 16577781959)) (lf 3522845))) (node (node (node (lf 84122371432583) (lf 3228003) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772115115) (lf 837755297698627612) (lf 15772115115) (lf 15772115115)) (node (lf 6510223377) (lf 9150666042126304673878) (lf 6510223377) (lf 6510223377)) (node (lf 1153054011731837136) (lf 120959433146416) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 936828446616682632) (lf 117660831187030) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548437) (lf 963875879145439272) (lf 1548437) (lf 1548437)) (node (lf 1108007568553951430) (lf 111063828521034) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 1044946177378549834) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 828750302635262088) (lf 981863889644388368) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12685107357) (lf 963865984212058158) (lf 12685107357) (lf 12685107357)) (node (lf 68725718491165) (lf 882808890184925192) (lf 68725718491165) (lf 68725718491165)) (lf 2023615)) (node (node (lf 1237135) (lf 9150422813661565763608) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 927847082797678656) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1062957274131955732) (lf 1925227) (lf 1925227)) (lf 3244337))) (node (node (node (lf 11476885643) (lf 3228021) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 1080949679992700956) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438002440724053245970) (lf 107764958461964) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 1099005860212703280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 9150269686876188377104) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1117005965339246632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510256153) (lf 134153573490804) (lf 6510256153) (lf 6510256153)) (node (lf 9298289549712696230074) (lf 1099008064604766316) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569883) (lf 9150666003643397701648) (lf 51131384569883) (lf 51131384569883)) (node (lf 516151) (lf 7896071254737473241142) (lf 516151) (lf 516151)) (node (lf 778331) (lf 8707800026287440527368) (lf 778331) (lf 778331)) (lf 17249050865)) (node (node (lf 6510092321) (lf 1134990677303197720) (lf 6510092321) (lf 6510092321)) (node (lf 59928820162635) (lf 9298239982621621616704) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478797) (lf 8560136018197622521894) (lf 68726792478797) (lf 68726792478797)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1134990677303361560) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858267791) (lf 138546787385420) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 8707854088174666743850) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 83567984271384) (lf 9731956875) (lf 9731956875)) (node (lf 62125695639569) (lf 837765192095219752) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704933397) (lf 122608701227050) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 1062957276547874872) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 1116971880478474256) (lf 3691192343) (lf 3691192343)) (node (lf 12953526425) (lf 1135043453861691432) (lf 12953526425) (lf 12953526425)) (node (lf 120410684874907) (lf 882786899952041992) (lf 120410684874907) (lf 120410684874907)) (lf 141304224522429)) (node (node (lf 121506840682637) (lf 954846689523728408) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 864793388137316410) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 936856484028481548) (lf 7852597349) (lf 7852597349)) (lf 3375377))) (node (node (node (lf 13355835527) (lf 3244381) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 6862972507520915324956) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965263) (lf 9150566961834990714964) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 1098979471933243440) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 105558217064483) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416606357) (lf 1116992771199516712) (lf 12416606357) (lf 12416606357)) (node (lf 134704470204565) (lf 107764488331320) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 8117459208518689669180) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825410057) (lf 837748700628860944) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150619963546) (lf 9298023799943902789678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 936823494652854280) (lf 68725718605901) (lf 68725718605901)) (lf 115457138689183988937637950)) (node (node (lf 778267) (lf 7084369463003828371480) (lf 778267) (lf 778267)) (node (lf 8486466157489704943750) (lf 1116994970223116346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 1044916484390125588) (lf 1908841) (lf 1908841)) (lf 3211559))) (node (node (node (lf 10201669766) (lf 3178861) (lf 10201669766) (lf 10201669766)) (node (lf 1548459) (lf 9150422815860589019164) (lf 1548459) (lf 1548459)) (node (lf 16107839694) (lf 1117012562409160794) (lf 16107839694) (lf 16107839694)) (node (lf 7852679251) (lf 936857579513495600) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 1117012567442522202) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675520901268) (lf 1116998268757737512) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9076798001593970114710) (lf 122609506746448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 1044949475913433168) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 1134986279256686608) (lf 6107389979) (lf 6107389979)) (node (lf 1581245) (lf 1080959575597514798) (lf 1581245) (lf 1581245)) (node (lf 139103053766869) (lf 8707709954294892953608) (lf 139103053766869) (lf 139103053766869)) (lf 2105473)) (node (node (lf 1826959) (lf 7896071238244798824472) (lf 1826959) (lf 1826959)) (node (lf 99740291179273090748661770) (lf 8855392024062220468288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 846767993437683750) (lf 16040960235) (lf 16040960235)) (lf 3309875))) (node (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 9150512887853136592924) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605092925651) (lf 1004403881905946644) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681444) (lf 936856486578618418) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 46731190542357) (lf 6862891436130552741904) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 1080980466318344232) (lf 1515577) (lf 1515577)) (node (lf 991329) (lf 1004423676470984774) (lf 991329) (lf 991329)) (node (lf 68727329366077) (lf 8707908158857985982556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 6715317487938654404632) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 9298023804341949300790) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 8707908112678497615880) (lf 1827031) (lf 1827031)) (lf 17248952513)) (node (node (lf 10805780625) (lf 8855364980474223640600) (lf 10805780625) (lf 10805780625)) (node (lf 59928551710733) (lf 1080977167783411788) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 1062957275339915302) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3506497)))) (node (node (node (node (lf 106662426919046) (lf 3162451) (lf 106662426919046) (lf 106662426919046)) (node (lf 126456052433063) (lf 783712100156768284) (lf 126456052433063) (lf 126456052433063)) (node (lf 131405532684431) (lf 954876377143345230) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 936846584397054000) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 1116999920173121560) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 963865983540641832) (lf 1466419) (lf 1466419)) (node (lf 7852499029) (lf 13154902064) (lf 7852499029) (lf 7852499029)) (node (lf 7986667575) (lf 8560280143281303289912) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282175639) (lf 783705505100316688) (lf 12282175639) (lf 12282175639)) (node (lf 1116998273120780440) (lf 7084387489496965791790) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8191345281055680184474) (lf 6789149491433807593480) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445872513900345131228)) (node (node (lf 121508719730837) (lf 1116976278524985368) (lf 121508719730837) (lf 121508719730837)) (node (lf 14228693186) (lf 9150449853951027707962) (lf 14228693186) (lf 14228693186)) (node (lf 7047274535) (lf 1062957273595084812) (lf 7047274535) (lf 7047274535)) (lf 3178773))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940896786848227336) (lf 783712103512260636) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 62127843434513) (lf 1135023662652194900) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 990895278289027120) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697059469) (lf 1080971125838446656) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466517) (lf 954865381221548072) (lf 1466517) (lf 1466517)) (node (lf 1098995421161226388) (lf 107764756766780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554793) (lf 8707908141265799938108) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88520954912905) (lf 7822284257551779889168) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311931) (lf 1116988373153185838) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057749) (lf 1098953083654111240) (lf 68725987057749) (lf 68725987057749)) (lf 2105567)) (node (node (lf 1319063) (lf 819738701508034584) (lf 1319063) (lf 1319063)) (node (lf 860231) (lf 927847081589702720) (lf 860231) (lf 860231)) (node (lf 7584161833) (lf 882808890990231572) (lf 7584161833) (lf 7584161833)) (lf 3195179))) (node (node (node (lf 5033271307) (lf 3342701) (lf 5033271307) (lf 5033271307)) (node (lf 15906349227) (lf 8855301932278463594524) (lf 15906349227) (lf 15906349227)) (node (lf 131955422773392) (lf 1135043453861691488) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846332147) (lf 1044949469739221040) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 684626310882066448) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508531) (lf 119852807847976) (lf 65424767508531) (lf 65424767508531)) (node (lf 794711) (lf 120959433171036) (lf 794711) (lf 794711)) (node (lf 16980599019) (lf 1044950575425060946) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 8855391997673941401616) (lf 14698127515) (lf 14698127515)) (node (lf 16980123837) (lf 9298239972726016966702) (lf 16980123837) (lf 16980123837)) (node (lf 138553297944788) (lf 936856483760046088) (lf 138553297944788) (lf 138553297944788)) (lf 8658067521)) (node (node (lf 2214830097) (lf 9298023787849274884120) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 9150548936441364922432) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 1044926379994775590) (lf 16040943819) (lf 16040943819)) (lf 3277113))) (node (node (node (lf 9887797112474236461060) (lf 3539321) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1071961176664260774) (lf 9298113862040845713436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133604958691475) (lf 122608701046804) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936103172250566740) (lf 882808893406150712) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046450943836164) (lf 8855139796094808195088) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772715033) (lf 1080981565829988392) (lf 31339772715033) (lf 31339772715033)) (node (lf 12691900407449786155032) (lf 990907373118521426) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 114852675792889672658419772)) (node (node (lf 85837127663780156267462668) (lf 7822122132363240767512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241712) (lf 954863183003811894) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942181) (lf 846753699786522636) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 319523) (lf 8855392002071987912728) (lf 319523) (lf 319523)) (node (lf 59929625468941) (lf 1080980466318344268) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091627) (lf 828755793683021866) (lf 139104396091627) (lf 139104396091627)) (lf 3211591)))) (node (node (node (node (lf 2617319431) (lf 3293523) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061863) (lf 85767007567900) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125265038) (lf 1080977167783559246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 107764488011824) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 107215269134376) (lf 13892968591) (lf 13892968591)) (node (lf 12282388627) (lf 1135002771930857512) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206611) (lf 115461539381296) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130743) (lf 891820490975920188) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 783705506442493968) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 9297996778346138517550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 8117315064743311228936) (lf 1810525) (lf 1810525)) (lf 9335178535360133824700)) (node (node (lf 8117414157133615939732) (lf 783709903146827800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5839118407) (lf 1116994970222952506) (lf 5839118407) (lf 5839118407)) (node (lf 15638257863) (lf 6567806583544469602324) (lf 15638257863) (lf 15638257863)) (lf 3424537))) (node (node (node (lf 1677860873) (lf 3490145) (lf 1677860873) (lf 1677860873)) (node (lf 12550791339) (lf 7084369465202851627036) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192781) (lf 9150566962934502342742) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 108864805060656) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114909770817677) (lf 963886881576763476) (lf 114909770817677) (lf 114909770817677)) (node (lf 16443220153) (lf 1135009369000722472) (lf 16443220153) (lf 16443220153)) (node (lf 5839151175) (lf 108864806051910) (lf 5839151175) (lf 5839151175)) (node (lf 141303956185273) (lf 1062958376864809030) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 720660063086346376) (lf 9150449830861283524624) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1423205656064114716) (lf 954858784957300782) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725987057693) (lf 7674674271766769500168) (lf 68725987057693) (lf 68725987057693)) (lf 2056415)) (node (node (lf 1269911) (lf 7084387477402337886232) (lf 1269911) (lf 1269911)) (node (lf 663561) (lf 105559559340096) (lf 663561) (lf 663561)) (node (lf 136355549880550) (lf 936856484565352468) (lf 136355549880550) (lf 136355549880550)) (lf 3326251))) (node (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 1941645) (lf 954848888547278876) (lf 1941645) (lf 1941645)) (node (lf 63228026200147) (lf 107761267105800) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 1098993765584617520) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 684626313297985552) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 138546787221544) (lf 101717107957911) (lf 101717107957911)) (node (lf 712729) (lf 127558315704424) (lf 712729) (lf 712729)) (node (lf 16846315707) (lf 1062970471492714588) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 981863890047156240) (lf 14698111115) (lf 14698111115)) (node (lf 16980091037) (lf 9150422830154240180278) (lf 16980091037) (lf 16980091037)) (node (lf 1135028616763703452) (lf 1062957273326649352) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8657969249)) (node (node (lf 4362346521) (lf 981868287690899480) (lf 4362346521) (lf 4362346521)) (node (lf 981897982089117834) (lf 1080969471202164800) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 8117396146029278461990) (lf 15772246187) (lf 15772246187)) (lf 3522875))) (node (node (node (lf 10537279629) (lf 3391869) (lf 10537279629) (lf 10537279629)) (node (lf 35737416622121) (lf 9298140883638609985564) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206034056162730178) (lf 1004423673115541524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 8707709980683172020280) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108257235091) (lf 837748699420753936) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524816023593) (lf 1080983764853276712) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608357357895706) (lf 5460866824533992112136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067245805)) (node (node (lf 121506572230805) (lf 9150287705672744402968) (lf 121506572230805) (lf 121506572230805)) (node (lf 869299194305118368) (lf 9150548930943806783542) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925351) (lf 882803392895139852) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 30239724216359) (lf 8855401009271242670104) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 117654187327564) (lf 1695823) (lf 1695823)) (node (lf 138554573168874) (lf 990885382684278826) (lf 138554573168874) (lf 138554573168874)) (lf 3162443))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 9298140881439586730008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405666967755) (lf 1135026961187029068) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449927727) (lf 1044942877098836010) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154255887) (lf 3383707) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688721) (lf 9298239962830412316700) (lf 62125695688721) (lf 62125695688721)) (node (lf 1744981) (lf 122608701194278) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 945863686236028984) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295441557) (lf 963849490866176016) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 138546787385384) (lf 12416639129) (lf 12416639129)) (node (lf 121510733373595) (lf 8559919828922833928200) (lf 121510733373595) (lf 121510733373595)) (lf 141304224719069)) (node (node (lf 103914654638229) (lf 864774695634141208) (lf 103914654638229) (lf 103914654638229)) (node (lf 581699) (lf 1135007169977778230) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 882808890453360652) (lf 1990851) (lf 1990851)) (lf 3260685))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 1080949679992406044) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434573) (lf 9150548947436481200212) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 990893079265738800) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398537) (lf 136347495456808) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213598867) (lf 954863182198259752) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 107764085678130) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 1044942878306795580) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 819734302119346192) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 864786792409727022) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294605) (lf 828737101985349640) (lf 51133398294605) (lf 51133398294605)) (lf 1007711)) (node (node (lf 270351) (lf 9150368770466037219352) (lf 270351) (lf 270351)) (node (lf 963883583311200390) (lf 963872581281824826) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781927) (lf 107762072027156) (lf 16577781927) (lf 16577781927)) (lf 3359007))) (node (node (node (lf 83572548509830) (lf 3260771) (lf 83572548509830) (lf 83572548509830)) (node (lf 15771984011) (lf 7822257242551085383708) (lf 15771984011) (lf 15771984011)) (node (lf 7583965201) (lf 9298239994716249522262) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 127556503011376) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155233932) (lf 1117010368419266646) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 2007229) (lf 981890277923356712) (lf 2007229) (lf 2007229)) (node (lf 999917328870719638) (lf 122609104093258) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315186360) (lf 1062960575888064586) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1269787) (lf 79171280273424) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 9150548926545760272430) (lf 16980091067) (lf 16980091067)) (node (lf 105181121531399715726983244) (lf 7674692286165279014920) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1958111)) (node (node (lf 1564823) (lf 9297996766251510611992) (lf 1564823) (lf 1564823)) (node (lf 50033081294923) (lf 9150512907644345892928) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742795) (lf 1098986071150985236) (lf 7315742795) (lf 7315742795)) (lf 3162419))) (node (node (node (lf 13624369291) (lf 3277173) (lf 13624369291) (lf 13624369291)) (node (lf 26941189349391) (lf 1116978477548535836) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438020455122562727954) (lf 107761535541260) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 1099008059235991600) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 9297843639466133225488) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 963886874261880872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991317) (lf 134153572876383) (lf 991317) (lf 991317)) (node (lf 2072701) (lf 8117504250012521594950) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 9298239956233342550032) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 864791190456238134) (lf 516143) (lf 516143)) (node (lf 778327) (lf 9002947931467330224136) (lf 778327) (lf 778327)) (lf 17249050817)) (node (node (lf 10805813401) (lf 7822347312344609701912) (lf 10805813401) (lf 10805813401)) (node (lf 44535388921869) (lf 9298276011418640646208) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930661) (lf 909834888009039910) (lf 68727060930661) (lf 68727060930661)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 9150666008041444212760) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405532717255) (lf 1117024657037197388) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 828760191729549360) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 83567984533528) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446929) (lf 864786790262095912) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045651) (lf 105015708942384) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 1098986073566904376) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 1134986279256391696) (lf 3691175955) (lf 3691175955)) (node (lf 16711688377) (lf 6863008546213539004462) (lf 16711688377) (lf 16711688377)) (node (lf 138003407855771) (lf 8117233999950018412552) (lf 138003407855771) (lf 138003407855771)) (lf 139104664527069)) (node (node (lf 121508719763613) (lf 963853888912687128) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630403) (lf 7822284280641524072506) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 945863683283238924) (lf 7852630117) (lf 7852630117)) (lf 3457297))) (node (node (node (lf 11208417415) (lf 3277149) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 7084333436405832597532) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465169) (lf 9298140914424935563348) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 107764756480048) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 105558217089088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443187379) (lf 1135007169977434152) (lf 16443187379) (lf 16443187379)) (node (lf 1098999269653364932) (lf 122608701341752) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131065) (lf 8560226102284798001212) (lf 8121131065) (lf 8121131065))) (node (node (lf 84626873552489231146975240) (lf 9297996761853464100880) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 954858784151928878) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398229021) (lf 990866690986606600) (lf 51133398229021) (lf 51133398229021)) (lf 2105595)) (node (node (lf 778263) (lf 819738700165857304) (lf 778263) (lf 778263)) (node (lf 663623) (lf 1135009369001033786) (lf 663623) (lf 663623)) (node (lf 66528037642343) (lf 882803393432010772) (lf 66528037642343) (lf 66528037642343)) (lf 3227943))) (node (node (node (lf 10201727113) (lf 3244397) (lf 10201727113) (lf 10201727113)) (node (lf 1400973) (lf 864776895462899740) (lf 1400973) (lf 1400973)) (node (lf 14027440272) (lf 1135026961187078234) (lf 14027440272) (lf 14027440272)) (node (lf 7852679219) (lf 990902974870536240) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 136352529055840) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 1135012667535654952) (lf 1499191) (lf 1499191)) (node (lf 6510272597) (lf 115461875818578) (lf 6510272597) (lf 6510272597)) (node (lf 8389615675) (lf 1062963874422947920) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 7822347307946563190800) (lf 10537361555) (lf 10537361555)) (node (lf 12953559197) (lf 1116988373153349678) (lf 12953559197) (lf 12953559197)) (node (lf 121510733455517) (lf 9002857859474782650376) (lf 121510733455517) (lf 121510733455517)) (lf 8658067577)) (node (node (lf 8191210140627507527822) (lf 864774697781821464) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 9150539929242110165056) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 107763279986726) (lf 16846266603) (lf 16846266603)) (lf 3326259))) (node (node (node (lf 42333143965709) (lf 3408249) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 8043735265026314502172) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211795902611) (lf 1004406080929234964) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681428) (lf 1044942877635706930) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 46731190509573) (lf 7084252365015470014480) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558569) (lf 1117009263874179112) (lf 35737953558569) (lf 35737953558569)) (node (lf 794649) (lf 1099000918181838922) (lf 794649) (lf 794649)) (node (lf 68727329235005) (lf 9003056064037875679324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127537679366701088780) (lf 6862891440528599253016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 954863182198439990) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 666609713886167052) (lf 1827023) (lf 1827023)) (lf 1157563659344281792)) (node (node (lf 12953329817) (lf 9150512885654113337368) (lf 12953329817) (lf 12953329817)) (node (lf 59929625501773) (lf 963886874261880908) (lf 59929625501773) (lf 59929625501773)) (node (lf 13429788193594314408012) (lf 1098986072358944806) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3522881)))) (node (node (node (node (lf 872488965) (lf 3195219) (lf 872488965) (lf 872488965)) (node (lf 126455515504774) (lf 819740897712603164) (lf 126455515504774) (lf 126455515504774)) (node (lf 8781650092566125297862) (lf 963883576398102606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 990889780730806320) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 85767007526940) (lf 13892706443) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 95663954444328) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6241820693) (lf 13154115632) (lf 6241820693) (lf 6241820693)) (node (lf 16712130803) (lf 8707854095871248138296) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429659287) (lf 7600842263873569800208) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 7822257252446690033710) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 6936723444023752441864) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345131196)) (node (node (lf 121508719730829) (lf 1134990677302902808) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614018) (lf 9298023806540972556346) (lf 1614018) (lf 1614018)) (node (lf 6912794663) (lf 1098986070614114316) (lf 6912794663) (lf 6912794663)) (lf 3227925))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8855220867485170778140) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 9150666041026793046100) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 1044938474622779440) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059465) (lf 1116998268757737507) (lf 114908697059465) (lf 114908697059465)) (node (lf 2007219) (lf 102261024309288) (lf 2007219) (lf 2007219)) (node (lf 9003002017000365523092) (lf 122608701374524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775456441) (lf 9003056046445689634876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101715094446217) (lf 7896071233846752313360) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860061) (lf 927837187193028654) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 882803392626704392) (lf 53332555767837) (lf 53332555767837)) (lf 2105535)) (node (node (lf 1319055) (lf 8855256894083166552088) (lf 1319055) (lf 1319055)) (node (lf 581641) (lf 954868679756578880) (lf 581641) (lf 581641)) (node (lf 8121032745) (lf 8117414150532183326740) (lf 8121032745) (lf 8121032745)) (lf 3244331))) (node (node (node (lf 5033517067) (lf 3285391) (lf 5033517067) (lf 5033517067)) (node (lf 15906201741) (lf 9150449837458353291292) (lf 15906201741) (lf 15906201741)) (node (lf 16107839632) (lf 13154902111) (lf 16107839632) (lf 16107839632)) (node (lf 16443662547) (lf 1062963868517138480) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 6420151563962208682000) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 6443073576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120967255) (lf 122610312052828) (lf 8120967255) (lf 8120967255)) (node (lf 16980599003) (lf 1062964973934575698) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 963849491537641488) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472861) (lf 9298276001523035996206) (lf 139101174472861) (lf 139101174472861)) (node (lf 121510666338460) (lf 945863683014803464) (lf 121510666338460) (lf 121510666338460)) (lf 8658034801)) (node (node (lf 4362346525) (lf 927825091357147160) (lf 4362346525) (lf 4362346525)) (node (lf 129206509461643) (lf 981890278326222912) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 6936804525309719674918) (lf 16040943787) (lf 16040943787)) (lf 3359035))) (node (node (node (lf 86321394720907) (lf 3187075) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 963856088607408156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 1004413777510744084) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 7748479288848530505784) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981046451145187332) (lf 9297861653864642740240) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136297) (lf 1117010363385823272) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 1062964968028889170) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 85837127663781805736230924) (lf 7895909108658213191704) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 8855392018564662329398) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 107761535156236) (lf 942183) (lf 942183)) (lf 3260675)) (node (node (lf 352291) (lf 9150539907251877609496) (lf 352291) (lf 352291)) (node (lf 12249124504285802504266) (lf 1117009263874179148) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16175177963) (lf 846770192460939306) (lf 16175177963) (lf 16175177963)) (lf 3227975)))) (node (node (node (node (lf 4764803079) (lf 3342675) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 954848888546983964) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092016033906830) (lf 1117005965339394126) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 891813885987192880) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 116553870016547) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 837769590141796392) (lf 16308953267) (lf 16308953267)) (node (lf 121510330785941) (lf 127556167467056) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 909834889485434940) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 8855220860888101011472) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 864786791067549742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 8560036922513145774088) (lf 53332555817045) (lf 53332555817045)) (lf 9445872510601273245884)) (node (node (lf 8117414157133615939724) (lf 7822203197156533583896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768159698950) (lf 1135009369000869946) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 882798995385434132) (lf 15638257831) (lf 15638257831)) (lf 3375389))) (node (node (node (lf 2751602697) (lf 3514795) (lf 2751602697) (lf 2751602697)) (node (lf 11745452171) (lf 819740899189112860) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395921) (lf 1080981565830070358) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419314385) (lf 111063828348976) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114909770817673) (lf 116554675683363) (lf 114909770817673) (lf 114909770817673)) (node (lf 1515669) (lf 105558217064488) (lf 1515669) (lf 1515669)) (node (lf 135804116164807) (lf 108864805265478) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 1098987173883838534) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828750302635278484) (lf 9298023783451228373008) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1423205656265465884) (lf 8855392014166615818286) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68725718556749) (lf 8117396129536604045320) (lf 68725718556749) (lf 68725718556749)) (lf 2056383)) (node (node (lf 1269903) (lf 837753098675372056) (lf 1269903) (lf 1269903)) (node (lf 7047094281) (lf 1080969471202000960) (lf 7047094281) (lf 7047094281)) (node (lf 16108036326) (lf 945863683820109844) (lf 16108036326) (lf 16108036326)) (lf 3359023))) (node (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 15906349197) (lf 963856087936237596) (lf 15906349197) (lf 15906349197)) (node (lf 63228026216531) (lf 122608700948488) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 1044956066809086000) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 7822104113566684741648) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 954876376337989672) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885273) (lf 129755526979692) (lf 8120885273) (lf 8120885273)) (node (lf 16846250203) (lf 1098999268511744092) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 8855419019271705673744) (lf 14698373275) (lf 14698373275)) (node (lf 16980091037) (lf 864791189114060854) (lf 16980091037) (lf 16980091037)) (node (lf 138553297895580) (lf 1098986070345678856) (lf 138553297895580) (lf 138553297895580)) (lf 8657969217)) (node (node (lf 6509830169) (lf 83569326784536) (lf 6509830169) (lf 6509830169)) (node (lf 1053955576127045770) (lf 1116998268757999680) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 8560118003799113007142) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178813))) (node (node (node (lf 85771571798154) (lf 3416479) (lf 85771571798154) (lf 85771571798154)) (node (lf 26941189333009) (lf 1080949679992864796) (lf 26941189333009) (lf 26941189333009)) (node (lf 8043744303020015894674) (lf 1062930883168428052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549875) (lf 9002857885863061717048) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312403) (lf 864770297587630096) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023577) (lf 1117012562409111592) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439179) (lf 6789032397843495747592) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245789)) (node (node (lf 103914386186381) (lf 9297861658262689251352) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 981884780768084022) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 6936804511016068513804) (lf 1990887) (lf 1990887)) (lf 3326211)) (node (node (lf 30239321546759) (lf 9150548914451132366872) (lf 30239321546759) (lf 30239321546759)) (node (lf 100948774286038799349235726) (lf 1080981565829988428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1098971775351783466) (lf 1957999) (lf 1957999)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p31535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe021bec36906f9146e2b5851a8a2f15ac28b45158ad6145228cc56b0a313bf61c88efc9feb0e3c7fa4fef86163fba7e6c3931f993e8e0f58fa29e5315b47944f3386da3cca807c6110c8d403606682971f2a03d2805c8630ce11e76439879c84ef084c10c85a304ed402613980990122011a3d8c8730f611f4e43987d2a00f3c7414b50059c561bb471650038c221902800c23d064d3ffe0f680c89ffb00ec6944ffb83de0e0a7fcc79b10d13fde0158ff1042d19260ae86489feb00cc2d483ac9fe71b6436982a89fe3026404a80149fdf0db434e811505cd35e66d58e3502ce35e27f6c48b093236fa240c39309013fae24c8d989fd30dbc0488f229fcf075c1998fe5829205c27f1c4931da53f862498ed49fbf057404681ce8f4b1fc43d24fdd83da04ea688c6d90651343e2cf85c09a0f18343058588935b0db408a82e290e321cc4384983935a341c4c382f31305341e17f82f9154126b618082f705fa26b2682c07d034134066a58d0702ce344267ecd011a0a05ac0b68cfc9a0b343c0b38d049a17167c2de4d019a1634040b48d48955b371c2468ed88903198c24049b9955a26e27edc15100f606627ecc7650bf61c5a240c0e109013f5e1c885dd0b110cae1b5832a9fab06cc0de813a96d7009c02347bd8fc61ef2556cb6b05f60bc45564b6b959a0bd45b54fd392fa28a417a8a42937326e44ca82ef13a53f4606c84829f9f009c10c4fcd8ad615b423e4fcb8b4e168c3a54fc9847a0ca214bc1f9052d3f1e0f3813a9f8b1b641954fc39782299c1998b9c9eb71d947ad4fc18ece0e027dfc39309013ef62fc85889f770ba408a811d00993ee62cf82149f6f0da40f7835107013ed6043826e865b0dac1964fb386d61b641964fb183d201f4063427986de09e27d7c36903d60df27d6c2751f57186430a85889f5307dc029823a9f4f36446ca83e91b1533fe1f883e71d85029e3d987828147029c69380a31ae5029e05280a719fd368e6d181291a4d3e9639c872f0d8d3c563a886f69e0b045c2644edd8712172c78a87b6908b0fac76e47bf836606f409e47b783ee015c11d47a7836606f40a1479b90661e6a3c7c3010ce11a462be857f0dc909b62d48f04821f11240f1875d0ac618141b38087062e20d441d888710ba1e9c3df88850f1e216c136826f015a02bc316862f046e165400e8053002e17242c5823b0f761edc419886b0ef621143d7800b0af60824087869103621cb40a386cb065909b63028367050e021c1364fa386ae3e863b383829f3f1d541bb4f9d8ac61d7422485709f3707c41c1471f80fa01ec38f802b00293d060298f409f33163c37685f09f2f193c24c80cd01e60a5c7cac0cb0f293e4e7bd87630e953e461c7856f0ada0eb27c7c6b70d7a1d2a3e3c0570471032e43b87c6818b032c0db80c49f1b0a041458912828b162433b85fc828305040da81449f17041c25c4f8981c2121216cc36505b13e1e00b8d8c9ebf0d847af42a5802a3c2c15282e69f0b017c1ee4f83910e1efa7c0c5630ae205bc7bfc8370f4321fc3d04f7d822e050a42cc75d0ac6180c201862f101721644054f7b8daa1b4c2c44f7983e202440644f7780be0f7a7b6cecf1eda3b027bac5d907b61b6c2c4438586d20e127b9c6bb0b793dc636b85510e353dbe0a584fc9edb0fb46c64f6b8c0a0a04317441b8ade027420d4f6980be0f827b3c6db08e2145a7b2c35f0e393d8e2b181e51ebe15c47b0c7ed107b20fc41e4f5f83ca0dea7aec36b0dc23d6e305874a9eb315ac1b586e30e953d5e34187189eab02440d1c1f1018106860d081b303453cfe2bd8f3f0be13d4e17d82f516bd3d460f681429e9f01942c0857d04963d360ab80149e9702ec0254f498c2219127a3c0bb00fd1b2636c874a8d8b1b2439886c49e8b1d9438a4f438dd60fd42f84f41802e0fcc05180709e7f213443b88429e7b1bac24d86729e77171c2f64f398b9217b279bc1e7027d213e435884e9e6b1bb43394f338d4e04841734f318c3e11421cbc013072d3cbe09a8131039d3cb631c86330e953cae24980cf01e93ca6353812109911e6642b87988ffb1ff443b87829e4f1ad435c874a80eb05a41fa80749e4b183c3224f238c2209e2324c6d70a2d17ce1c88f2285bf167c16f85ef805e08622b9c5f30ae617ba321c6430e661922791c5dd00d20f7a790c6e106513c7e06a80d3039d3c763e3887710c5106e30d841a9e370dbc13b4ef38ade186c20f471f82f2061403d81cf01a63bca38ec71d0e5e1c7a779c07f002a05e40c28ef29e330454183813a9c0715bc20d4859910e21623f9c8770ff91dce3b987f287330e341cc47b390ee1eca40dc117039d1fd62e485c71c051de63bc881a8eeb1dd43fa4f17900221ac40c4f15879a1df43dd47ad90f21eb21ccc4ad073109ce1b78272900b0e341cb477d8efa2012789c7cb10d61eda788c83b1e1f21743c74f0d8236047c00a4f0b823a046400a4f098226044400a438386d20e0a783c087050602ba782c03304313c0e3eb888710f50de61b083789e0306d40de819e9803278c60584d918013bfe0f3811502853bf60a8815507c13bee74183ed1d193be60db81bf033d3bde39b872f02a60caa75aceb50c4a188471b4eb59c72189c75a442d8872110c2168bea92a310dc21d842312a13bd60158ef3805e073a778c1e506ed) (ReplayFast.packedGroup 6 0x5ca86ec23f1e35436e0df8518a1b311ac794508d8682423280fc09d203d1dee3bd87baa1af1b84122832ca1ab3ed400a50d3837e0322868c5fb0c8940be0f2902ea19f023406350cd82be0caa076c0ed02dd432e4138836a1930de40b990c78f461fb2849c08901593e3630180891f194236849823d070606cc0db908ca18b1cec82f50c383d200540a780f9033143063b68f9aa10f052484350bf829e054400a50bd822e132a843c337210d3e860f88fa0a177209c40650158b6a00fc80a50b98e621ce438d50b78f16215285ac755066a418a859c69f0e9542c61e384018c12100232ec65d0e9542be0f590ad8eda0e0a855cefd083d42a63998278a11f054c84750a79c8a0fac71f50a583ce050a851c46b0a2e1ce426450a18bc2098284fc0870c0a3e3284ec23d20be06fc7d9509b82920ccc0b9509986721d541bc460783aa425c19b8606a12f14f484ac7530ae1424e11e872f0e660cb40df905ea12320ec42b8f0f106a3e0c14680870c0a3dac43b8227015d043e143810ea11f08f4846d05f21171cec19650898292421e367831e903715b440d50858eaa4202841c76d0c8d42061bc86f920ff212c3f3507d81f2005283dc03d015d18c604081ab0c6141e62358f04a0031d748008f9ca0ef071409d50758da20f1c27e50739e160ba2838c08b080541be03c80148d27146c28c846b0abd181e367814906c614f43a981d90ac620d441b87d70f42212c18f831d02e205cc37c86f71e86014c2e4864f019a01bc2f6884d0f66032c4218239052e1a4c3038846a0db07b4060506b88920a3c8175069822a0b9a833c08908060ee431750658506021c831c379206e02b2153c6dd02ae0a9c19750618122417e11e8f1aa0bb2184316505b8df21e963d28882a0b30534368831ea0af053427e505581223ec2829c1b7038a04f2828c11505d1413e0138216a09b40042b8504b8b3e085a824c60f0126191c80c841ca08f16a41d55045829614c4821c6cd09f941060768170a07f1d042654631863e08dc78d462b8c621c84315503d83b215c281dc1d720731d7c1bc50378f221fb281ac0911e3540ce3b083789b5b05a46d6503181224082817c76106f23d867b08570a05b045409f502b90ae18ba814c1731efe15c2430c7ef10c1409e7da804aa04b15c442fc83d10bd408e048823d2043184478d501f8c363c6a80ec60904dd406e2cf8fcea03316742e050179fda392a80ac0af0f2618ba809c1c50285400637c8fdf909620da7e4c7bd0f553eee0f583849f6b008c01281ce8f531dec3d44fad83de0e127cfc0e502753e5e0d8872c9f1b02b431687938f2621827c0c60f08393dd600680469edf1b3442d4f638c1e191a7adc2791e4618642de4f578c2209d23eec7dd10813d0e37b858f0df1043e1b5810e854b0db41524f3d86da3eea783c36f1f593bc60fc8f969dbb07647c04aad9fda2ab203ac01b00e926e62c78f3c9113163c7a1488786c23d8a42cc43110b122161b5900090ff15ac7ef484587da211243ec6d51eb521e602b8edc90ef0d9c7da487386de3f22435c9831371219e1468f8c90bb0d847cf47c78b961f1a42dc5651edd20fe1c88f7490671d8c7ab437b86c20dea11dc1f7047508e60fb823887a30e241e8482983c23c1a2b8c5630ae108260fa8208840f07d4103426f86ce09ba1e6c38907990b5e1b282d684d70d9c135429983f20a623f8c3611de10dde1b0837686eb0d841ba4465871611921cfc387073d11861c5846088d30e2c23444638716118a27ec56509f910062b484008fdf1fc43f747dd8fe21f723c9c7f10f2506c641f81b08f4720fc3d14811907e20423f1c83f10511e4641f879080171f8c005478b8fc61e2a3e7c7e30f9d1dee419877a906320cc41848239066208a3c4c8330f112076419881c90af217442d480f90ba203a3fdc8730ff5212e43f887c904f21fc413480990fe20223ecc87f0fb1211e4438846904b221c41247d7910e1f5a3e8c8870fa1212642b8866905f215c417482190ae20823f0c8570fc11f5642b87d4905b21ac416480190d620023e2c86b0f891e1643587848f8721e43e1484390ee210a3b8c8770ee1205643b88148e5b22243964847910a1cb22bdc8470af5210e421857a8f57212c2bd47a9909215ea0d8c7ab03611dfe3d481b080171dfc005477b8ef6002a3bbc77700151dc63b8800aa02312a41ca431d86c60c7218fc363063d13ee2b284fa87ff15a41ff44038ad2100a1e7c389079d0f2e1c483ca88cf0e2c23346498ad61922688c36b1a213f061b48fc09e0b15b47824fc586d63f127e8c3931fa13ede1868fb69f3b078c7ce4f5f8ec23d7a3dbc5cb0f6d3e161c88f849f13198c7c44f6987223da27bbc3911eed3d9e2b58f669e470dbc7914f2186d63c8213ac36f04e909ee1b7827a883f15bc20f45138ad6144a1cac38d07290f761c883dc87b70e441ed44198ade106220bc56f082d10762b7841c85cb0db417242e986da0ba2175c36d05d511f61c9847c865f0dac197432986d60ca2193c36b064d12161c9848488ff0e4c23f43ab871e0eaa266c56d0999132e2b684ca899315b426442e386da0b8a173c36d05cd0eb61c783ac87530e3c1d443a5871e0e921d3c38f074d0f7e1c883de87c30e441f044838726120a262c56d0989131e2b684c686ff0da41bf438186d2)) (q (ReplayFast.packedGroup 6 0x15b43a1856b185a30f462688cd095e13647c48a0519520bac09b8b8105a232ba1e4c59503ea1aac24a858d071213e466991d718f20f243258c1e9fa715b42b78ff519db0ed46604c1f9086402a60cccdd0782317a536c02700990f262b6856f0792307c60c852509b229b408291ea98f315b42b591d898c733741e08c6323f20ed46764c6d98da31e41cc8cd71fa6331a637c56b0a5631ba7e9c3eb1f9a01b439e81bb038615ac66984f92376300c29a8537180e29841af819e98f33f3403681bb038615ac63e8c77033631e427c8fd3091229ba7e9cc7718fa3f3463c84f907d61cf48dd856b18df14dc6014c6d80da33740dd81c3059631f40cd8687039206ec3a182c7056e0b046378c6d05ce05b409f86b11fa547ee2788c18a3f315b42b791cea3ef1c3c2b584ab0aa947d60818558a3e7201425a51f18946475a8f7c58309091c463888558a3d715bc8f551ed884a10c44f049ed93ae10f44f651eb93d6135c4f751e1851e47828f4d07f0de9479e07991e59ff219ca8f1c109033947768ee857099bb201466e51e18ebe180c0f0843523bf40ac1bd51dd90be18ba815d02b0fd5476e83f86f6840f099410351d981b212128ebc56d0ad6475a7e6c6571f99475e06c847ea3ab06542ac51d38ad615bc8e8c5d107b5473e01483a6a39b29d42918a6ea3971b8c0af832ca3930ce419b89bca1031d543669080a14f429c6bb51c783de0c4c1c250478066411a7e2c3471f8947163b486c68d931d9436451c3819a193c0798f959f2a0a628e0c021040d46fe2df85c10c1e3e3a8dec59d075146ee22c851d0a2613e41f58bf0a37317441ef51b78bba0f828c5c5c707da0f348d9918b0bd946d605091b380aa0fb40384f2b8aaa05542af43cd80aa171c1e6479ba342059c434879b1e550f361f683cca23f1a9c88f51b18486056c19347a9840e0a4c3e287ae840313fc7e841ff83ea07fc10087a8a193075c86451af81a21944233400980120a628d6c7ef10e91eae14c87cf0f5546ae06587dea3531d6c1bd51a78b061a2a5adca3f16be0ccc5ad50b583c242d28cfc2ab19560ac46328cb3049e322464a8373190608741b78369233d4696008807ea347146c2ad51a189263cd63268f348ce31ab4338519f84ca2a3a8cec40508a1466e62d801718c9461e32b8fbe9907320c1b6836f1f72461a8ccc5830495465e02980551912463c6615187900a461c6415195857e04f27e4c5cb1f921eda8c3ccd922aa316c8c383b919791dfe3e9877ea32715f42fe4b7985de2de28c8c65701b212947df518f86d60dbc88ec5dd00d2092a25dc4bb17fa44744ed44bb8976300426b84df13bd46362be83dea2ef16348bb518b87fa027c79851778c9e45da8c4c73f038212842538516a30f0db41b791858b5200cc10d51838ba23da28c0c04922ff003403f517d880a17ca8bdc4ff1ed145e601483aaa2ef1aac24c8670a2eb195c3455173894e0e528b8c0e10cc60aa28b7c5d10bf945b642785eaa2d7112c06451698c9e03348b482970f9a032c3cd886301e60bfc338516985e60bc48b4478f8c9e03348b582970f9a032c3cd88630f1e03ca8b5c2f505ee45a60798ff90ce1459e38b86ed159d45962c591638c4617b2641c80519053ea618c85c91f5145862ce83aa88cb19440688464a2bf1cdc3a286c2a2bb193c338515b8cae3f428acc31122af041c09f515586da0dbc8a9c027042543be30290ee9f03112c7c0436386c61b3c42346618ebe078414790628cbb198432e51518d9e1be286ec0151fe243728a7c06f03aa05ca8a6c67d1f55452e3b8879501e545260de851a8803022c20051478e621d04320514583de0df28a1c7630d061b0a8a0c08d011e00520a8c151029e44fe0228014a06f40dc1bd513d829244ee367831ca2730d2c7d951378d4a0baa774c521078e1094774435386a60e0a885c1e30866424a7aac1f101223d548858f1aa26b14f40b95129a2523152893c5e913113d561278f549fbf07c489346fb9fbe1bea899c30f0ed60e1282dc33720b544c61a690c0a1db0cdc876512f9e16005414e82e6a2171ccc885512d9e1a132a895c5310a5630d2894c4f31419449e1a6837ca24b127428d505782920cdc3679056a247448c50584db13f5448e26e84f31881448627684e113ed4436277910ca23f0484266510d89da13544ff4f559eaa4434048873304f2009c0f8834d06fa0c340264ec39f4e2114761511d89e2300206dc0df01b6073a88dc4730ab5422655c8b0b2112289a88cc5390a76148453e511788d6131288ad1150a7214f44b9511593ca14ec4bf5113883e1132888c10903310ace8348115056604fa887c5390a7614cc53a510d83e2442e1a68382a21300340264fa186a23e82883c153068a0662882c36b02a6073a881c6dd0dc21622880c61b013a107287fc31f0fb31f643f3503383ca40ca82bc7d7063d1b463689056a1fb01bc0ea843f212e43ee78880ac9f1b1d740f18f8ca1f30264105827881fb03f400a50f788d6132287ac45121cb186c87250f383b210f484b50f18d9a1be2877c2870c591f6e3ed8170a1db17a482d50eba1d62a042a28c0aa1d714f429c8a66901f203c41d50e98242132a826c7532099439e7f88278a1cb027413c50e382b2073a870c51921bf06fc70147a58f4a05ca3edc7a30fb5416e0a486cf20b6) (ReplayFast.packedGroup 6 0x49861839068a4bf0a7c173525d86221b0a92dc29f20d1496628e84b8a4af11b478252558cd61bda929d0bd158949460ec88eea463132c91884c4a49f2c1c2788b0ca49b13cc626524b89e6302a85dc14d211f42ec84752498a3606f42665247884a100a922c4f115b5490e2788b34a48313c4595523f928e13c446e523d82420baa857c34f215d48ee1868faca473077c0ed8908a46f1d64584523589b22bda913c4ef244d48ce2a98718a463046c241522f821a0b62916c4f1130d48ae2768ac89ec31d847b087f0a45328242768a0e984b1364612522789e6314277dcefb1b013a6637886ed1d3148962cb839ea447057c0ab8482a443048417440a99e2202a28e0c597238121760eb833910b9487e22680c48f4b209c3f341a582961e9487841779aba0edc75e417582ea06940bb521da41e00cc30d8beaa437314450784d91889486656582f31555240e4858903242f10c44844ddf8602274268acddf1a82088468a4ddf845a087c6ef521593262b2c1788aaaa427136c27389f0a42313c44b0520f8066085a906c4f111c5482e278891ca24313bc89052098c463b3a903c61b089911462288ceaa40b1ccc3a086c6a407009c01282eaa40304cc26551ff838a03028fec1f1070947de06d8484a3e31ccc3a086bea3d7328c048861ca3b300a48de51d782a60caa8eac40b089947360488272a38f20ec42b8628a37706cc0df80c0a2ef07a40cc5163880e3dda8adc029075144f632780cd053144e60f480c0970303345c05135829e038a646c44719190f3e1c583ce9f930e247e4509f850e427a831c1e120c50a962c382a48ce31634338479b8b1e1e6a7c6c4351f1944ae0ec913485670c1c159506583c2419267dc59919f531e60f18c788d930dac36450b18a4a44aa847c08b216141d61a4908e829b053483a506b83c641aa637c54118dd444619b913ca133075c84c509783b2425a3f8c7610fe143ee252915a9f03024c7c04fb78ece3eda879c1b3037e031a874c0530b9208e2871c4ff07c1426e35390e8a0cf16642cd874a86a707ac1a94fd38a9e3f4a16cc68f05b1402e1a49007847a472a407c05d00b23c6a201c571101e100a7e9c46b1f211bee3ae85e90df643ca7e6c011017a063403f4f9182aa145a7c4c7410e7619946834f4780620e9a67dc5cd0b112fae2d083a892a300b40e7494192a225044a3842f17d52506222842b128133e667c8445088610dc4a44cf999f2258421c894699f3111c21d8c0891bf138427788de93cf138427789e687ff022421983fe99df33b461a84e9141933b627084ef13f133ae6768cef077233aa677cced1aaa0ec46ad4ced9aa233ac1df8eb899d73b341df83b31d75328e2b78093039d2246448858899333a941f48e9e99271774034855107c1323630180890fda1fac3c8881110ae419c0574c818c26162263ec73b1c0531e61438087089243ec7ce48878ec2221a63bc089086a180c2014c6d80ce141c1f04c638e661cec38a4c618ec61afa61ec1ed10fe44fc616c56b21c5307e3b591c698331a1c3624c05862204fa600c1d902e12fee0eb909a9703193c14b49598a462792232c4bd08c91f1e32b84848f570b0436347a9a39a29c2388c0cd0c9e401c8bb464b847a44e22c9c593093233a22c9c48d0b16121c7e68cd28b17121c1ca44a98ade113a22fc05d1e8d11760c9855688b707dc13287c6879f034432887aa879312747e6400199ba00042b5856f100a0f741ed800d0afa3e44676400784ca1ea2002c44d199900061e4864b119a01b466e84a9000a001c0009011198e334c2c98959079e121c2558ce90b1a19343558251191a172c60f43cf919a40446698cdd0ade113464c806d039a06ec66680c70c4e029422d400199ba1d1c39a8641119a2e04000901119a50006808858b000e0004002856d198e32642c985c707da188c8b1884d0fe6210c1e7864d08be117467484ab1849116e2b6856b08b512a61e4864b09521c445c0d01119c51c461e4864b20223374388858d119a331c6698593071219341628cb704a232340fb8fc906320ad4654495f81a20a624acc1bb038615ac16285fb0aaa44442ad47118792192c2548711202247dc6744711859633ea254c64b079233743888959095212ac674495992be25641658ca292b30fb42e380550b1615ac8b188530f1225624afc2cb19dd1c461e4864b0e22257c1ca8cc692bf33742c5856b0b8e0fb44af878b10aa17c47cc91630dce4754649495f87da01542b5895980e623460b185568e230f2432584a90e22171c66347118792192c2548cc70e86199c39a83c90c961afc25487470bc2190466e88cd07120fb42c58cd30b26326432686ab22c6188c42688d11085116e4aa895f08b625620cac1950ad612ac3884a0585a2321a466c49f23ad192e4028c74879301b40dd81c318da0f2463e8c7703360fac6408cdd0e6a1d0c35f86ab140a299c2928c0a879331b463183c90c9623341f591f10e6a1d0c2b586bf17022fec27c848918592fee67c849517ed2e062b68a051802302c082852514cd28162b58c04919b318c63683c90c960fac8f88cdd0d5615ac67c84f9180615b42b584d717f5192e66e83c1076a31848fc8cea8b2715b42b785950b26321c7fa8cc08793318c6368cdd0e6a1d0c35f8cc719d212543558c191fa6321c1e48c870392))) (q (q (ReplayFast.packedGroup 6 0x4f281cd37520714dee5ef82f716cd4de65648aa905e62c129bbc5b70b6a30da9bac8612671192632491b8a6e707c41a88fc0a6e33c247ee536f95262b0c1428aeca6db262456d82ff157d4dae42487b8a6d3168c10b53679a1a357c2498d56a5f7153497d53639c9612646d35361893e4ba29a0c64d0ce5230e46193410b321cec1ad8fd926bb1a142e05341a522230a8b1ce41077a34aa461c25d0e761ccc461860b0c8602d405e916306b601f47ec871b26c21a242ab86890d0a44849a092c126b9230e12e88b526c61cec3998fa106b61c5c34286890cfe1d049b386150c321624933936911861344463536989b6139c45e536791364d1c2265365858604f29b1c73b0e6609741ad87170d0a1a2494582c105963f74890534786b64d1a45ac805269122ae140899a91532f741408b2691472ae41998a26913b2c0c1428a969137226c44e88b5050222a244ec28b04fa22aa44dc8a311360a1444e5361871e4d7e39d87330e2e4d7633f8d06a6870ccc9a15219a4322c229adcac9144a0ccc55b53598eba477257bcaf709b613b45795353a6a64d5e276935589de26529a9c99109e62c129a8c68518c14d3e2db85b5181d4d366a28ea7077e3a8276bcee509163b5a5dac66317694d2e72383b51c794d2672383c11a554cae1f28e3ea5874cac96153478e761ccc38b867f19014cce999843908862ef2815c75f205640ea9a2c52517e14d0e0a490c8a6831d2440d850324914cfe74283b11d014b0e96b92c2a67b036c23f53318e82168493492caa53f1cec39982bb05821c6294ac73b0e824a52890d121253e4cc299dc75f06f54ce63af862ca4670d7439d873324654cde890924aa66b40fc886485f90be18aa998d33114154a8e95184f309da273a999cbbf086e2f72076c1d301d94cc627389f2a65f1ccc3a086850d81030e0da81c501854cb675283e31d3d4cae96b81dd03ae25e2524d32b066a0ce4524532b975e0ccc5415329847a4c9e0a9834906594c961ad823d0546344227dc6cd029614c427d532381b21992990c809106d4c7e1ad873b0e661c5c33f8faa8fbb425c3ee9086a63b43dc2ad52e182b24b82951d2a313a5293698e83350672293298eca8906662eca98dc55b09714c66238855e9ee30d7c7b85275a4ae49d2814c5390ae13e9e476893e9d8706f40e2806b1e111c562a687149b07078c6c148459f4e3b0c42283f51d8d360e037853b205108266c180a11a7900860108208a62f04240d050418a864102476c8ed11de0cdc49552fd8bd2454294cd299210d258e97e8962a62b2ef42a28be0a0b7178482d48ed866a0ce4476531383ba074c47753118b9a17f2987c34306594c3639d873304ba096438b46f390961bca97fd2ff127502a60548570a58b1cec9628d06a617189482d53099e12050a499c931084624ca5dac0e1090510be217843b17694c1e39d874106864a9614d92a506554c16224843f177d48960109224a6071d4c20150ed8ea243b2980c63324f54bfe21e8930a5fb2d3c1418bdea5f7121425a529f89e64a7a97cc4d9168d4a5e278929692bf193c4af52f786b203fc0cc52498e761d0492452f593d60e744fd52f386860a6c8d852f1848601aa977c75f06ed4bb63ad83768c3b0e3c30e4b9194a62e4419b8be0a5d70cd452252e981b2042a973c6890e310b5e08682d6a437486c97492e714114ba627884df187d4b9e26b89fca5c34b8428d52e58bd2413230ec3910c3a024c20c47598eb21d6c5ee52e38a4a2f62970c51908e6157a96fc08f00694b7639d825306564b4a96dc46f09914b662f48bc0a5af07940ec81df12e14b56265910ca4273a9c1e08d4493ff27fc26e84f309d2309a4ffd21313ee13444ff52d38bae092a968cca308994b3e84d910ca59b07a403e80c0a59716841d251ff836a47fa964c08f023a00d2963cbe514aa0cdc5c952bda57a295a925d24b13bd448e896910da21a448a962c35b0cfe3f62896d26722594a2e0da928aa587273c0e98a52a543196495052b589da136c95a8b44a5834ab496188cea55b13b496052aba556136c95652c389aa231a960c4db11894afe130832b04954af651c828515094aee2a28531180518762c0861ca5531d2439d87470e664aa295cc5d507bd4ade6288bdf050a2d3a95acc3f050a2f4a959c05b00b2073a958c02d07514abe29d8ad095ef2c1426a8af6a403456c90052ad89a22f3a955cbd509ce2f22954cfcb0435311685e84ed09aa3112947cf09251e0052869c1b321a54a9e14d8fc5254b06f417352a389de2f7a950d26309694a7e27784e918654a7694e843708562ed294ecbc508462ef294dc01102154a260da9288a5333c0c8a8529789be2d128ebc611240d0d161a282a323ad49ce2a79272a52b19fc332529389e2236a948c5990b7d4a3e07d813aa4b70c1c92d4f678a9a3d9a919c689246546ae8d5833ca19b0a8c866528d85ce0b9408e8216a51707140645289838a031a943c10302814a1634286c28c3b161430e43cf83f20f3a941c153068a4a0614d832aa4ff0ac438b527da2220cdc0a487daa4f716642dd52798d0e1b0a640c617190149de151832aa4eb499c2c4527388e23e42938c2c10e2d49be39d874108da1a04332526d820e0502935c46d24d31324262811f0751499e1c9838f0989499609082eb1e52498e1c986630b11) (ReplayFast.packedGroup 6 0x86aa0dc5a90751506635184caa82f15f42e05415a26e1702a09c0db09691f6e0a487db210d5046006809504323c8aa07c65f0cb61d2aa06c69f0e96197c266540b97d20e745f752b1a37a167495880331e4550262cf8218a80f074c0ea88dc9e071b3c8438f030ded501632a86530e95500e07f8ff0a8031da47a453ff98860cd45d3501d811640729fec6990d2e16229fdc76b061e3eea316c603086a18b29fcc6a7217a483c1839220a7ef0c442e153f5861641429f9c69b0d7d1ff68d987fd07994fc6147933aa7df1dac8fe4b9b95660a2c5cd53ed8d0631829f5c3d5083d4fa633b8c608983130401883aaa7cf1a6c2654a998c0a021c80a48f991f22a64485828315954f962d2874aa7c7419c2dd48f9a7c60a3c14288f8a7c72a3c14388fea7c3411c13c861b25954f7e00a8ff1004e09e29eecacd121a0a3c58453db83c240e23e3c4b90f8e12c2016c02d074d32360f083788f8307843af8c8d06f1100630484010f8209ba81bd03701594f663a082e8a7af15fc2dd53d58afe4ac299ad3351c894f4e025802300521072330c4350cc14f46014804aa79f2bbc2d88aeca5ef06dc0df807d25ee45029e6c5d907b54f2e2a9871ca7771cec3978640a6db1cbc39c86bea6bb1a149a3c35b0e394cbe39d872f0c8941762dc8f7a8f8320443e040f78ebe41741ba40f18ed2191a001c0f7000603c298fc59d0b7d47763ae81d923b949c650a8a27050a286a795c22b044237626d6c3351431369679591770abd05a60b4816d1b4935ee6d68d7aa3d70e3c9b64fc585f60bbc4da4b9194362b3c19b8ab0950f0cd45434a4994922e426f2c75d0ea62f92622cc4b18a614c453f489d9152227244dc5b50c55004e00987330e760d6c62287170cfe1a2438d935d03da226c13082cb24e204fc0de8111022e45dc7e28fbf2776146c2ab461d843a08ac6f240138e661cec1ad8c450e2e1a2438d859926ba004c3a480b3271201f403c80bb0aae47ac30e92079e1230f28f5c89b188a4d741ad8599265e47ac3a090bd25824c7a8f5cc4500260e3c9a393b2988b0d6c00991eb26ba01149e288050bf6226c2cc932f26e61d0422692070c364144622934b24fe4f2a95ac1ed020605440cc4c45a17a387457b92b511521354622828b17a949fe10e822b1bd547ae2fc85fb26ba07b444d825d251247ac2c0927ea67f4cfc7454df1843a08ac6f853cba432227427693c995360a1456651a18b1e46823cdc01b0f354e9612193a4a78f064c9b0531383b64c4a3acc7570eb1497e350925ea45f0be491750cd8dc64332838c60920e1496e350925aa4e71b6c93943458dba0d1292bc69f24ad48863539220a41f16a490751bf8ade46fa80ac4472029430e02290c2a6bb004c1ad85992212226c9978741009a00a489145998e761ccc2cc93c326ba1c5a93fc1ed2512031c09f80fb22812dc693f8b71278e2f025b8c2ef05fa2dc29e3c2f716bd47ae3a490f323d6031a90ec5a32439481e31a85a3240e413a9e2c40b17d54f0e3199290a7830bec17e89f6a77f0a2c1428a90a6db16842c451d5a75e303a7b6cf6d23aa0fcc1f28d8a9e834db49df8f4117814efe17e830113914ef67468e8507e636029ddc391263e44729dcc3e51d054ebe60484f113c14e4e35786b11cc93d0617d89e29137226c7a053898176190a9a8c00f0099226e2fd889aa57b0f8c71f489b91363d0295bcfa106294a7e11987b10fd148ce9198a1ca4cb2efc5cd833314c948ce5598333157d47566ca83e71d8d226e00992911f420d6c40293af0c36024c93281e900fa48cc09b80451fb63ec48ea934b1136430a919d26524664e4a932c013275e186c9d58617100a3e843a0929126a217342f085ff24ca04cc9dc842123aa42f49a592b515ee4adc95e929f188a076428e828b27114ee60f68749194609748795265862a499488653af80264ecc4029291183b11342168bed9d720ed4766442da75e10b460e842b17d94ede0328321276b03740b05325a64a3eaa9d9c02917d54ec609981cea7271d049c944df960a2bcc26f8990984b309461847119cbe398c70b87111b554ebe2168c1d18114eb621c8b02966709f45994c1d885a10dc2118c1ca757009c9b453a98a5e14ec61453a7951a28541998a8ea74b056c98753359b4e126c72548c384fa0a2c59f40138e76230c99a860b0c224e848dd835b258a49c400992bea74718dc06253a18c6a03129cfc35b1fb14e7617e8a0aa7370bcc553539985560baa9bdd37b170b0bbc17e8b84a72f2f4c26d8bdea72b02440604b9986662e629c9d29126a244829c8c5a304294e3e11e930ea71b272426c8bb8984b30944fa89fd899e27f2612c4e518492d9e5b382f5139d4e2e5b482f513a122a6454827d05162d329c4c281238e16cc59550258eba4094316533591861d249c49291266a4a4446187490e823d0412880c523764b448ea844d036e101c035935122454e260f692d1818a46ec8ff92d0a66b4cbc46180c523fe475499a489d913a2b229c3c993130e0a144c05235a46a265426b898ea46b13c491a5375a6ea4cea9c2c29b1a214e0e2698af2a38f1d748e385709147228c56542279a4e38a41138dcaa703262455f82f1154549fe56d8abf05e62a8a938c73b0e660adc93f4f418e761ccc15d9270814f3d0405390e8a6ff47fc7a8537da3fe)) (q (ReplayFast.packedGroup 6 0x71c70185d90e9510460d683d70aca15842b184210822104c20c83a1081e51cca3b9478883306b41eb84210832195ca314419884215942b18411119606b420a8c29190210740e2841307ae518ca0c84a128ee51c460144138822159420a856318520f5c34084110ac615944658c810ac610442b2842128b910460d683d70842104428984190cae12fc209947b1c05104e30991ea882306b41eb85610cfa072c2098411280a51fa33ec3d3035a0f5c21094430cfa1954440467d8ac20f5c0d6867d0842510c1e988818722162233ec6570a2e06f40e0944d280906b620a83d70aca15842b38563084230ec4628c23035a2204621867d0dae320487083d30b12305c20e85a50e96462462b4c178ac6159c462841518460f5c4408c430cfa159461d8421035a1b5c64090e10822305aa2bc5630ace10e45fe4881835a10542b185671846159461d888114ee05540848f6306b206727b1c5630ace07a4a2b8956974f1b6c2c483d30a3122061eb81ad0ac6159c2b28c3b11020b1c2b38563197615145fe41ad882a158c2b38c230aca30ec1eb854d0a9e310c53b81ad11030cc419c833717a62e9c0af86e306560abc1bf41ad87ae10542b185671846159461d854d0a9e521c3408a7717fa310c253851d0cce1c9c0d681a90e46108437b88810f46453c0b9895707e60f9c7c08f6319c233142ce9476a90f159c2b18bfd290b10e461f548382be1b8c1954313862607bc1c054698dee14fc5fe4415882a121c1ca945ba8da51a47e850df8b3a45e220ac41521be15942b1945a882b437c0e5856107ae1054a02842128f651f420b8391229152061bd91ada35a1acaa3fc39108424522a3ec739097e130aa3dc1cb038a1584210874b28f60e3c1d086daa8f713342858416882b437c0e28741082a132aa38d47119a951d64848441160551c61f78ce0a887185c1d0841ca1bf0f5c2b2856328e2510c3a094750cae437aa21d47107ae15842108e03083a51cc1d08487072a510c2f085650ac61084a3ccc0308723c9462554438722510c67054778722510aa39d4050cae51e2a38d473084210741d08e0307a60e441eb856128ee1624a3894798ca6071c26454778722195c2c4547387ae1084a39865728eb1d049338c80a8e71d04a3184c9081e31f2a38c6db0e96380c34f8c1aa8df11ac259546b8afe0e848a4415982b20052a33c4950916335427f8cd0a8cb0c440a0525d8ec649721ebc3d7100a51b2a2cc47728b10f5ea3383d6a8b31a7c93443d787ae456ca2c51499902105c20e83d3038a50642c443d7a2920f5ca32846b28d60e54a36c3af197d51aea32914907ae11ac1ca94650742452425f83d707263f44a3585bf18ae15842e087690db61d2aa35c60f252151a62ce9179249945268a49465982e5194a33c59d100a3f42a32d17928b32014926c3bd18b931f60de81c518fa146a8a4c3d70842518c92687410e76103c8a484c8a49b1084a31924d07ae071470183d502360e8c1c78014a49b1084a3183a1071e0f5c26487390d3e130c7018c1b87a61622261c1bf0822146a1ebc5690aca158c60d83d728b6130a1ebc5630aca10841eb8567187615a460d946307421d04399860f28be16fc35f44c38ac6159421083d70ace30ec2b48c1b28c60e84a2c88cb1c06130c26487310d3e16242e88c030872191462544c38aca158c4658567187615a460d83a10ac2071c08b84c31f2649345015463898e13140e287410839517e2b28563189a159c61d87411e0a518aa2ccce707ae15942b18c4f28b2517c62691f30aca158c083946389e6280aa2fc8050ac615941de83d70ace30ec34d8f050992047c0268c5ca8b315942b18567187630a43358c4d0d36437e78284e91405431e86383769fa30eec66d43d78ad215942b18c1b28b6517c2b285630ace30ec86f84bf0ad2306c1d083a30726339c2108e03180610e462594590b120f5c7e88c2908de00527e8c4871fa251861ca849918e551662b285630ace30ec2b0846d0cbe51841ca8c4d0ed25162a30c5650ac6159c61d846d09ce30a2a2fc5650ac6159c61d90df097e15a460d83930e66183c640846d18524a442b285630d7e139c62650df8ac615942b48c1b0842517c86f841ca8bf158c2b2856928b6306aa2ece0328b7024c4ae843b1805437e3079450a1b706fc28d4419882e106439d90da8a27144c28a873b21bd516662b874aa8af10ec5fe5249a492105a36dc6db0dbe1622a2ac60f1c05514e049841c982f15a42b3856317fa305c21c843b187e3e044ab5451980610e4625544f80ce0f82a26c741081e1332a25c59b0d3e1622a24c05f00fd511e1558caca88b125466a54438ba216222e5c5690aca015c2e583d0a86f329c1568cac87970f2ca1b8546a88300a4026543f801e042a100c49f0401151e2b285630a8d11862b285670c9a1182a1ec0b9194550ee02f80148a8f1bac2a3543980b2017c70143cb8ad215942e383ca88c715942b380cf08c550de3f9882aa86b036400a5433836a131aa18c69b1e09339e4028ce6a85f194414b542d8ece0dfaa15c503090611fc34f90bca85301147a854278a7a0ce483554258eba15c22f5c6ed0b1e17aa200c08b08013d860f28f60a847009c025542186da1a743a5541f8bee1622a0ec2890ebe2a628dbc069236d506e019941a9deb16e42c4421b9dea) (q (ReplayFast.packedGroup 6 0x48822f6c69d05cd15ce14e82e2852742fc0cc42059a0e19020fac1f5003a049c8a54203852608148cf8ca518ca3254101872b19120dac1b7825919660c645464293840a467c6528c65192a080c3958c890fa2337c641873f06d61cdc1b7821d1956096465982c10632339438b86ed1639081610187d1192a320c0368261040a087415d8caa840b080c64487d119be325439590e90f6a1f0c3d6806d1906072c0dc91c1197a0814661857307e6332420285ed18b603040508f31052517b61018c890fa2337c64a872b21d21ed43d68c83238232f41028cc30ae60fcc66484050f861d2439b91d919b21904311886d052515ce1028cc3040632243e88cdf192a1cac87487b3109a17243a4916519b215cc393840523b115ce1018c890fa2337c64a872b21d21eec3c4919700da316c8cd8071814201c2102c20319121f4466f8c950e5643a43d9884d0f761df43c4806d0b920fb41e6916507fa33648ec8c5b233646d2101c7d119be1cfc39b836f049e080c102824d196615cc1658ce50e2e1bb454e457386620dac0dc81c106de0da40cc93a6840b080c1278c650fa2337c64a8c830e7e1cdc0dc81c106de0874655824d057e32cc63881990582059c67287170dda28ea101c36f06d6447466187d119be093c63283ed192a320c1b68369040609f40fe8b5e84070dbc1b5911d19861f4466f824f18ca0fb48cb8c950e7e1cdc1b48203050e0a0c1268cb3040a214c3c4807318e20b2c8b38ce480e7006c0b38072840b1f4466f824f18ca0dbc1b5911d1986171c1f6824d196606e40e083691f3215cc67286e7059606645c842038fa2337c1278c65049a32cc1028203194908161b5836d22e20adc15a8ccf19ca1e6c638420390ea0934659836f06d6447466187d119be093c63283ed0b8e0e2464181f50e7e1cdc1b682030596339438b864f0dda3cfc1028aae840732cc1b7836b223a330c3e88cdf049e31941f691970b8e0e2464a8c8303ea06e40e0836d06d231c40cc801b019a059c8d987830f161dc442a82030bda0a1451e4875849a32cc1278c650fa2337c64a81b903820da42c78ce505960b0463881991956059c1b98a1a90df0cdc5c647d18fa20cc464a81b903820dbc1b4825104ba32243958c6510de329415a8c710332059c5178373055632aa437cc650662320c1b581b903820db41b78319161e0b4465582bf18e206640b38a2c90db027c052919d19911f4612d8cb28e57320c1328c888e4f16742df85c10ed21912391cef1024a013a33ec1dd03c2238233cc30720a1194e7de87168c431a1492e456185de07f46e545138b9217c20b4c1691ade05ac6ba44c394ba2fe429e8bf2894f201466b44938ada15bc1c84467887a5092067c0cf0926193423344a1a41e0274a0d44198d36131220ac6790b11067e0f4807d033d104e683864687af4bdc7d843918b3a0e920d6c6571e0905660ae8158833720140cd924d1fa24764a3641a983ce04f20cdc1ad0e62066c933842103520e44399946b07ae16241e98e03012633e21ebc421035a1cc40cd9267035251ac1c887330e5e0f5c0d7846b1836104a0cdc5670ac60e440d683d717fa066ca4281af8ed21d94345419b8ace158c0d69457187e1d940d685670ac62ff40d781a90e5e0f5c20a8f6302aa3e4408484a1033a066c12f9470882b0f5c0d685670ac62ff40d79457187e310c3b68bd314ee151419c82c7197506be1eb84a728b506a60d482ed0aca159c2b18c3b082a06bc5bf8f33176a3ca220ac5630aca06b420a81a90ace30ec354873107ae106450190bd1e0a0e842509275282e3f4220cc5630aca0c0457d42d983e20df20d7c5630aca10540d482f30ac22f5a0d4c415035a15942b184c30352313c3b3876517ae106462541a9882a144c43a87ef10da1f440d6872f0aca06a40d785630ac22f5c16c92ec8ac306b42b285630eda5142261c4150a2606b41eb86670e4e15940d787230ac651443b2876d189e130c5eb451387ae199c395872307761aca261c72f10da21bc3e8884b0dea0b661988339066a29ec5d48ef725060a5416c8b7e88330f5c333872b03521c8c3108625290110560d685650ac631343b49450881f1bdc83f92ec8723158c1c88565084206b439983d70cae159c61d8583180610ec4ae80931c063da43988421251213221c8c3d70cae06b439787310ace158c1c885171f2206f420784150992308c53b854119ea123463d839919a910560d6872f07ae195c1c88517037a1cc42b3856309922ff2207c68107ad0e461eb8681035a0f5c383872703521c8c2b385630722157c2078c431846199c3b4876d18822f4c1a293ff28d2220c3f792ed05fe0bcc4fd925b16f5104e20b84c31c05103e2b38563187e310c61186570b062ff42fe85e9081d104603790c8881f338467b8399091a31fa1c8c1ad07ae195c3988f0507ae0e5439b87330e5e15848908f271fa106b61eb8421082a06b41c886570ca6103c2088c7d099110461eb86570aca15842b18c290cf2517ca39440f87ae0e4432b81ad0ac21084a39840f28c50e4621081ad08220e442b0841287230e4c1c8838f2491104e640946b22921b6c2c483d31c06072ca3e874a882310440d6841507ae15942b085630842232c614849d094e518c1d08fd11902162420987390e8a1a6c9f18f2528ee5172209c4c9038a) (ReplayFast.packedGroup 6 0x17e493a91b586e246d444e4a6f8a4214ec2998a6ea293201439b81ed016e206c08b8845187a42fc383870d0aae09840329149002951a657a83ad0e6207b4014838f018e024c04691cf002a0dc4944889d099211bc8dac4e123693cae049844b018d2bd63d58af50eca1cdc39881ed23f200a41c78f2b0c8602dc22591cf0752201408b881b0afe30f485f8f4f0ab6132406d848328d204dca3184b8a8d3045c8ab4f2b83da483c1d687ab15ea18f40638093239e0e3c8a092890e622014264846f236a138479584e7160946d68da8aef09da2baa8dac37104fa46d493fc4ed16792bd69c480b30e6e1cc40f691f900520e3c57a90b3239e045c959801519bf036c7824af581661cdc1c7805f240e460a3d5c3ad203111de598827d15ad0eb61d6931f0052013418887ab0ec600a40268c1f28d20eb423b80bb016e02fc90791f9071e2bd466f91cf075610142be87c3100a17f493f8efa8f5751a43d586bea8db14f40ec904c95eb51a41d68477016e02fc8fc8029071e307c66f8af509aa227266fd431022e337c09f546b89de2272a34c5a50d3645e29d9c5010dc90eb60148477089647641d6944106224712904c81b0e96056c3484cf18a7214cc5784479933e13bc59e447788ee2ccc23c447780520e3c3b48ba70c8e19142ce91d922f2024c23b4ba78c1e4eca23bd0b30ba201340f69431018e460c8bd84770a1a2e9a23cc02908f207b40264479a3f200a423c80c7012647641d683a917d615f40e587c322ca20147b685fd0ec6318437e874a88f333c444e87c3086e01f403c80b3005201348fc838f20de3c24a34917908f2482429988c2a8d300a4026920f0b3a20147959159118533c6678889ca8c70b1c1304cf18f8610dc8fc8029071e013405c80b300f201f48378f0924e214ec23c84d515e911e6a18920908f2036c2ab8cf098af0d3462b524792120a1c54b45cd8b9a173c3a5408b811618249234a91957e0a0c548545f93020a1c46a5197a32e0e0aa2ec61f23360a3c48053f5a7ea0a3414588da870b2b3455d833516190ace4b3828917c907be18382b303de1cc41c24935851624d2a2dc359034106be32b81aea7ff4ffc4c954578e5e1992996d32d1d41514637e870109714b1e382870909712ec63b186c6950f17342e9903494974b1c5438a4b06722ec2543c333150d50be87292b9285d252614582891291466e498919b157d092612486152069513657184331605510e0db87331e3550be2f98274a29700a41c780152876452aa09c4e5187d4ffe471828913a14fd646a8987051e264a96dc11b20fd482634d92da8cef19dc2c44627a7ea189c90453f59d9a189477053dd81f604fa9e6d3dd279a0a34145893ca79b25941448be2a77f06dc09f53a784da09e293bc95524ee2bb297ecdb509323aaa941d0e50be549de1448bcca4bb0a341478ac2a49b0aec1305235944a28a4278896895eb2bd454a82851589137e91a84dea4932a6c143890ca47b2b5c917d2451311483687992bea3db3a1c2458e8ea35f371c24a8dc0875b169434d83ac9fd713dc8d74f2ba3da48346f58feb057e3caa906c21d04423a2c15f84991b8547b68f6821d04423a2c1608ee2a3db37ac6f782c11e55470676682211bd1462618691889187230c5908281179946d65a0827d179d467e8cf827f04fa24d28cfcb21051224628cec55f0ab6446e27f84b49def446c2af4b29a5c2156a48fc5831ded219e4338b29123d466e1468bbe922b0a2413e8914a32f06dc13c4b2984fe09f449d491f923e0a245945189869a45128b3c1031e6d0d3e1a78fae92c348344b05165812602341ef514b80b2380a6edc2211bb545260809412a1ff195ca3b50ef80f64a6a4fbc8ff05e623ea4e5c9f71395438639887410c8d002618c800904753fd6907826d203e3ccc7fa50cb8e1e17f2159c30503de0acc8a250c9812209e2859c0930c1e112c701507f8d3613227e8c1d90a4a15c2396c68f0e593ec622090ee9ec704542f74f318d4e48f2197c2450dc20cba77bc2411e0d3a0e16082b71e6533d624e8cf49bbf176428283e09b971014a0d4d83a36e407c1ee406380c610241ee4d758a0a4f326b7c2191f7200ac78d4cf58cae13fc2414ce58d3a4fd266fc6c70d8a1cdc87d8159039d336614d8fee8eff04343bf922e99af0ccc81d4ccf82920cdc0b941a58a620692189c76b06253326664890f051e2b3a664c28b051a24fa661c63b0bf932f62c18482997715b48594cb38afe1702652c44b0be5325632e82a8991312e487184b4834f37d470783191c3502c61a19006815702ac0d380b098ff2f2c5e984d3139d27b64f68a0913be109c4f549eda3da27b263ec1bd065531ee3aa814b0a624322330c0890cc131c629083c709f93196350829f05d513f62b890cb09f9316e199903b029243fa626c34d06fd27de1a68c4d13ee1dac62bc30f06fd3136354912098371db41bf4c178dba49da5d4c43f1b052d7e1aa942c966707c48994b0f8ea24bf24aec76d23f9217e224885f1f39232e34286c49107140423e419f86b2067a440c0d1285d21d63a093ab05d121b62e883e08ac309f42b047d19b023a141f38e828f871f0c55f8b1f05022efa3e1d3bf16662b623ddc72b0bf91ed617e8dde8f07283c17d8be28efb2fbc26d8bf68ee30d64130472b8afa16ea393d09b241e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ea23c6c0931c051c860f0878d1e1e3e0c3f588770e420a0c1bd509f8eba427aa4ac11727cd524e1ae9208a92314f4817443183ca10c4812548f85fa16cc8ef548d866a323299cc60308624ce2a45c6d70e31522621e853b205d521e0ed803b025d0e0e19381b307060ca2a42ce87091a36ca867c38d03da3ffc022913f20de433a7ffc38d018a3ffc047906e9a0b0d7c682527d83a614f4095927ca64b0e349925283a50647321ebc38d07ad520630d92b8a2d7024c8b5543583265122003c01f0b2e087c00343ada08e0eb482851db8d3216aa1bac75523b60dd295ece41257a39129ffc38d0dba1b8477a5277a4ee35441d78d54a4ef0edc1de8eb89da7122c7694489892a122476c4d798a56150c29b8c4e82d305a46bc525d83b2075c0ea89388153076429d843f00de02a237cc53d0df123e643388f8a337146c28a86d70abd2fae1c681c5012e026ca1a813e926b49dc92e8935120925268cd894917d5477e3af91dea7eb4fd49ff547f8d0a155284fc1e30892427aa3ec3b91d0151ee3b49002989b4c1c830476b8ed631329a0c73b0e314b062d68c18a55b1a74174523b8db20d2c7ec50159f5e0b6403f4ee59db6364c1f58ec49d93004c3224d979dca3b241f68d96993332647544fe585fe07749f84f1380fe0982463c4252029231600990c89183004c32048938c1e1902448c81510c64d02379c1e900fa4e522c3c5b508863daa2c2c3371fc916063798836871f0a2c443438d871e0e3426a8581071e224c1c64581871e0e3426a838f258248ec460438d8b0a16042c3838d112213bc46248bd8ca23c4a1c6d2ad118e0e3445e547983ce0664a39c1bd027d51c6049841ea4cf17eca3948c1871a2302467c3bb1d750e4e3af82850c5d0e3e933838f09de13cc467438d871a0e4c3439470a8e716fc3624d8f9b1e122c6cb48bda47622f2449c4dd11253dbe0378c78912b0f1c7b7438f871e499c44a84ed11251f663ec91108f93070c3a547ad8d3a0b92010c2d111021f243d680209e27034414cc31905323c4c3db5471820e12d2234c5670aca11a2005c00b100e0f42a34c76b1f35043e0878449212151760099034a7931dac1bf4c7d85360b94171873918f94c7639c872f0d854a163b19284a5f70d3460d40218b2e008285dc7390e2d405629090ba9f831a2438e4f11851a0224301901486af3c447ce41eb83d60d5c7e04c578ed6315a978c687095d0e0e3978382a53301bc6675151866e454293ac1bd036a0672933c69b24cd0e3e1c78393248f045c263523b8726138427484e709a2224c46794311189105e30784169de70274779520983ce040c0ce51f9853617b2102c57f0b7208128e0c65f08f946d621e85e92049452e13690e4a29313b44845105928e0a245de50718a86298a80cc30105fa27527fdca89060225fa7accf4d160a139c5754f4d89da13845774eeb89de275266fc99309de2c0a57ac4ef12d1022e57a808a98e3045c6024beba8ba2b625d3c28f15912bd68fc8029071e4f44026809127c2045c5d38af528352e9e8728beb04f12bd680f861b04da2bd41d684c896971d2c285885a96931c24380874a96734c742af4b37866e4a6257ac36f03da073c06d806527bd245648a8b1f04fe24c2045c0290116012a548c76d2475216ea078482904f2a4448047aba032191a386ca9705062b22304d2471605022e014808b009911de2258642875b169435391788117022c304847723121eaa045c3ad011611dc30491890e1920360ad92f08c13462423b83ad0c111eae27688a88e1b2f8c1408b2a8c13337c276889c88ef1eac8fc8029071e2e9c23b80b70896473c1d485a50e1a15fc1b4876d1ff61d2c304870304091c36014847708960ea42d2857d239e045c40280bb016e2e9c04581ed0f560eb48fc838f0e1a190439b8765103630f485f83db0ab62114396cbbd09da2f02386c0b70c7a17ec1018609822e07b43a5881b187a1a449048f4c88ef07b43d5864308ee024c12e80c688ef2e9c3d5908301160eb49078477253a20148e04477959213b4566408b81160eb423b860904fa13b459a460989da2b6a045c70d06c207b43d583ad23f200a41cd838f15ea2e9c3238641084202dc2258805239e0ea408b857d0b4a022c59b8a97160a2b842fd875b0ad241c43048b07101a2044413885b15f63d6461e8ab706da1b3c3968aa890b70f1c29686cd029a216c55b910514492cde08b81ed04fa2d3c59b85fb0b6e080c40d8c3d217e0f6c5a4855b146a0f1c2978eea811700a457a8ba70e1a1eac323844b075216948e78641016e10841d691f9071e07943b0808b04fa13b43b081e50bc22ce42fd8b570a7215c441b884b16960dac58d833522a12d2e08b81ed103630f43a5814716961b2c638408b974e1eac323844b0c820eb41cd84ed15362b942fd808b0a722c3257ac371075a227457a84ed19bf4f245844af5851609f42768b528e1b1cc439987370e1a01e457a80b30176380c0f691f9071e452c90380db1ed215f4782917895eb02cc0f691f900520e3c8e78cdf20dd1c361b88af5075a1dbc0f691f9005251a405b844d080a1f0c8a483ab100a46d42bf87370e1a073c7978111258e211438392fa8e1b3d3c38687050e123e2a386c8450e1a09828a4d46915ea0eb41b8876f089a0e843e184050e6247e4014838f2292) (ReplayFast.packedGroup 6 0x33041d78ccd095213b426a856f0ada124c8e78cc1075e33341e481c90376070c05d8c6905760afc0cc8cb718ea059c4bb915914f111762bf85be8793532c00088cd092615b42b791d9198211741e48465184613bc18889f088cb15bc26a839d18290f262b68c6f0791117600088cd19d21cd42b68743195e1b0c35783c99866065626a8c26800b165c4214001800a129c0e481bb0ad653240008c69032a0b0409f84ab08b906562b6910d000a129c2b5868728fd000600086870ada443400284a7000212ac0e481bb18bd000600284a7079253246698493039215b43a1856f0b2631d400091d9198212f40ca89ff057204dc50282e7195232bc3e6901b103a321c23282d109c22dea0cad4c9000a129c1e48cd30ade124c8ec8cc1097a065465b86bb195e270400284a70ad61a148fa49c18e6a06ec00284a7032a1aec1c0873d0ada070c5b984e9139a0ae4342832b14020cd44e04b738e6a06ec00284a7032a0e040e4856d0e862f244f882b905e20b9c5b94593a992001425383c919a6124c2b6856f01ca164ca6691d9198212f478e86bb298e32bc09589f0a99b5324a65d34519b93c7607281c90ada06ec4ff8c5f858204fa466cce90b260014253848b18ea233466946718c9e0b445c08f1d0ce1124e4028c5f268a33742498cc0a99300148b984a6940b32bc0e4874305ce32a480d8a051101317e1db8c5ea92715f48275345876a15b42b78cc10782473c62f45238a46288a973c137009d3126973856d1892135462a52e789da15b426d8c42a3c716c42da8a2896f30bf45bc4c6f8ada13b438cc4db18450016002835b06b24d12002c0050a3a06ec0e1871923c64d1238cc73d0e6a4b9a002c51d038631bc00294930e31531e0e481bb0d7604fa603cbbb0a462f0a5fccadd0a462b525f8c00d00950016002856b13ba300c606852917e51c66002851d0e7a1cd42b6835d0e321a1425d49dd93ba14d428f8c0693bb2fe42918bf092b325644ee5345800a15ac8e98c0d180614c453151d3998e29a42918a60998f149429e8c0698df00142b58c6f072f0e5c29b9344872f298428f8a5c800b0e5ca63856f198e0f8c4028004872f474c1cb54c7a99215bc2b594c707b6331e4028cc6a9930f8c1f494cb299218ec4028ce2a9970fac3a387350c82201412e8c68a993201466654c7a98e15f42c1935ea98f0e5c4028ce307d2331a1cbc56b0ade3e141ee839719c60fd46344c6f8ad631bc5388a630a4e29ea637c56b18de21dc5f954c58a72221a868c76521a1185e3a087330c2e184c8e4d4bd0d8525be8e4896f066a25c2a61cfab21cd530627084e913bd4ec60068065008e04e49d85465820e5192a5fc5391ec152f633d8588a9771d942fd914d0c8952e62728994a96f0bb44ae886aa96b0a0c1448a96a3f7483c84d49efa3f627bc26b89e8a3f713648fd54a78c9e163c37685c90ce6218c3d980cb001118be3f588570ea2181422494a70c5d52ce1fa8e48a96310fca57c539205d3ec63a885e91f6152b634d86c2a7e74fcc3978fd2a957078c05653758bd24dd294cc1d50a8a4a627b7c53b1edd52a623584c6a94f0a1c0f180870fda1e441e080aea11f423c44a54a58c0a477a4a8c889027900c60188950a07b1d7481e528182be1b8c1a19280a93f14e423343518ece1a241a88718a307460c1f085d90e353f560f38fd503312a56a4f8a94a9471a7494254a181360052a4fc283120d40b6183902ca93b0d6c7e0549b848a1622a4cc07b0f0d318e8a193ed0d063e3c67d8c62a42f483c20d941a89fb052c0ec84fc886b10d490b54978b3e167401a8014a91b4ffc36d8160a8b31b5c38b50f18ea217a4878544b8e821ccc36051b58a7246d2a1dc35f03411ae62cf86b91e4e50142ed8588a7cb167c2df52078b424f921c6c38d240d19de1c68676840b0e3410250e7871a439a48fc38d123d10561c68414a83f0e34a1d4653871a194a36dc38d0db5500e1c6944a82b30e340ac4293871a0a4a209c38d08254f7e1c693dea17f0e3485f52f7871a4bda82ec38d20b94ff61c693fca6e30e34a015073871a41ca77ac38d1de94d7e1c6941ea6130e3498452b5871a4ad2962c38d26e14a3e1c6935e9d870e34761514d871a4b128a0c38d251d32061c68c80987b0e3461e4f89871a3e2267dc38d19f544fe1c6914ca25f0e3489f4151871a054286ec38d21b9440e1c69140a1ab0e34897507d871a41f207ec38d01f93eae1c68faaa1870e34881506f871a43527fbc38d20dd3ef61c690c29f270e347fb4d07871a341a783c38d1e0d3dee1c68fbc8e3f0e3438f4f0d871a3e4a0a2c38d02893c2e1c68f7a9e130e347854889871a3c223c3c38d1e1900561c680148b130e342c445798cbe1404242407580ea1bac3c3878b1092215433985791111379e1f68de6a8531a6c8e2541d8e76191a3e4c1c10f911f0614787c0a7e31d54a464ed3892a3b4a44ac52d11290e4e3028392a13b0d2c84e4c7b867231ea9f4c57f28b11c5636b8714a7530784a0e52dd80ba4b727e4c6971f9147e618491f89107197c4415385822650a233ec1e50cf94a860f093f08ae704642b94de58d2e4fa2665c7611bc90d1e1a393848337066c6654cf3833633ca7f8c38d1fe149ae2bf92a0a083074c8204fc98afe49aa37dc5390df507de0fb8fc8854b1a8415248778a82)) (q (ReplayFast.packedGroup 6 0x13bc5124401878e1002abad41b213555ce88692cf28363cc2ab8c107072955be5578acf05e62c32ab6d41b259d55ae15882bb05cd15e62bc84b4aad307b48a05567a25e448a4bfc96f12fd55964029162aac71d9438b5561982e3f5aaafd1472389557633b91f09d931d94764555b8776391aaacc10922414c5698a8a529a1304ac0968d0897ef2fdc2768bf2aaaf0c0417c88faaaab53ac17353bf838a4efaa77c65d29dd0b7e0e282df04f1554e045909b203555464c884d5131d553e01e88e8aa9b115c880554ba9d60baaaa4c5df0b11551e945813caa8b261c26c8ac4a6334c642ad4f73940a3dcaaa1c9a3252e2d3aaa0cadf08562baaa9fcd0f226d3ba655b86cf160d133626689fe964b2c947748b1ea5a307c41b492d0aa7b017c20f553b9892317c25a55398e821ccc36155378b3a5062a7ec36b0e7a1d1ca7e55358e8a071c26555338bbe500a98dd31b224154c66ae83bd1d9d54be69d83bd1d0948a639c9228a9d302cc05c815100ee53a2a96d3fd0d7d2d5e26a89cc9637137461f4a39969e28e45ab87dd163548a62ef94eaa44f489c914552b80be507c3c380db099154a6910910c8b9b173437255278eca1902a92cc5f1f7d23063b288c0818306e40e580c0a83b1cbca0e4c4589263112a91c0bd016a073aa90c36f04ea3c6c0159504aa3f00ac10c54cb801a532aa8ec0fd0279546e00083a6aa3352f48f855178d3a0c245d855158ec62dcaa89c36f0e7a09e4a7585a704315436a8688d4aa2318441b7876927fa1cf2a87ca1d0fba2acaa86c2f111f5542e26e8af2aa13265c2778b06aa0f0bc4557524fa49e265aa82c8cd0431540e0ec81d512115406487866b121953fe83e813ca9fb1b742c44cbb99761a8c2c440a9835602a26c4cd89076a364aa7dc56d29f3272c5e484d9179515b62b684e509a62f4a949c939252624f2a7bc1df11b553d625c84b50ab611ac88651fda06a1ccc8fe54f381b63efaa78cc190abd53be62f80e2a9db36cc744849b1d1d125e24c84971dbd0ea665783a8a9d71a943508588a9d322240e744158c32185420a91f0a9cf176439e470b93ea13c461844b781b612da381c7030e161cf21d9cea11a8a0ecc74e54e586de222467154e3836e0714674813aa9c33c2ca6854df992a0b32064c1b903960322a6bcf4f039d3adea6b86b10d5e3adaa6ec1e703311d2639b87490c81536e75383b51d3947968f280f4a9b34ff436050a986fa0dfc0db90a8a9af39fc3558e7aa9ab534439c8bb0a6e306fc0db93710331534e3b2928f0c810b860fd8c830cba0b842e68588a9a31a14a67c7630e2d533610c90bf1e12073aa65c00f27bd53260df819d836e0672a63c7390e5e1b02a46c18d0302073a091c123039d51fe0f3881aa8434ff440e51978ece465aa07c705189150366328314a80b07c406353e383da031a861d0c306594ec63b492050c8d4e5e9fe91c4a707135456253658dd61bc471d4f3791123cda9a2c1b90396031a99ed3ef12ba170a995c7310e82191297ad2ad05d2166c2dd52bf923a09f449c52b385160a045965255a4aa137426a8979141a0ce44e75255a4aa4acc19c8a0109de310a959c9cd09de2f4a92ac97709de29da903c5c3183e23e28fbc90909aa241a8fac59b0b81474e27784d512de280288cc00f001a16e4a4650db89ba310a287c50f0f91431e67285c10b3619e283bd29f06f541be13f82891645419e2e09417140a0dac125502786d64ffc39e4fcb939e26d44c8856113452dee26e84ef168a2dec579856117a53ed661e856e9f1f031c87980e322053d765c293969e5f0aac15d92be9e5b056c793c1570029334e098813518d2334c03f817913810f9e6bb8e4107ce38fa78fce412656392278ec44b1e491c8617781fd0e413c360db907699d303ec7f84ce383da02440e74cdda8a64f4a36fd40322590f4e1e986df21b6107a669cc6920fa01fa666d36502851cd62a18734998300bc01581ce996f37046df848f1b8d00c63c683a88003000401846b980021ae2657c001240d32a600093b098c7000463145cd800217325a5c0011695216e000885a969300045a44c9580023252643c001267931d6000940c98df00049f14c6980024aca62fc001281d312600094048437000410d4c278002409a5b9c001284129e60008f2e940b000483346c980021b2232ec0010cb9036e00080da93e3000483749c180023ed243ec00110f923360008fca8e3f000438f484380023e3a40ec0011e191f360008f268e970004796474780023d723a1c0011e3d1cf6000874a839f00040e747358e9e49522cbc1d70666431c7f3459384fa09fc49b456f8002503c8fb456d939e133c4e6456b8ad615b457584d915cd15b627293828ad726344c784cf132112a69fe86c2894f000401883a8892744648e944658bf619021e4c027209507360fe840083930bf45e941c386723d82000c805000106ee2248ae0800315b4249934519ba0f240008747039a06ec0e4901b190e070c13c84dd09de2d1457981fd16f5070e00083c903761194188856f0ada124c8e78cc103864bd2232d34519ba124c00083c9037615bc2b691cf19820ebc6668ce90e7a1cd42e1863b0576338c38b8cb70dda31220e4c56d06120c1c88641c380020f240e181bb83921cd42b681bb0e861b0c8ab910c838715bc2b68493239e) (q (ReplayFast.packedGroup 6 0x7b495a8ead084218ec05b8261046e1704a9b8f4f039e0dac6418af7147313b451c81fd09aa2df2756c1af24d2032415d92b503da011482491d9100a04dc0999417219e004416082ab0dbe3e3c77b8e019f1606526f1c0650495001e71a8ead1a92378c0038e00a21f0cdc58a4fe383da41b48ff808d011e5472729cedf1fc632da388d10f1ca506be06481af03da1c4487bc0791f6b0afc4a84711835e0e3689880c8835f06bc05b844b019204dc099926903da0e348a38749187a073c0a8855b1f6a20143884fb582660654264920101b615fc241438d835e02dc05d844b019204cc2fb863d0c6a20141c68fb524ae4d7c35190f709920f6c237912f101a1a443e4825100d53ed609b8133239e4af47da874522aa16ac340935e9f6b07b461e81cf1f6a05442ad84b0a57b04dc09981ed097212d47da874522aa16ac9af9319253b0d6495a438d835e032440286350c7a02dc0999269071a06542648203197707b461e885a832b13840ca438d835e032440286350c7a17dc05b8137026649a40f687390e8a32ecacc8fb5155a06562768194835f190c12e86430bee03248678011071a0f7c402941d026e04cc022934521e6539494e83d7165206bc388c2c1097106bea0e92e109262ca48a9880521c24b5c85e84c901162ed46e981af16524af472093350e2255040fe8b2ea5af473c467529da83a0ea44675269862203222bcc579097144c60f6937ca19b13542708bc8a1874d1487994ee93cf07b403e92cd23fe023404794fe81930324280d131062910ae2af85010969032689880c9085642cc31b87690d6e0814a7e86bb13ce382c22582ed057e201415d90cd017a02d494e873f0db6156c25c885b24d2474c861529d8406210a866c6b70ed208140608261108617cc2ed86db1dea156c62f884524d250e242dc0db10b5430e9348aad29f142ce3b48b249ca7394c2614fc9866625fa215c5f727fa032431d87690855394e29a853714d1296629c853b14b1382e97b92cc93cf0324225876905da02ec88489e70b721adc31b863b23b2406ca7e8fe91c160aec860912d23a63b2a705c35904c20afc12591770bb61f22676c4d51401279e3b489e7164b546432049e78ed217dc2c0d3fd08570b0435f42678ea616042b840c9a26242cc06180c908560f5cad580c5253a4b5c03c92b91a0e1844305873b0bfe1adc40290d32516430c36f8fc909922ce4349839b19da198c4f3849326064b745928e0b04ce394a861c39124ed03263b4842b018642ccad586b70b72031406486451086097c9af865f218249a476550b3a21242cc06191d9219a182c36f842b2185433685980c323b2442421587690c8a17dc36f90c3a2623b2e2778b5693d313945db442b9d96031406490d301860bb48619519018a1844306860b0e761d04402807d21a60dc477a89e924d23f249f4866319da124c96e930f13ce10ac277896f1ec1430e03e80c30ed20bb432386450b721adc12b825f2186474c9af8c5f24d13b2e06182ed22120f5c859880523b2569c3058d070dbe27a64f491d328720d0c866842522d6156c76555a78d6e16e4061876905da1914813935f23a649a49f381c718bd474e4f491d32873135427789daa3a70dc4212916b23a63d828b5c4ef222927a626a84ef13d142ce3b495a681871da48598f810c1e3c74ad485d10c8e06e42dc86b70e96030c88486db07c10e3632181ed012642cc307916b1e56174432394391ed21cdc1c655c18d362ec2adfc295222156f636d8d070e7955d6aba9220ab77019c42255b9853e341aadbc0bf016e073aadaccbb0e7956ce82e8842ab631da41024f639ec607b46608ce3042d4df615f937cab5f18449c855ad8e7232ea630d3fd18c154ae9fe952d0dfa1cf2824c09321663e042258f2b21be412439887372a555656aca8e4087bb019c1ee4d678dda359aad5c64304ba03122e6c1550b9956a67c0944122d5569ea8c8646ab4b1b64ab155a381fe00522e6c1c10f92054c2e651e9a3d20de2a99c7392a65568607d8014ab3f036c24140c38db617642c483e11ed2197c00680c320fe0eaaa8cc60b0c1a5462acec6591a0d21563e78854a3f74d4408543af875e3a027aec1fb042a233664188cc9e6347ec7984cff9d9633fc6c84a238a4214ec51144818a723d720aec4811559056e0ae815b0dc9513e0ac944e96db2b3c17a8b6c96af2d5c4e7554593222b241788aa8954f2b0c1788aa69b17551456443e387e20f8c6c54183897212d40c185030ab5048e4e0812294df0a6c930452b872e300c5f9852b14c50e5e5378396a55f4abc50e8533143d4abe29b92aeab372bec2978a24ab3331243454f5d8a8a28925f6cf5d09da13545be82ef17a9233e5f683af119d565e63a94190b114eae30893aa8e234d8c59492bd0972130c3885595875e38f253eca29142e0bcc50d451f8a3e29f29ccd39905d1564e3a180db096956468849122ab1f177c9fe558d86020bec52b558ba7fa3bd462486c2ab13222400a8743027d561e88695370b8156161ef8f6ca73b4e744e7557da7c6442274fc3092abd0f1e7dc957c839b0f1c0e64d879d3e361aabed57d1c39560e59e8bcb0ac22dd2ac0c4d5205e2f22abfcad709aa2b4aabecb7b1f9613545ab898f05de26caabdc6a702420ba41558f309d3f0fb474f5579896a13fc7c5557792d2) (ReplayFast.packedGroup 6 0x9b465dd3092245327e73d8e1b045a34e2647c25d02b529060ad84b784ba4e220adca6b0186257425b815b0e934dfc435415b82b612dc8ff914714d6030c7a89353044e09b496a44b782b6190c05b80bf0186257453584b710d61d240229589253a2dc48a3880514822fb42cb4a41822e206c59c95ba896f29ac0ad8a410c8602dc05f874908ee030c4ae84b704c220142f98efb193e323c8a9802714da08fcac44c8f94d6030c4ae8c8e993f165c91e4c8f997229245c8c4ed1f8512de25b9153049a40c225bca6b02b6290432180bf228e030c4ae8fe9058e09341628805147604fc08b8ec3233a12e4a768195255612dc70e4a41a28e0d6495a8a3a82b717dc12d815b2742031406091ff084218f47058a4096fb089c51a8e74844f34541134a4194d6030c4ae8f51296e4d4c520826d24d1290665c8a4922d62df230ec61d1b9a089471b420583da4a24102415b81862574535815b10d607b4795825b172217dc66685970c6a18f405b8bed022e0ea409f808b22b6041c3518f051976320c1128c9e82b7096c1288a6b20622e4440285f7018625746668421089618d431e80bf016e056c2cb935282b7454c65c8a4919de4e140ad83a9269613542768a2d17a90ea608b8a412179056e04583a722b6323c40d857f0752056cac44cef809a44348908b7d00520094a548492999b43849448a3b03da0816102813e947701340149590945b28ec5164cb99bae386c1108e7a98433a4c6ed8e22972317dc1eb92b50c6a18f48848b87809a00a4012910d224629063a29596946b290451a42f395622a7c1798aba8b2f2bdc08b813f01ca041c7a68b07156e2b5c5648a2526f21d54240859694d7030c535955e96db2db44ea4b1d85f63f244e34abdaa0e265a535c5f701864e5a51dc27d06720ccc58e4a2d84fa28b419a8a3a94832e4419c8333157928d65158dad143510062a08545186907361508326835f06bc19c8b87160e30845a88c0d189e07f413e8400835f298c5208a2514d628d40d781cd14f50a8e15183288e3309f40b441af946a09f451240c9986a2e8419a8bca8187030c3b285fb0e3206bc0f68ec9019201f403c80bb12a22224666810713cf1c74a2c85568193030c2fd80c90e32465476481af03da44c4130901b008a04cc05b82c11fd217049cf8f4f0e7e073a38cc35b0185032636a80c3818607b40648501a1ee44c2215cad7160e28942808ac8840b03ec86740c9840a030c0f680c92036011409b8fe9057643044f3842b00fa01e405d8ff7100a4cbc12782c105560ca41888a49282e412497e83df16523e2c970442b826e04cc0228261085620141608311282e32cc2e08d071e9e32e431f80b704061c6265cd32f219e004479749e784ba030c102863b219e004440286390c6617dc15d90c1026e04cc0f680c91e5610ac9a290f321860f7c9af8a0504a20b0415583271f1e29243488ef725fa4cb42398bf2896f2bac13e8b3c840b030c0f6820500f212dc9c48fb48a030ce464c44b784ba081606181ed01923cac15d842b0a02190c3a48261100a17cc9be81ed008a04cc09b80b70582073c61e80650ab644bc25b82048a03030c0f6937d0186032415d842b026e140431a80c301920aec2158133100a080c09b8501016e18f42fb831105821c6661e855b1f1632ec55692bd0b031c646194501900a17dc9f1941d219e459459488cf011605a48538a62885707b44f38fbd026e3f6a102c84501b64bda061c0c90a021da4061807d00f2081435b86bb100a160478e8cef2182093c15f82ab08561cec31b92b91a0e3e241949319149212e499692fd17e510ae2dc8769204e292497e8cb908564cd2970cc9917e510ae2af855b096a10ac98c85df1de932e697e883f233a1cf425c8cb9186a29c42a28bf2a41b4464a914cef84b2030a63fc9cf09ba2f4a592c97909ba29da2c0c25d01850abe26e8bfc840b14043b48b25018601f42808769019217dc12f8257218254b4a8c82af100a19ec34386470176484c5248327244606f483f8cef25c20ce463f40c38a021da406480c31e3a08142c086b70d760aec8608261057e48340608e0b274620142f98843204e1b6c524855b25fa4cd664c84b917e5483606182bb0556160413085010d6e406c40291091fd24cd439d860b0c6e483299ac769204e092c2ed930384061cf297bcaad17e5160628090b3018714043b480c90bee16042dc86b70d7618ec31980c5268a4a24061880523b21cf4acb8ef507ae1b6c62f855b095e47ec55689f309ba308a2c0c5f70a021da42c052e192f213a453845098a12156a96ed56122394b5e3c384c8a57b56b47825269ab2e44325bec4ef09da2df44e944b782b200542ad84b69d5b01e43c3952325be131c06f8ff69c03341caa4438d83be2722064c0c9071a3ab403c81af11123802900cd0f1fd1465682e86bb1fb13ab61c680c9226206ba36ac5fb11810e3606485fb071a02ec764438d819217ec0d781ed008a04cc1c682610582558c39f93bb265e1b4c36a901b016e16247f494d6871b0d6c06441af8bf63e8418a835b0d0a230482e956281930e340648079111206bc700c1ed23292df65268f60871b0e340d7d269035e505c06481ed008a201482491d916fa02ec03e80791eee3fdc160825d0dbe4cbc5948e0096fb06bc80d8fe9019204cc02292690576)))) (q (q (ReplayFast.packedGroup 6 0xf7400381750d6a53f451a8203094e1f3428286db0ab632620bac24f154d001e96188050b7201b42f98f85107e472c51a9509000e080c3e640078ea617cc7dc87690c3e1b0c8af869b094e55fc2408571000e20dc8ce87a101ca05d426a8a20954f1da4361931d2b1d1df617d896f16390f1e0ad818300fa1da425b8f1d14d618dc05e832d15461df425380c31f72201403c895d04b24c2475683c7043a2dec6f0837316ad1df66418223043a3162253c5b90ed20e448de84a70d3644643e443dd84b2060a196c769096e3c740ad818300f201f4061895d154609641278a6b017a18dc7dc85b90ed24c240d7877d165228d49ff832d23960f742ef477d97922a9c2ef86e10db629242ad84930ef92a9e5e48f85107e472c52484ef149225bc88a8aa719d92f2670d8d39043e375a535c15b0ed212dc0618a6a965310847dc8b2915ae2afc98484ef222a3d82594c421261255dc5e48b0713222ca4274869b24f22baa5e4c4ef0a763d844c34b299b162deca5f8fca954f1a6c3c38b3919621cf2551c769096e056c0c180c3017629ae322860b035d12de0ad85f7018606ba0c1c15b030612dc51cc0c323fe4dfcac349dbaa1e2b724d7c9df137e27943ee89728efb34fc713821f1bb912de0c180c5018625749bf84b702b618ec9d1863f0182562c2cb8fb90b72112c8ff91bb1c161df413092dd100a091c2ed873d0d360e4496f8015165221144ed85048efb20141268fb9058e0b14361931d0d36177c8ce84b916f61df42708fca896f030c0ad8183018a4e8c31f80c12b1612dc2cbc241206112de061815b0306031431d93a30c7e0304ac5937f12ba3ee42cb8261100a176c25b873d0d3626ba2cbc80502b6060c062863b1c16030c9d1863f0182562c9bf844b12ba09341a18fb9058e0b14361931d0d36177c8ce84b929da36b45bd8dda8307165c0ad80c312ba060c43581ed1e5617048ec859b136342f41eccbed15ed060e0ad85970186060c31f8ca48307030c4ae815b20363fa40c183d904c220142cb84b70b8216747c085f30b3632cc68382370c8a108405f80b7136242f494e957f14d6203473a8dd914722922535d0670e7e323a4d8c5c10b3628ea4c7caa71319165e0ad818307b20984061901b1fd216e42cb80bf14d61da478e91d912ba06bc123898f0a0a3d4c551804d136200949f3498f83060f6413080c302b606bc2ed824720363fa43b48f1d0be64764402895d108a2f24026802527ce15865bd8fcb16ae13544d0898f0ac226ca5e4d12f253a2ca25c3d1b3216e3cea535c0c3100a12dc3b48f1d23b2406c7f4895d035e091c5358aa3a25e22249ee4a6b809a00949f389af96f626c20d7c5b90ed206ba2cbc7692656191430591c887b3056c31d93450c7218cc2fb80c32b163292102ca6b1ed9060e0ad80c312ba060c1ec886b03da3cac8ec83590686081431f86370b2e505c43583a917d9231e4e482ef135d14165518abf2afe0bc428243d9818625740ad901b1fd2231c12d8769030620141988359049a0b1c16286c3263a457c3a0869b0d2e4ff4995957f0bbe108405f80b71ea6467425c8adf008a04fcac4811107b23efc5568b8695bf53044ec49db9ea626c67e584d513b5231e0ad82c5058e0d0c126835904b61da478e8183100a0cc480d8fe901862574361931d22be1d0434d869727fa4cac2ef8421017e02dc8ce84b91362323c00883d91f7e2ab45c38ab515d22b7c54988c715d52e1eac184d50926560459d827d179126c625c93511f7e2ab43be43df85f60f7a3bed4f90ad62dec1efc2ef1361060e0ad825b100a030c1ac824d058e0b145c3844b016e476467794170b82166c68a82c5058e0f7c0c184b929da2fda0c1c55f0ab6060c25a806b08e6559a1efc3df233a442425c94ed217a1df268acefb07be0f6c8848efb233a55e485e819529da1602677c15b170e112c8ec86370c7e096c40282c5058e09341ac80c319de1b0c98e869b27fa177c8ce84b929da130ca058e9099df096c061815b100a3bec5c380b7017e18fc2258421058a0b1c1a183590662406c7f4895d0d8646748af869b27fa12e4a768b7b1b5a376c64783d91a2a33bc5754ddba3a63f2a6d6d0cd179534566778b750ac22cf2677c4931ec132969448ca4970f2e1c0ad9289018632961029586970f096c061932b058e2df63b486c294d74594abe83de875f0ebc7424505a92a262225bd3bd194a3bea215c4cb09750cae28291d0848716e431c85f7035f4ff48e4415b818625740ad9023048601f403c84b716fa29ac195864308ee4eec210824f100a472c1948f85035e21ac15a92c4835f156c0d7842b09263a22195c25d0487030c6778b7d170e46ec9dd815b06560984aaf8243228e47fc15a8fdd296e4d4c113826d224533be5c391ff2376056c061825b04a220148e5832d064e382c15b82b5298e3f7498d41af8ab6327c6778493035e4c52677cd3f1c4e08b474a4b8782b60dac0618b870c86451c5be82610486557c05b80bf191e28ea5c3c36b018617dc12d8251239633bc22580bf016e18d431e91d1101a29046478b8699df5074879930e991f0114ac44b7d8686056a520c5f7272d056e520815b00f229ac061895d191e190c05e8b7d261221aa666ca5705ee28f25bec15b191e190c05e9147148201e403e8a6b0186257412c880516fa) (ReplayFast.packedGroup 6 0xf5e25d825b009e3e6c3988fa105560afc0f8928907ae031c7c78b53011610aa5a9d1031dee05a4533897309e2298a542d1e3150a16dc5134435920610d24b3d3931c521aac716496592ca0a04146892292cb259c13f8b549207240c140828d1241240e5a9827f12c910d69248b088377240ca268903086a06ea654cc81083932967d58278991f35dc00d8da698eb1f0c543ca87206a316600985fc97d74d447848a6d27b24f7a5f4c2ff16112de687c90dc96af16d42d88acc946f49c413e8a36965f49c41408a2e953314f450844bb900a013c54c882704a212ec4358b29239a1f0c70e4b29a2aa009c8a9809104ed12ee54c8a6d244212ea58ec20d0b112a9ea75907295473c241714a99862a12eca20909a82bb121c0ae4a6b8d421a949af914694730d3418a49ff836a06624edc769204d13f629284fc8c5f0a3c31749b1836e2faa175c42105d51c86141872092bb14ec66346dd8a5a43c2309c58324d50a8e36e82a287a7184c1e9491586de338a466c1fb1199002e1c4800a83eb00640fa477f86ca1dfa463c007243d10c630184308df31d4c37c48c1851e4f6a43fc0df285520fe1468a988fb70cdc3ed4827800e013a200c711080229c23d5c915104d1d2688a8a590a7614e417d8a2a8e330c0449e46d59e660834931465597e62fa42198942892f125c8d7459783ce3f6c79b456f8e923a22282cb7916c60bdc5e744919e6e01fa23dc76d1f5901860308ca88897467c2254475896a12e42a7848488972b0c4828283152503764ed8ad681673d4c4634007800e112c08e81191fee001c22580b3023a03747f7804d23fd112e059800701ba054618485ec81670544003836d0166045438c80070166037423a85f7089511d6059800701ba4cac93040b3800e03740598f31221902ce0598150881f2f0c29e8a4e87ef3c2417342db8ade14120a8c0dd000e0fdc8ff82db02a217dc183955482a3054416dc2db07ef0fdc20785f7000e0374225d4eb24c1103e1fb8151800e054406e914724c10fde0a880dd000e44240268a6d1e12480c89b91470d424d7a1f1c3f7264215c2175c3e319fd054606e800702a247fca9f85c085b70314225800701ba55ca0a8c00702a248041e490c682a30544003844b0da9054606e800706da43cc9448151008a338c825941482a30b6c0a885f725120374003905505d50b6e0a885f72512037400382db05d70f24aa542db82a218e431987ab0bee17ec9448805000e0db487c8fe901220834a8985890caa197c36d8c750ab612bc4ff4151a51243cc06e800706da4cbc99582eb24060b9c2cf8f632756413c2cb82c10b124374332847b08ea27fa06ec2db0922103c0a8800706da1a7403e80b500f23c2405e81cf01ba3fdc74f87690c6e446439e4491800e05442078e9f05b6001c0a8869d0ed2103c1b686370e7a197477a85db08ef0ac413042db82a21da420780072b7219120a8c40f000e0b6c23b8491228e0a6c0f6815101760ad478c415183da0544836808f011a0aac8a04151822a0db40a8956b04c11c66a9180bb060e1e9a248c2db000e343c8634151816e56dc61e806502a24ed223bc00705b60a7486742dd89223b6216dc7191f02001c207847708964cac16d82dd241e407c11f803321a90fce6bb8e4107e6392216ec59d05d2488408e83aa85b70b6c16e93988e933a141f78e8c8e6f0bfc50d4719800e55b400382ab2a511b568ec92ce8b532bbc56182ff1319103e12e8007081e07b408a85f729d617ec1b6925b060e0a7414d935f1a0e414486782110c7a1cf4372887f225e55a2207c0070bee103c36a93970b511b562fb94eb06da18cc31c863b0cba4a249af859f05d116a620780070bee53ac14f935f0daa47fc17485a9259d1b560038a6d1e7919de17e82fb134d15be9ce82fb06022f7a282cac9160a0bfc4c844b79a9238d41168eb0881f001c16d82dd0bee53ac9cc43f18abe156c28184b487bb1d3c20741839d120fc46c0417598be13220adc401150614fc53840c385e22dd2003c0070bf6030c4ae815b03063b2443581ed07ba01e40ba43dd800e17ec061895d02b6060c46087651e3a1d248ec91f507b9129e577939b15850f764d8886a878f0d6ca68415b87ba01e406183c702b607b4984415b82b6129c1ee80790b8216742cd9122878f0f7405d83c6894f001c2fd83dd02b616e412c94e087bb056c1ee8a3907ba056c9d180c1000e41743e6939e87bb056c80d8fe9000e17ec3b28f1d23b2201406181831966505c1e38637017e02dc8fa86c904061cf436b83db1df628ec85e8c8f0ade55fc00882a90bf625741ad929d04c2019453c82cd290a1a2437f8bb7165e1c6452e43c7800e17ec764418382b6001c3b28805018616e482e81830c6e4c0c003815b20ba1ad49cf41838bf61d94868932b0c1619dc361415b8daa001a059c24f2061001e059815b0c1a001c2e0417581764c22059c15b000e060c03c80c3016602f405d85c10b3a166c65d40b382ea191439b818300f2030c1e381ed270a22247a880b32b110f1e0ad818302ea4cac00380790b821674891432da89e073a0bac25d0305001e0c1807d02b61da42dc800706de40c43088fe90b2e095c32294090bde4834a884007878e060c53580bd02b618dc2108aa3065a1da425b8f1d100a16e403c807d0186257404f93092a8a)) (q (ReplayFast.packedGroup 6 0x16aa16ece53196e126c16e47c5851622aa148c7c505210f9e5ab83e6965335c46e283ed1b750f6e2c183da90b72ca48e6450f8a1e216a63ac4b50972322427f91ee98cb4d3c56c85b115b5140e28184848f8f156c3e344b19bbe12c2630c50b07c131666bb94b31c892b7e56f8e3e8b47168c5aa45d58baa1764421872a97d71d8c3604b63aa7249ea528d45f132528e688d84b88a171754a7344b18a1612c24e6cad908862b5a03ac49b00e911fe27f847e90eb36341f58ec08adb51d421f843d121511de11e91cc83d307a4883442b96e65412190d55b1c81081646e89e10892277a05fd03f2b2d02ce402804f016602fc0458875104e273473d9291040a10ac23b93ef22124d4453691030ada013401292ad089a107c19086df14710c86130918f1b160c84adb4a39858e0b146448c60840b514c10249cd904e10ac027847727de02fc884935114da440c2b6804d004a022c36293e7058e0b2c33d89cc946f188c90a4875904e10ac0278477017e44249a88a6d220615b402680250116330c12d93ef10ea17f42c186c527ce0b2c4e6c68704963efca4294db09d213441b989cc90eb1a143b185f929b115b69ef92910ad911de026802526a2013c8818a6d085602fc04591090166209c2e18a39146e3f7c528808b08ee21d420f844d1ed928de41385c326a2013c536842b017e022c8848fdf146e294643584cf899e3a2a51bccb10b86440c55385f9146d28e6536842b2212013c0598f5517d64a0c8e6886b04a23bea332cab1050a2a32267c3b51d0110ae05f808b26a2442402780b3104e10ac16082bb055629b488184cf249a362c7b688451472493415582bb16c611343a0873b0026175c6408e892632199251cd3df252247c2267c04d004a4d44027910314da0aac15d842b017e022c88480b3104e49346c58f6d099e294463a8a3894a33db415582bb27321d045b144cf9eaa5034652442b817e022c9a89109009e209c215830f05820afc128910319622a1c62c85f914a216fc36f857f1a2a133a62cc08b131e28da215c0bf01164d440278827220632c462c8fa10856501262cc827009e32c4026802526a2440c53682ab0b8602fc045831518ca44dc7bd8a3696af16dc5ab8be2946f10ac46744cf9f7e2ab412543e796ae2b2a05fd109009e02cc41383e7017e28dc62c91331d2a2b7c71f83f3009a29b40128e1d255a2b7c71f928308424f9c9a58e7b27fa4a145bd84cf1f961a1c644810909aa45ac92a902f13993a7e39290849d2b316451b882728824d2c661ce7b1d2217f251bca3701662b7c71f910905760aac5368d8b249928de1f39109104e330c2e891b910da101c51b916f27fa1d8c36b9302946f013c6618827146e4adc8b74cc3a882013c1f380b3104e429c62c934b0d6e39ec661820317d13166a2088270b864d2a51cc31514723e6a1f9c405231a456a1f3d109009e02cc41383f307ce46e42e8944118b2514a23bcaa705c6177423b4e9385f60bbc4dd4aa5954a4852748c6851bcb1d8c2544d8ba85e2b0256fcadf1c9133b66f28f7a9977452c8804b2f8bf253ac5f4476b8ed62cbc145927097d3004c5a44b1d9f7e2ab256fc3ed1aed15462a881a0957b2af45b643218642466415449fd84822c723dac35b29a91e0e34e90d48adb4f7c6768ca4899f133c1ef456b8ad6264c5f48aca8ad71ed43c140b3900a02cc2b580b3104e27f494892051b1648142b649fd904e2b7c65d89fc9cf715f42df4cbb809e1f0c65d90c909de1374aa98bfc93fb39ec05989fc918730941ef44d389a6230a73dcadf1b17209c65d84f31782303c1458ada95bf2b7c0598e1d1b16338c84d82afa8720abc4ef4d8b904e4c7a677c7fd1c412b7e059856d13fb1b1434389b3a9822b7c2778bf28adb3d0470e456b9fbe013a267d4fb0ad63f1417d82ef099e26ca059c2c10165134e243856d0ad60a2c26989fd1411134e2699412997727844e4828b1311309627084e91412264414589ce94770a3465d48c3984a53e4145856a864b0a2c9c640b3904e28ec18780b3009e29b46c5929119dd092e461936e816702cc15d826114760c244138e7b0d6e1af480d931f100a56540279109009a4a442df8025219215f4125836b0e7a0c94adb4e898576098479781531bc539ee4029441269531d63998b63889a107c560d1b72906447251dc2bb009e28dc18a8f9b0e6228ea51bc04d00524b3a3b5ca3714a90f5e59a8b3109e22672059c82707ae013c0598b630ed631d2552c28515160bc44c0498b93162a941788ac09a7f34fc5674de18a7a25d26edc335156d36b64c28335132d362e3e191f1219134fe1428a9c96c70f5c18780b3009e209c63a498fa32616fa059c80514da34fc1eb804d004a4ab4014876b27ce3874059957e87bf263c1ef8b6305ea272a6c0c4e109d23f2a69fc2c126a2209c0268029004a201415f934b0b7e15f42bf953726c634544ec84dd17dd345625a84b9090a15342fe4ac395862bc419c8a1e99df43243e14ced8cf6512a671c0b327012d4e5a98e4a998f30241458bbc98eb094463a4cbb851624e2658c0132621318644e856b1186133c272856d04fa26825aac7632a552d4e24a8e4494a317e46304a47948e29d419a8a50897706e40cc43d78976013c7ef84bb04b6013c7cd8733104e3e841eb80b7009a00a4215d16f2225) (q (ReplayFast.packedGroup 6 0x3a6600387aa9d2f1a247a24e959a0e1912743ce991d361bbc74b4b598eaa47a24d5c9ab05f60bd45ac49ab937a0bbc4d545db921e23fc19a88fc86470c8c2ed4e838d323a526dbcdb7024e3522740d50d11fd388e71d8e390dd638d26e6cdcd044634a216ec2dd07bd36b602c953c9b1701a46c54d8191fe23a419c890e9a333a2ca3e8d3a98ff10ec21b8908942f28a417c8a16970b197462482cc88e711cc7c848d383c6076446945238a7a148a349c1c90d26090e1218a408d2734646c081c90c7654ba2b0cecb18fd0cbe5e08bbd09e227220e4c56108f6395c0a087a71c460cbc8a391c52776190c5c281c9200640843b2823f0d262bdc15a906917d91a4e0fd8c83098e42f4a3f803304da372c07e90690d262ed22b0c32f228e47145c2910d2242047c263861108da11bc2b084cb005e43722b0c4a10ac209b25c2c32f228e47146d6814108f6414471181071709388e1978bc89b5b0cbc8a391c51b5a346668c910c9b5b0cbc8a391c51b03089c9a94d19a4424bec4354c6991fe3d844844bc99d160f0469d4b6d98d201fa46fcdad130d1c6679e88d482eb54dc2c4940302e916a62d493c113960c045e744bd897a0bec38c44bd91b60bf4472432f897a050472b8ec1065e167c5b68e231b02085431b90211dee237a5c2cb851eb12dee3088b7896db343c197456193fa4082197c805065e1584ad884bd1d5a050408387ad1db12b9e122930e865f001c2b095b1097a3ab472b8f2308f605043d380fb035e041c08185831f7e0cbc8fb8e1d15ce1c32197c2cb056a0b148f6832f29c221d45e44561897a05040838395097a05040838f59097a050472b8f2308f6072461944bd9e7656c425e81fb1b02320c31b88df1dee1ad46b782b71e0a4a3225ec4bd0ac23cea3d6c7ad043a08a468c47ad9a56088c6e745618ed206bc62b891f0f5a2db47298560897b3cecad88b7b1b0218dc46f8687072a12f26c0d5b10ed2500499586451f724a34ace86c2897b2dec0fd8c831e76001cad8952f0c6e237c35c8d6f097a3a0c71848df8ed24c743618b7327fa3c6410a44bd98ae07ec64186b90f9a1a1c6b786db1d06411c8e094fb1c3a3a1c1448e81097a237c4ab4b7b9e7606bc48f8c570ed22dec718869b24421b0c3438d8115d613bc4c64b7b9e761da43d6880516f51eb634e87ad056e1b0a5bdcf3b0ed2001c0d7891f18ae360470e844b0d0e1b0c34d8b7b1f9613542c989a09e7b261c14189809e774bec79d886b221a343c9104f3ba6a6343c4028c329e5f201493b4f2b81fe1c7a78ecacd05062a6a782c61121f23c1278cc2411add3c1686a801121b93a4e30890e69d1b11b425a4c339c3a34ec10f8dd88393041c7ac8b850e4e065495581c905fa13446194b6d87be138427495451f8a273a0e4c1c918812af674693b91d092936524897f09e20ec24bfc96f12fe275419989c6876329341d846e596da3a4c55e45db8bb61b92174d41b05d106b608b95b5017e1d040d691ea9aa30f046a84ef78bae52f276ccae715e613445754ae789aa13845734ec9800e2502711c7691c453b060dc81c702853ab63b48141022e3df434d907f295a06e432b95bd21f53a8e003844e9d2b1ce434b8e009d1342f457b4e5995be2dc272bc1b7202527de4fb890c9c473fbc34e82b90d852e1628284e109ce2e145ef42098136412a051c0a30412388a729c69b24f10e96502858885d348841d28f470b4a0ba26d1c61b013a09ea59cc8d5121a0bfc47f44bf896a12e425f8b389a1334246d14d6f8b3e35ba718d55109de542a70fd115205d3856a7582e49bf7392c6d391c31c2536469468fb88baf175c2ed87cc8ceb534439c92848cdf1a642df45758cea15d4337480b8c5a202c63b490789b2241a660ccc12095345622191dc8b4f411c263cf2904da131426385a70bdd047e3938213241e085408f94188307060c7424cff960a11244864b55946a292c5aa85b30761330e5388bcb06662e82628d33b06f61d64628451f9af214d428f43b187622e5419b8be6974b4bcc7938326973f1a149b683c6971f17a48a84a47973e2f0c1998a6890eb21d45238bd1066e2e3a5aaca35149616cc5264875948e0ce41998ba485d70bac43a8cfe94db21dc53845a199da16845aa49ff9d56122c75148c3875e36440b58d708763293452b43af82da059c6e040b9837a27fa026c04d01672014101404d816601340128029009e02e405d800714da0ebc16282bf056a0df417183b1049e201480487c511864f9c5bd48c38b86230a1d8c0b3009a013c1d782b501720b14165825d138205e48fd8487005202ec00383b1049e4a446618cdd08590ec60278007016602ec026802901720ebc01282c5057e0b2c15a837d14da0b8c36285c310d6387c71183b11c51230e435933e875f20141d744d3886e4eb21d7c04f000e37ec70a8d1508ba02cc0268029004a4f9c05c89c1017629b49a884d3267a4ab41d788c30d0e140a269c04f000e37ec70a8d1508ba02cc0268029004a4f9c05c89c126a21aec2819133009e001c26945038972140c25a4d15816634540274e15809e02cc0268029017656526fdc805009e02cc00385c31a2b013401480bb119d330e7188e591c2a37eca538e56996f062c0bf81ce99634c9c1544c818e8248a23e2d3870f8a269413e89d096af0bd45c548ab8c1a) (ReplayFast.packedGroup 6 0x17f48e68f2105264d2c3b594db146a28b452582811e09061e05a804d060e0cb48c98fcf1f8e00c478c417b830e05ec4e0478d80fa16ae1ac82928b434624026451b84ea09e412b8f80806300c4196931082b3056428d44bf847e40220b4c029278900c619680b5118e05a4014803082d30b0446380b5065a168405d8b25026604dc0b4929d097d05a646380b5164a0c4419680bb011604dc12d92b51b4a05a22d0d19322f100c68c9916f0061132639884c88a4f492c27684ef13c50cb619680131a210cb619685f90b424ff467685270b55168610185a0865b344405a8b25026e04cc09c80450f1a233c05b844d083e080c196478d8bf2022c10188c31a0a3194720842d0f1a513c6514c65811602ec2268405214e319472f8d7b14c613b45334f1991f24d2a688c8c708ae233a592c04d0169245605f910c918f4f4405a48c38e021c24ada8caf22f102d605a8d2b263e02d49a440c19946546a05ac0b5164a062405ac0b5131e02d49fb903f016a4f940608257239a3e84a3587c4818302d446186b7207e3e849f280c1278643245a4844d0126227483682bf0f8a3dcc272824a9187170c05ad03f016a230c12d94689187096c12e88c3207e46ec8ff88c7113a113404984ef20da1f12463c6f3122a0ab468845a18bf21682461c0b50bf24ff481f8251118e0304226809322720afc5f487c3113a1dac29d88c29a233d4c90940b584ba40fc968825b0169231e80f88c6816b097481f80b5150f07b48ff813d01f63daa3a1cf85230902d605a8743207e0c547059213149a0a6c79892548e87097481f86f323760ab45269212855b418411e908a816b0d6c81f904f03da412490985f904062a1c898825700fa01e405a888912a21d0c7fb92df060e0ab40838f191a222c649554a87a07e07b49ca8257150d413e82492cf0629412671e903f241e412412e9130a09317e418a94eb04ba47fc9cc4e3d84a23e12695cd2b076e38f24b2c965153a2c2c143890ea07f40fc22b8b24874f4f8404c809d074d0a9e78382a7201105a60b48a851c8d40fe22b8188a06344b42424c4f893a45d2606d403217914be606852f189d409e471828111ad2686aa190271342269a813d543252e4be27b9c4b9258e51447b950238dfa1c146375013837e107a804cff104e53fa65868b050a7a28a27f0c28d10bd3f767c2920e88fb11f45564fd5ab2611d24d0c4d709e226825a6c28d04fe2d327e5cadb1ede2a6a7e4ca2900de24327e3c91f0bf9390e7218e4b091e39127ded0ef00fd3ed6992909c9f37407c8db8ef29f232fa43848a6a9f1f1aac3364f2b82fa50fa52cc07b002914ae03d852a8b4707ec6418f2a8a57079c83e89508a4f07ec64185f90b4633b21cbc3970a4e14aa207ca59081d2c663b583331f1e228c13e8b189f1f0a2c3324f89949628d4664828d11d93e1680f941b1e0e4f541394f81837e06dc0cc40d784ea3c1c13987410e763fc406b93229efb3fc478d4f6ba20641b27b1d1cb23620f820c4c1891ec60f046aa4f6383123b32592d31f24ed25de59284ef09aa25da7a9c97f09de29227a8d20f04264e44015841e9d970c9c0de8eca9e9f284c29e897c9e8b025ca504f3d8e664d02620c6ab0ae92f26511959a97172f2447446498c924742268c4e709a2310207bc60501ed132653584c883130ef41dd8d5a82fb06240be81ce96bb1c0432f93b2965f166c5a44a4394862e2c19b8b5c86db0db45974ed380d61e1a1bac33506e93a964e98a13067225f2461c8c31d49150e76985430a822b72769ca2b0a7e2872244c4891da52ce64bf8041146929b659c933a8a570e5c536852a999b045c264873119993cee5e58a71067230d26edcb071bb62b2278cc1fb04da320c2658731017d3b068e58bb51d813b4e7698ede9d830ca4193865f24453a6e2d9862a9c0716cc7b545278a56149c2a08a7a8a53055428a44c3950614a453d44018802130a666c7390e8256d25e4c90f066e23f25ccc06f01552ce6430862a94fb0c440264a6b8e721d043a295b48b0306542c04905860e0132196c5d108120cb2436c86d0aae0baa450c2fd12f91a4e5de8b9914c5072674d8fd481471a4c0518a4103911eb63d68642913f3b8c7f08dc28d27028c3b486930b72072431985f726be4ff43618ec11891224e003861f143e2284482889f15d62bc43038ab48a371b6c28d40a38d264a1c0514505999a29f2253c505094d1eb6449844e81471a4c0518a6b08f62f245b88b39000e1eb44fb8a7d00de380a3d6c7ad1793028c5e44a6b94d64142756c90118fe111456b4ccd999a0bf41778a429d1f24fc29e88ee9aff0ce48174cab8e2241c460647fd81421ff2654ce1b1a7202846bf40a3814618ec0e441f5819a07d2619cf0b0e2d1f463b2928f0c89028e349847b1672028c3e88dcd16e2001c3d689f714fa10ec0378d8c83072b0413040a3967207241288f5704b617ec051869308f6001c0c1810705963874619844b2a023a3a0c1c007195618e4319847b1e1a2e149af859d140a387465481830f5537361ac8eac9a2f3734114821d1a2d3c168878b2c8fa34144350859b26be4caa195d4eb20a1060e0c1832b0fa13b2e8d88327037e525a756c1031fa93a6e03d88891f8d28f617a8a3c9c07340c1e08d9287230e441d5800d013621b47014b3984ba072225ec4bd1671)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b41799385000e0194ac48e7b0b864a4498f85bf27fa4a1404682c7056e1f348d8869127d61132046c07703da050c003806508ba02dc2e1931f292a53cc1798e7b27fa4a149f28ca5270a562499e8395263a4e940468131058a30f42ac848910ea092c717408d800e050c03293e505e639ec19580b703da4e14ac4801108ba170c98e93a505524ff403b931f292a53cc9428ca5267a0e542d680bb08422ab416688750496096c2af8c59181213545f7406580ee0e540a181c705e607b408b813f016e206c06a938502ba05a486e872700ee3f7c04580bb000e0b141659589187a1b14032808d04c22d4c2ae85f91f21071e0ae8143239e101405b81ed05e64e148bc95890176203403b857f29e60e542d283a7208e0eb40b4808b000e14042d081c7059604fc0de919b072e155c7238dd31c4e089476c41c78d8a259c30e808d1f860ec464e8ade82bb050c05b815d022e42f4923869f038d05760a180b703da0bcc9c29589002201dc1ca80bb1fbe14040ae813114f20b2c15a8c3d00ca321c123925b1a223f1a123c6c5000e15e404691ed26960eac4ff415d85e6050c05d80b700ee0e542808fdf03da4e14ac48007027e40b42bc915302ba0adc8d88613240a19ec8ed8589048e3b0c2e882608c27001c309461d8c3a3d62309d34b25562c64a6d415d8d8a0b340ae808c8af308fc42d45019fbe07b49c29589002201dc00382c5058e093409f902d0d8a216c761808d155a11fc24b43ab86e64aaa0a1c2f3270a07b40a181111fee4dfa179c077072a0bca190ccaf07550bce00393f70a0202dc0f68007016a02ec09981cf249a019489780db061a0c4409b807705822ab41798321048233342c0450183da1402288c28b149d134e7288a2888df134c4e643fd984237c472a82251ba10fbe3328ab8811b170c17984a7049638a2033c067011a1f221f0c70f12b90c8644f824b1c8d0bce9bb93ce838f01dc0f68c3d2b3d04160198014818f0fbc754408d8a220f8203bc1ed011a041403b80450f1901de0f6808d020a3f8c03b8950811b02340f68007018e170c03c888922b1031e402808d018e02ec04740df9a6a34ca063c08d00f207b4083895081833c847d3408f8642022c467408d83da030406381c5011a023c7f840c7818207b40e380c1018e20140f68007020e04fc088811711120bcc34480df04a22c9206fc00720da03040639145100a041c0f6813f0222045c44482f30d0e170c34482b72362098411b806907fa001c5f680de87fb027c2678f4701160ff47158d73191e33ba179c579059a4e9430982a8838f04548ab40df8a0a55bc90c8b7105e61d442f48e5d166d031e0608fe3018e01140f681c5011a3fc2063c0c103da031c0e39156818f3f8c00381ed018e011406f80c1100a56dc53c881b2b1204441ad9009049a3b0a06fc1bd018207b48ab40c19fc604cc06f82c1026e20140f6800727ee080c25a81cf2b6e440c23780c1119d037e7f18137100a0b0425a80df225e0194003880527ee00c49264c0994c630245de8f6b166109ee823827b1b464b2a6c3cd871d51402622683d50f8d3fc607e813e990332049304fc7935a524caaa4fc58ed61f0c29d889c9f4f0a8c2c44f739fee47fa03ac58f00e93dae302902a9e334b8c52b467d8cfa3c640ed89389ea72c0c56b85e9160d3d16480890b0bd2243a6fcce4b1bf2384ca538e4881c707140718f449ea314c429e8afa9bfb38d47318e611c2e529c6fe4f3195722a3414388fc9e3319f478c89ce91a7501c4698a629a6b34846948d35294e3492794cea71dc639bc70394a71dc13c9e6ae8d5307da340a603c01108de4b5a541cc070a722a0a78cc1e329ed3c164848535121d313e810951f04e92f6e09b804c815302a45d44b5d84fe2caa544d0eb1512304a541cc070a422f6a53dc48116ba28aa297cc4f01c5124e297849314c62a0c2968a7a9a030c9c8d88f269237164c48d48cd919a4d7a62ac4df149a327a4a7cd01145d1096212895308523052212c425087e253a544d0eb151214ec62a43e383c60f8a5aec53b160d1c7e07c871e865b0cb471d49dd93ba30a45f9852d186927765ae89dc9da701044bf4e5f8bf250825b3cfc516cd2d762908539185d25762fc870929b114be4ae852e8f070c243c145878eba161a573c5cf16b911ce2a784728dc31b8457341e980fa07a272ec51d1089043e3ae810e99731d04a9947a980be460a30ec61d1971147e9bd937889871ea428f84c29ca32bfc2928b049c4b0dfca21837c9c43423421a4a17942e25a270cc1bd038a3b4a331c0e10cc634426ffcb0515520be44c84da5a60a4bfa469c1df11a535ee2bf86a1251934467f88ced9f563c6a664d0f904161d048394ca39c4a386c6fa8e21117a383a38fc1fb19061c7a503c521140d29ae3988a6a8a87150c2004ca19a164f5c78346778cee2caa64ec489169232742458ca098cb19ac9e64ba583c64942264d2d70f0e1322592d16f1d8524be17e82f7124923de47c89668dab55ec36a8f288a5f4aec29748ed9f4e23b4497833311ed28b6508897b06722742463c26d1de63d42108c2a3174a08442c442b399920acc58548c3900a02d2196ce191cba37fc45e8e50816b02d40188187a7ee0132018c0b5009a462412d80b5009a061c0228307027204dc018832d23263f3c12e82510556) (ReplayFast.packedGroup 6 0x2cc31c86330b723bd436d8c4918c221b42498aad082e502c3d48ee684ab001c05985f7072217ec40286390c66095477a8c4914fa4c7212ac3531a1e32ccacc8aad08963c1c12a851a883b18e400386330bee201431d9277009e02cc1c887390bf654ec20e85cd03ce309a20ec007100a18ec93b804f0bee18e405986332a763bd42fd839107520eb48c485890b3e2fc43e386e30962105c57b894104b609447508f5711da0ec426d906e872318e43a58a0527fa17021b7c41d12810da61b787af074e317c26341758b3a18ec31c8633000e170438d80a30f5e0aec15f86bb26be17dc441873f06d242b442181b50db605d41c848838b3a12d4746847107211cfe225820318be2ab238dc2511fb91c1e2e787cc8dff170c68780a28cff24147e7467d804e13422bcc06d214115be40280a28aa308fc15289fc899b13fc8db44bba412013223ec8051ce5113e00388c287fb1b3c19b946c867b3ea418c87b90fc20cf21d2c7b30fbd07ae0f5855307f907ae12b835f006a534c1d28d0508ae0e94a1d807b06be095c7e090b9006a1ed40f58805089e003c86a886b0ade4cda227c3a52876095c7b2867f06be49d468290b9006a1ed40f58805049e0adc68882e711f221ac70e43fd806a095c3da9120874b095c01a87b52ab1095e026825d0bf6382c22b8cf9100a00d40188251089e0ff412b943b05960e92227cfdd19d5095e2fd8805006a00c42a983e11eb106e603b9526827b184c96640f9815a52ac33e404b81f244d201ac04b100a00d403e813d072e095c0f5929108ae33e49f2827511f2326c2bc413d827a1a1402585c2827b0d7c025803500fa1c740c08193031a06e403d8889027a170a149c731217504f6a67873f184e04f20dcc03506be4f2c03e880500963e8c22b8cf91c8224d427493f4806b00d41af8553262d00d6025835f089e06840dc80350c26023423e80770b861d8c9f294d10e721b6402783ad27ee19e4a6f403586be113c05c81a900964c7c01a41b9838212ea01ac35f089e02e42a8804b0dfe2ed415580350b7a166c266403586be02e47c081a100964f9401a82930372023433a46ff900a012c1af86ff1a16167c34294e1072e0b3237fc35f01723e04402804b006a42fc8bb845724ed11f638386ff0d0a31ba227c2bf009616fc2e1869925090e960f5835f1eca3be479e82511e36013489c845711f233e472041cb8e0e1bfc62483a48097001c025844f0bf60d7c3e840e3a46211f2025c9150bf6001c1af871b0aa60e544e181bf036e07140e5809d0136330402580a312ba0b0415585c12ac6038ca9b888293870d7c48a860f0e3625742fd87651ee21704a0b859d083e324c7b4826092bb17ec4a7c5b929c11ea64a1844517e51c6e30785fb0eca3dc41af871b28763c2c3d4859d2992107a48ac2cb0bf60d7c38e95632022417415f8103119b001c687889f809e028a430d05d2775216e05d8c2681a7034ca91480d8eda400a3ecc4871f7e12222fac7650dfa17d4319940f07491f2630993d08f5f4394958478d86221a1c98e444d9d461132377c5ad0d891af608d86408d3f193c06691e48d230a2c17d837a8cbb180c21393748c7f013406246358c6a1d7491b463596061d5c582423b8b9208ea30ec7d92131184e022804c8b5f13bc4e445ab850a0e4c4309032871b0e345de81dd13bd0e360f2838c8b4b1a2438a458189ba2ee22bcc5c30b7e166c3b1873d0dfa1b0a2aec5af0cd914961aa91968a47148c5128b0715e611ac7a845238a4614f42928af908d62c02291ca21145611ac2914503800e140c859890c8a07001c8a44501801a134602680450095131608b817484ef1af431f85c2832b16040ca84d082372014101811b0c76230a08dc2770236115c227863d0c6a17dc26281390266012c9e88c2716da008c85544c594fa012401280291229046e160811a875b003c02543978bf602d208dc277075a04dc09c830d100a02d453e85f70c6a18f4128839700964f4425c800f023654942448580875b013c13b43978bee508c128804b27a2309c7ab800f07520e5c43f8aad0757112c9a54397aa76140a179cf6320260c9a13bc2c104ba0bcc18383ad057e1efc829830d0622230c2fd863d0c6a201413b94dd04a240841d5427784da17dc1d4905304aa0d0c8108277072e0854007857f1f7e2ab42259348875b0aec179830d11860afc8298f230bf61efc18894dd04a20eae1558805064e484c1d88a3511da16dc9a4827f051200fc4a7411b94d602fc2628e1902362d2a1cbd53b119a12e457384b485e7230c31e85f72a5a17ec15f880504a20e5c7ee92cf05e50e5ea9682f32af64432179c315215e0bca0b7c1d500de05ba195c045000e137c4d0828124350c8e235849285231cc4a2b426596362822103c20704ca0a443d742f3a9ea4482123c5e91be6099470641eda222270a0e3c4b9291a1e1c7ea41698dde4d94733415d9cc21bb473141438cba0c8c39e40b7a24201160328103008a070403280b700fa537205bc35900c902362e18e7b2786263c9fe8b48808b019404694e900ca040c046804500ca07b42d5408d950e01f403240778e661cec38b406580ca07b403b90cf02224f7203bc077000e4fda03bc077072a0234032808e811b019404680fb1ffd023603281ed2a8d01960328077072a080a032c143016e)) (q (ReplayFast.packedGroup 6 0x6ec5ab8a1283770c0417b89ba834f386c7168e2b034e1bb44e38baf09e22eca06bc96501ae1424a1a93c72345035e21a80d703760c0481382f7051a26da0ddca17066e3cc206bc435009a1abc21a8d4f045206ec52840c1856a0afc290804d0596137c127825d04b2035c060820f11f24fd480f85af1f120acc06f82d3025a353a169d3f505a60b546a48eb3045248542f4894885ab1bac0968d4c85a7039428e90111cd24fd4989832d1d0248544c5828f0ea215a4301808915422ac450d836505a60b543678f9706361f6a196c2291a89037e28490111ce9030606b82b5057e148416584df049e097412c80c1268e404470e825d0596096412784df0a420afc15a80d7018219d443540c1809a03043728e1b1a4e38b46fa8e2b1c1e529c243810b01aa073459c40c1809a01b406f8d0101820ca40078ecb298e21ac80285cc81bf1b4c8089435278e0cb42478ca3009a037c096897f1c5d123e24786ed1c5d1b4e36984871f791b4e02680df1bfa4d9459c8e388d67013403f9449253632642438693946a3b4c06f40d7857e148416584df04ba09640c985a302123d941ca80d70d2614241ef8ce30a7e057471a46938dca38722fac37f1c4a0ad4398928c8a430afc15a825909be146c2908107228a093c16580fb0bea23e41ca86918b7e167469545f596c63df2290c2cb0d8a1482247ce5b091e39248088e608b9b34a470d8e371c7608bc3568b09159a243475a875f20ca198454d901f15c916be6808099082d148628d8259228a0b2c26f824f04ba1e9c72b83270a4223e49e682731e363adc38f80771f111486ab8934889bf0afc15a84df04ba14848a390690c86093c0598cd32ae2028c38f87430166334ca24917f1cae4084954852d883e1132290c4df049e040c07d85210b3e3e4c810917f2095148626f8107057e0e5428d80a289bf137c15f804d0212168c1ca80a289bf0afc127825d0596137ca2487691d061b0a26fc04d04b20afc15a824f04ba01fca24917f236201642b79021009a306c0fd8ff50426412c9b48f330c86534c320841f08421d34961852105b63d043a48571106a3e0c52689a109be27bc1a9901c8a43013462a451b8166334a284ce871cfe39e43758e7c89d717d481144b19ff2457224fc3591fb504fe0f38103062204fc0f383491fb62222228c451160e14b456b44518a422fe21c0c9f126110a961d39100815701b405541f18ece07c41c042919e5a3eca0ddc30105da137c27887271bfd040608082fb06022e52080c9c505fa26f206bc20f11f20ad416282bf0596039448f80d71c2a08dc11e81bb10d654e487380ff02020a420ddc8f90596035c11e824f041e0afc9fa804d058a0a9449a845101fe439c0dd8b63044d06ee0dd84e51bb506ee47c90e51a7232a46eb821f1e0a06ec6344451926a3e249748e7f091639da152c8f90596035c11e824f041e4fd402682b5058a0afc08481011f12439ca618d391952375c937821f120e2422148c6e527ea01349898f891a2e3a042a19545242a41ac50d87db1561083e9fa804d11f20ad416282bf059607ac25884510522083c128824f21ca17cc1ca89491e4e04b477d4291857e0b2c47c82c5056a12c4107929b287e01349748291054a0a4c86a893527ea5024a6a84eb2799114615f82cb11f20b1415a84b1041e4a6ca1f804d25d20a4478982a591f20b2c12883951ef6407c06b8f850b3e1142148c6d3054a0a4438b82512a41083e15a82c50202439c7be90dd04a20904107871d1866162424f829089633eac79e93612529105e862887286a7327c11582291a95095617582550666105c1a98fc284ab142412a8a47066226fc1a98fc309620c4433a44b18a1226fc12a8a4706a63f0c18884b08a1313bc34944c58bf6230a258c5f91d210bae17588f10d2601141c8c4ef12e50bae26282eb013e095452383910bf2046c7484391949e027c175839124ca0a3c2848255148e0cc491984b10ce9142612a8a470842146c9ae85090f69146e3b186850bf2046ca6c439184aa291c1c9839114cd142628e82ed110e1a4a1c9c4ed14c50bae12a8a4706620bac2fd87d085d748cc5278255148e0e4c17682fd05de0baa1c9ca4f24ca291412a8a4706620e4c262cb9114c50e4e2da844725420a3c8f08a5b0ec61a143f588570fda1f8c1c9862b1462178420d935d28b20f1428e86d114c112c604f8457013e046c2108a4f051207842d682ed04aa291c19891951f861d6c279837b12e61fa43f6830710e220f451f868f0d66199c38e86930a3a15c223dc04103ba1d7c2da929f0d211076342876313cd105e12a8a4706621a14349841729a23f642fc93fd11864a1220bc41709aa2ee220bc255148e1d8c3428331082e279c2fd8395016a52b220bc78d0b5d0e463b186850bf645349cf905d0c810d4e276869285d7299ca518b5a84ab09549758a4e84ab0ce443741bf919e456c0c4417d800e013c0bac8050311019e05985f707221ce42fd88050c7618e4319800706a609540ba9277075a013c5f892e719a604c409a89f108f64f7c0df80670f560bac0be850882eb001c31986390c7602cc40285f702ea0d4e8b19595009e131486f4255900a09540bac08b02e9095605985f7072217ec402863b0c7218cc0039277075a013c5f883a9083a549412a81950abe18ec003807f0e72) (ReplayFast.packedGroup 6 0x121c7f684ff0aad01c615f82ab00e107de16082bf041e0aac3278071900a36ba002c2c1057e083c1558805000a193c6d74005857e20146dd82bf0bc200244028b290582083c18186ed0b1e0aac1c485c70be2213442987891ae236bc6d3805503f201c479f8d0d0b22022c33f8db9000a3662038c01700e10026402823905820afc107830305760aac172824f1b5e367c2e494a7090e0c6432786ed0b1e00243ef884d10c60cec2f5866d06e2187c3548ca10b7a16440fb83cf1b5237241458ec10cc90b9611c82c1057e083c18182ab05ca015c6d7824f0c9e1bb42c78dbb1b3e1fd418c800903ee2134431855d0bd50b9616082bf041e0c0c155824f0197367c6d786ed0b1e1724289884d00131ecc065864f001108e616082bf041e0c0c11c8395049e0cfc1cf823905ca13fc2ab82bb05820afc2f0805f09fe360c6ef839500fa369c2aa95631f4623e2172c24f05ca0cfc11c839505820afc10783030dda0e1c2e494a70632405c6df820f0b1e36f44af862522da1f2a1c3c3951b3d0b9616082bf041e0cfc1278239072a0c0c1c382bf05820c0c11c824f067e0e941ca820305c90e961ca820f073f125c1c3d4a71b3d0cfe11c8395057e0aac6d7423986060b0415f820f049e0cfc15f82ab0582083c1818487049e08e43768d9d1b6217241c385eb10a221242ba86a900be0b0415f8805282e32221c3cc6b0c3e17547b48805147108e6155824f090e0c0c16082bf041e0e1c11c8da0870f0aac127848705820afc10783030dda188c19f8d9d0b9217ac428884918810cfe24394a7100a367a181c2bf05760c0a002c38700090c0e4028db484df1814137423b86124ab211cd4a71b3507be49a8c65056503561cf85771371015e34983e900ae201476d40bd819a193c8f340578d260fb41f288051b263b3412c8ea7008e370c0608045017602f415f8d5b06fa391c745822906e604b44c340478d260fb46c982591d4e17841278e070d663a2c02380570dce17a415b8e6f117a0c6476a849d1d8245d472393c92abe0dcc5c940579d16093c7038e4706e6015c18c82b71cdd015e3db83a50675011e34983ed1b26096406a86b31d16039472380471ab6049c1148ee31d161b140a086af1329011e7238ea7049e381c77182991cde3a2c02b80e50b8e1784023823b0472116c18b82631bd62dac8a99145205a23e436281e729a61abc1d840479c8e0dcc376824f0f721ecc42487d50fc221348d0833f067617ac76a8163062e187c8bf9171008e0b3c0f78663024a219c18146b385823a9c1278e071dc60a641558e6e85330334327829881ab0fb46c983e51d9a096405d8d5b049e1acc1608e47008a035475346b39c8e02ec6ad80451d4e178435980d59d160b6409380d48d673b8c24c82ab1e511a4e4028ec48a1f060442d40d584520dcc4c340d381aa034c8d24219808a03020e0c1c10a1d0736033939682230114903404b8222012a0abc1570399084e10c857f19da084a323c1e5258601145d2410f83c6043a31fcf5f18a1143e0d9850e8beb0dc43be40bfaa6a02fa032c06500fd16362c68f8e884f109c84745cd8d5e1bda2b9c6470a43019c32245098d7a191a26fc60f0899123e3078ec8890701149a9441997ca14f452a43839e82545c6714365808a18fa196c8ed088a292218dc31b0ebe1d54608431b977e1d445e142f9890e2c72172c487155a0b568bd84ff0b06018c2418fcd01b50b4e1f68b8684f7532c268420f900a371a0ddc3a1083100be98085bb165e464a015c1fb190645fc015802f2919069e12d82511c4905a60e282e72a3d00b68238da3005a09ea0aece2302d20572085c9590a72281a06fce4313ba37f206bc1930e39030626f824f04ba09641658521057e0ad406080d7034e06ec08582d3041e3e2406f82d485a7042c12c824f057e0ad406081bb034e148406b804d0596097470d8d271c5a38ac37682e51671042e12c824f057e0ad406081bb034e148406b804d0596137c12e82d305aa042c172897f146a3b4c17d8d251a420c645cb42e584b2097412784df0596148415f82b50182035c16a804d01664d1c149930d20220b9417383f7101e06f40da8cc12691042e0dd81a7059e384471c8e3b0c9e163c085848705f219cc9a38863278e032c4408e328217013403690ef021650fc2b987831a16173217cce3b1c72163c708864f1bee121c339886310ca032c42788810a2638cc9e384a30d650b5610782b285a7096412782bf056a03040dd81a70a42035c16584df04ba1b9c169869d07ee4a6c24382d505f223e4407929128950be637386d3202238ba16ac04d1f121a4a169c6e704b2093c15f82b5018206ec0d3852101ae013426f82d305aa3e2451a8b551da634c216ac4df057e0ad406082d304b2093c29080d7009a0b2c12e806d0b9a3adc9e642d39a161cac70a42118e6e28a20ddcf21042231f20d3c07b0b462a8a06bc5f506fa15f40da955481830ad415f8521009a0b2c26f824f04ba096403680c1069e315c5af83831c4a0df41bf81b30e5e035c0d381bb05a60b5418082f712da26dc46c89b505f2266216ac2d5134e2394507897d14160be629e8c7885ab0bd44948a431ff90b4e50b8dff0a7a0b541698b09121a31e454d42d59302264c63c88d485a70be4aab8a8b18f22aaa0ddc1bb132e2abc17c8b0c8377))) (q (q (ReplayFast.packedGroup 6 0x262211cce990f85089e2fb876900ce54b2111c60f0ae50886ad98b5e84072014101421f84c2447456f420384060134107804527a24d2a107c003100a083c10f82030116133a10fc21d1bd5083e110822b000620146ec4203841e087c1158202843f087c1078d1f043a080a10fc20f0452080a107c20f040608bc1118dd4841f344c69882250407000c11340f58166019c865870f01e907e600182cc83ef3a741db8d44838f160c0d78cb28383117465288f8837f000c79b41b9814623e20d0c61308ad03d63dd93110e0d03ce11e82a681bf17ec0dc40bd847a16ba03ac1e71809018626f84568033001c44f40098b3e3642002cd070c2235ecad74003817a03cc0028075003207040048003100a3af40948499238603d46ca806101bd000e1cd80bd00060024402817681bf201405e8003001254c205ec005038201d4079858f01be1bb405e4187800e01144c941338dda07da07ac0df0382002418c824f1c11018600280df02ce03cc03a8019038203340fc800900c204cc07a8e09059e1e648be826d1d8e37b41c48055003a1dda079c0df000a01d400482bb058204a41de83c1076e20147688ebf1dc6167413b8e4b0b8216fc619830f06120c4435b863704da53f46f7821f11bd037e16082bb01be201475540df80ea0aec40280df076e3a7206fc2bb000a000c0e08075100a002406f801905820afc909859d0252170406686a925fa12c4079407580060aec4028d450406201400281c100060b0415f80751abe20143768d23294e0c6414c848709364d9c0df8d531ab213fc468407584062014002800300120aec15582c1057e061c38e8d5f0b1e083c0e38d59034201d2107c24f19f9061e40280030582357c101880500060024002824f1a061e6c0c38d568407201400180091ab9061e2668f27030e354a0fbc319037d071e0e08003000a356424d94a7049e348a0e0c003055607044028d3683830ef415582c1038e0aec00280090382201423e8129076e39a47368e6b0dda09dc2ce8c330b8216fc1878311000e275447389970512384a0e3c0090556201473841c1900a0aac73782ab00060f0469b4063831a017c27f917b05aa018c2c181c6817b12640948019017906fe8d5913c830f171c02a8f99216e01ca03ac49b01e21bac34f8d7d1a6e01d401f8a2a82733ac477786ed1dd904ce327900c81e3006c00c8d0281c7038c90882812415038e2788b4c81bf163c75440cb965a2b3c13f893e80e336340b38ea080d3075c8d4404b926a3a4c2254003900a002415d82ab05820afc00180690c26512402f8a7d0b4201c40258181217e055477e84b90052360ca0b83aa8097184ca24804d03ce12ec065804b283e080c4e040cb809a184ca2481e700be438c27f858301964f441d6903081971d14613407180be184ca248487155a4d8c101808b00e212ec87184ff05aa160c6c180e3265623e2038c14f0a1a32f477e4069800601a4004924c80d30aec155804d236e17cc0348ac1231e04cc09c9481013a30b49ef406182ce006c066864f06323e5407a4047a94e0a6476340038582013409c82030c26000c0458047090e0afc24b8aad10fe309a023c2030006013409c81330b4201c430982bb05820afc023824f16da018425c94c90896508c1394061809a04e428740478006168453e80710c26002400282bb05820afc030818712924f346cb88450d56011c770406184c2013409c80cb0c26080c030808b0f5621142688c270046037c969852c81bf441cad283f08197184413d400380120aec15582c1057e4d8c0018adf049e37e4717400385820afc9b1804d024a16840388009000a0aec15580cb191e38bc06f831704aa058c00187950f2e1fcc3c2884f1c9639246bb8e3f0b1e462a06fcc8f1bf5032e026813902661684309800905760aac16082bf049e037c5b6836b0195037e0268139026629f43098fdb09a2008c014934b0406170c13b8cb30b8200d431b8c27291a071c2cd81550382037a038c00905820afc53e807081972db412a8c9080e3013402285a109a24f445f883ad2846008c0388f6d1e3e093c03f8273011e505c6598c0d05f211d42254071808a56543d58f23129100c69e894da80130024227811a8013201412e825100120aec15582bf016a00c46aa8067011d00c605a8365006201c4065876d0ae5032e05a85f7072e032c4a093d305e60cb41d940cba7a215cc397863906520cb49a640718c66183430781be806302d42fb8f81215e408424780b91f020d9401880712a96483c1b7407183423e041b2831529ba31b4a2a89408063019c0784009900a02d4003811b00ce00dc0c44005900a0afc0028dc5089e00c400482bf023620146e18dbd077e3432018c805000a0afc6e280090062001c08d93d1119d002600480671185002615f8005100a3712002c005057e00244028d70800b001416082bf041e0c0c15d82ab00e220140fb8dc3120a406c6d78d8b019507de15f82c105761784181820f0dda002440282e5055636bc0fb80050b1a218c3d988151f52367c2ee806921c646dc6df8aad1fd501c615f8071100a3432038c2bf00e2201411c83bd1b790b960d0871d092e0ebc25c8a748473080c002830305820afc10782bb0556032c2f991b722fa36e46c583b91b86167c36d91be81971bb40658d9f07ea0cf4a538dc102c6) (ReplayFast.packedGroup 6 0x1f1215dc2b722e212cc1ca82dc855b004c001869d1e121e0c8fc907307ee082c15a87c51f8a0a9e6db8a35149608a40d385e91ad5057611c80790006001c0ae869d20e60fdc15b93e50d89057614c823904ba09640018fdf008a338c37282a7055a0574343839507be14fc72242ad8006184c362917326910a9e30982a70557201469542a7800e4c7a14cc23904ba09640018674847308e4127800300f201147ef886b1e12497c13b8727065509de7d590348473184c00388050b864d220d3d2b31a7d069600380450f8a074c0268d17242a2a942f48751034a2b1a0d1c0070ed6011437285450f8a074c02680dd1a2e485487683ee81bb1b9419b89ab1469024e764842c8023004425f40138346004c02291891291004e02680130d5208e406e8093211a09da06ec003034608e4379834f1291024e0d382370126108400181a300261aa411c829916be26bc06e91d509e20a347aa89468533004c3548277865e004c35481a323aa0a2c91e41a7812610840268003034608e480f845301224b348fe827706b6004c3548f4103460a9c14c82ba8127000c11c81a701260d347124093809a08e40d38f7900062d7c846834f0126068c00986a9046e0ab42e182aa855b33e406e41a7834625241b281a7049e09de00986a903462524049804d000608e48e6923d1a160d4a0d3c1a3129209641b24093809a000c0d182390662024c0d38949059e434c15641a78662000c0d182d919f208e419880031c4a069c12782768127013404942778662013400181a30472098411b823d059e2524a168faf04ee0372167c3310472024416c92cd04a9024e1988003034608e422684570126407c16c92cd047a095214cc299014a0cba15fc343082d09de0d18013275e0a3491f41a38346000c97d41a3800e004c0d184ed2209070e80780671e91068e00984ed15ad029629e81c2802708e40d180a504ee0afc4a486110b720b3c00990f905aa46f416f89892136137456942df8ed218447f78ce5089a0b84a0040138166004c15f82cf157e1d5413b890103c2068c05289490b721da411c8611189e08dc77b8241047a4ff4a888ab30db60cd456a90590fae1f941bb82ed0d850b3e00981a3014a09dc15f89490b7208e430882cf12620b7c6278927046e090411e82ef2a2224b436d8335128a41643eb87e50fe2441216fc23904ee0afc4a481a305be0292167c1a3014a0afc13b8949059e08e416fc76905aa019c2268f4885ab16e43b4861116e61b6c80f90e51f360da44fe42cf81660afc144823904ee252430881a3014a16e462782411dea4ff477b8769059e27240d782df06d2132c2c042cf86222df2009c2bf04ee004c5e1894d05122b7215fcc57014909de11c8f55000e0b9403c80130532184c11c8091259a0aec18d80a505aa0a9c13b82cf060608e415f82e48607186c21642cf83ae0ce402290971ec220d44208ce30fae1fbc78482ce85ab001c309823901224b3415d80451392074c5df82e500da004c14c831b04c60a9c13b8303171a4c2c16a4303847208f41a182f382ae0a8c68842e58026001c14c86130472024496682bb06360114052826306ca46ec8ff8421071a0a9c13b8571106a21043eb87ef059e2efc4e482d520c21cec9c742d58ae220dc42587a1106a1f5c12a8b8d0d9e05241fe87dd2222333c7a18f15208243a49b5915c859f0114003833906ee0bb467185ed23f20a548888b9a85330a645e14277854e0aec13b853d05310aee16a8a1c854f331c56b429998220a2c56e4277881e2ef2110c25126b9004e1108013016608840d180a5047240d486482410b3e5082110c221014a068c11c89490c2216e482e95112a2a09046274221814a068c11c822104ee18642df427784424f9429242218166184411040a595b6029414c800712960a245e0820f80062d7a052cadb0472083c609823912960a341448c0f17821db4548908d215e302c5448b9d14ce234c3a982770842029482d8f4884ef299c5ce8c13117622e430341a3847209dc0d18adb18260a9c4a5828d0512303c5e086112106203484690af084217846058b9d07fa299a153c1a315b608e4107c007181e0a2c7aa8bc0834709dc11c82a7000e0aec10781a3059e3d5466389e9051613945fa42d58a222992167c045000e08e44f0828b1eaa2722107c045009a1bcc11c41a3854e011402682bb047202440038415206a08dc82f82cf06ca068c2108cc704aa0aac4d782a7008a01348ff82390122068c15d820f000e1364184826d27ce0c945ff42cf84720afe127903485770a9c022898915ae0afc15d84e515a10afe56e8045009a08e404892cd143a2b5c29e800715b21d4481a905f046e2acc06e8625166d0aee20a8238854f0aec11c947b0bee4ff43b486110a121b1a13bc277054e1d9423242a784ee0a6415382bb98ae2522153c2a704710aae1268352854f40d41288b9e84ef08e430882770533303c56d828b051a2f047d0894a84ef08e430a86192ab908e611c8277000e251c56b827f166108e611c82771522315c14c922f09e208e413b8a91000e267413f88dc853309dc003894b15b609fc59a4277847209dc62b918923a909de13b823918ae46241eb427784ee0a1c140890084ef08e402282770532315c8ea828124862cc214cc239008a09dc56b8c57248909de4f0899d0502)) (q (ReplayFast.packedGroup 6 0x10241008461103220b423c8cd50ace158c28383d5031e153410d8c22831f33442308819105a11e466a85670ac6063c2a7821b17fa310c53b85e900de30fc0038956843750cc3c381ce831f334423088170eea32fc24d8c850ef219341c5858f0ace158c5f9855f117e308c61a911f0dda179465a857b049a063c2c88f1b04350f6e100848b08fe33541fa856307b62fca23fc3ed198a15942b3856309fe113461d8405197e426c1db8b7f18ba184c0018457195a4bec57d82ef17ad0fb624583ed100a0da21edc5650ace158c5fe846b18050806243848f04020e5466a4201890e122c0178ce7094612cc80880d9096e331427f820107b611fc32d865f217a4484974855506ba534225bc5690b8e0fb41e687f3109a0b147cc8cb48967121ca3044b1872a31ca251c58b08b9126e2b48567244912561f68cc4891f1254673448b805e11f64028ce088f7128c1ca447987ea151a23ac7fd192d0f6e202946707b60802227cc8b0b9633121b4c013192d00be402819b19ce113c0018cad005e336c356822b0ac61b14582402f889e18ec23a800319ce11e423d93010b76166c2fe802f16be00d41b48cad19aa32d4357837302da295a23dc4790c76000c6f285fc88f318ec73d447584ba319a232c3c118b911762458cd088b75114673444f900a325a217d4b5159209fc593442d880a11320e5d41719661a2c2cc81ca885701140268e0a884f25fc2fa8a3c883b0114003938b008a001c17d82ef136d105e0f38fdb12a110560f0903687cb004c9a4419983320edc1da8d5a8333354475d4113820606a408987bf03ce0d6429581988793040c1ac859684970d640fc4221849624d41318220878f0c3c5af423588f201d61e38311078e307c03a83c904690f3e22e869716f90f261bb844b16422a4c1e382ef07ca2c4c1e48ce4846b01d42d68b21082a2d0c3aa8377123207842258a93007e0dec3f487b1046901d654983c71f4a01d439883ce80eb2c841e391c5167e01d459e441595260f1c3b1841517623e941e7c69d079d10561e383f18d0a188498e939f0cdd01d61e384d516761a6c08b8377123218845a1942700ea28ca1f2c3c705de2c4c34e8fef1dfe29bc310829514662c5c30e8b42879f3d7410143c7a4fe2d021bbc221167a0f3c110c22128ba09440488045009a4b341ad8045083a44821b6c28b08f508860488045009a4b3411083c7000e0db41bb828b09de27e44ba83e507af110c6bf437789de27d21b6c04507e20dc40038c3113e63cec14582fb17e6157c2008e3506860f5a110c3c715262bac5688091008a01349668415143e26340ee800715da1d7c1b8843d0a76509441b884110961fbc1bb85a907be088457885e90dba0ff45749281156908861ad822106da107220aca1f06e22b0c1998fb515690fde2778c3087e307940ee89f287df211400943e59bc227e2061c0c313e50f5e3af92ef0fda1f9c41e884b08ce29c461a8b8f17410f3e02284ef133d0f1e1e783c716660f5a110c22128b90f5e02289cb09de2f2a1e7c04509e6272a1e3cbcf1eaa2d0218ec149063902ce44e870d0a05018e059806281a702cc069438181660e021dfc0b309d500be059802e82f702cc0bd41cb8166072a190c0b306410236059808c828702cc0a143bd8166397a1dcc0b31e550ece059948c875f02cc5c243ab81663bda1d2c0b30bad0e7e0598c60873b02cc65b43978166142a1c3c0b317d10dbe059842a86d702ccad9436981661c0a1a9c0b32b69048e0598122867f02cca07433d816651fa19dc0b3299900060598000865f02cc35c432d8166318a195c0b319290c96059943c863702cc63743198166317a18ac0b31891086e059821a860702cc61342e5816630b216fc0b310350b760598a0481b702cc06d42d581662702167c0b310f90ab60598842854f02cc40e429981661f3213bc0b30e79073e05981ce835b001c3b48f25035a10bc49941ad8ed23c943219401053206b4153804c835b0a643b486451a0e500499781ad151e2c9c01f8d2d09de09dc4cd41ad85321da4322932f055a2b240d682bb89de261a0d6d3830166182c3b481ad062252b2156c27f007e34b2153d1d90792525467282a715422d945888b6104fe0e7472642a7854e2c8c26a8b26854f0ab415384d515910a9e13f82a6855b2b1483782a783fa374214cc0070ed219146838939000619eca5684d5126d09de188925b1a7a3d7410e8d1a848f02cc0bc95a3030a000211ccc2b18722f3463d8a7283b7130c8588d79185e14f461441a58a7a076484b8f7f199d068e0ed907a80eb040c03a415d820651e209cc0031fbe096412e824f00f201f411c815d0272069414c94f10006004c036800708ba39ec9f28277154e068a0d2d1cb0ab61b641e3413982ba004c11c861300fa01e4127825d04b201b40018fdf008a001c9ae82ad0dca04e415191cb04ee1dac2a282a7034a0dcc15d9215048e2a3a15dc229043a3472153c013000e1dac2a280450f8a472c309826d1f724e4410a857d1ed251c41538db706e60aec114822b1ad10aee90a8a8f1316109c56342a780060ad416594c7065104e6009861300da01140038003054e0b2c15d8139206a4f94a2541398dca1dac7dc80dd0a8a04e425b8a371d650aee8e681a2854f01143728013000e0aec0fc86870cf60f7c13b853f054e) (q (ReplayFast.packedGroup 6 0x1b2413b86d7072a028c09a8bf102c20e0206ac2cd0526558c33c8ff281a73c741448b5c81a32f4c2768bd4819f0b742df400180021dfa05dc00106c5019600081b080c70004423405d80ba000c0f5405f8006057202ec35f03ce040c7ed81be806b1a1401a4049804a012202ac2710675011e4308b72806b0d7401a800302ba07aa01ac003008e00d40818256808f0d742cb81ea806b064406b402f80ce290401782270ed21aec33d8412805f001c2fb811b039900ae36094c70d3a32c2010c3b30ab5005e18a8588800300840008805197d000600b88050336000462e80bb27a1000640283c119b6167401b800101ca00ac01a802f028100d640283c119b600ac2ce80010252066c2b485650ace158c4fd89eb1406101420583a302b21b6c23582992241000609580170002061401a821900b900d600b81850056018c00b818500c9000601a801700aa011c02f8179000241f202fc055008a005c03f8047802e00ac02c805f00b60b7c15c9191019e45cc0998cd1008e329a067c5650ace158c28a8c3a80ab005c02a807b00bb005c02e805f00564a6c06784ad05720b246688cc51916329c45e8cb480ab00ac02a8063873200ac0678cd105720b0c65380631959033e25292e880c7066c01a801701a21944031881f0f9e0a5c16880d3020a321202ac035048e005a01ac02101aa00aa017c6bb0b810086010880503010086015803500aa195c0108cf300ce00bc67d80ce805f464c01740cf877e1bf414c40218056015432b80cf00ce33ec017857d0b36464c01086fd04ed00be67d85bb005e1622067c03508f9015601a8055019e33da01ac80500aa3344402819b0056195c07a86130bc20e6c00b80db006a4694a24845f23023efc65c90bc806b184c0158035075a461a01ac613002e00d402c805b067a3dd201ac02b073644b436f80350d36469a06dc0f50cfa184c015849d090e005c40285650ac6321466a849b0ff21fdc4178801026601fc0b1844d0a92152c1f486f1198a32d4204839d031605fc06d949911123c2409140f5900a0edc62e40cf84ba005a02ac02b019e121c24684b1027a018c02a40cf819e205c3ba849b100a03d209ec8170eea00ac1cc849b01eb32141db867d18b9033e2318063019e03d4095c80518e503d601584ad0572329a067c02b0962015615c8399194d011e78b806280431c1431e85fc802f2014015802119b6005c66a819b008e01541b483f519c218ec0674055808e005c64b8cd5198a0fac0094021878231741da818c802f066c023802b0ad2159400b8ce10e1e008466280550306432c8c980b50b8a32b41e88803104203d466d83c1076a1ac462e8cbf22b610340958457027a157a095c02b0ace158c24384ab09ea04ac63941838336005c670863b19b6119400b8ce10336325c31d8cdb076a022c65f402180561c3c0cd916f0c76008466d407385ba1702010c42d076a32fa00bc19b008e01cc00b80070bc200ac0c78c5d0582508c6568c850306336c1129423190a00ac1608cad056e0eb49e88ca719ea32fc0108cd08307001ca118637056e0b1c1d690e70305063e015819b0782336c31b818f076e32fa0c7c4050b3a35d414c85c0802f001c2b48cc5002e0f32039c073089a066a00bc7ff0eea063c00b8c5c831f508c642849b031b1f2465f4017802e11d2039c047031a01cc0cd8405197e0edc3098c5c831b115c0cd4073805601cc1638cb483030ed466d40738ad233141e688070f16015424a802b00e60b2c63940d5873232fa067c5d122de432c37e870505ba43fca3b8649080e0cfa031c65101a211a2023c80518cd00be2e7829880572014673802b288a011c015818f005e339c2b2856318ce338466a86eb00c6331402f80cf10560352067c18f18ce339c0178ce1005633540318cc500be1bac02385650ac6033c06ac54b02c601fa067c18f18ce011c41888690182339c3b98201005e33840158cd500c6331406785690ac631cc06a8cbf080a12e460a40d58ad2159c00f80d4819f011c0158201031e00bc67385650ac6319c6708cd518ba1bac0678063198a017c1f99449197e058c2a5882b0ee6126ca118c8480c70fa41e5404780c6011c63980cf005e3384673802b19aa1bac2c7818110d2208c0c68003195906362b385630d5e04b427a41818ce615d432786af286d033e015845a808f039401584970972011c09480638402063c63380bb18b9011e022856313e500ae1008ce70aca159c2b1821b00c6033c63984990056011405d8c5d025227cc501846b13f500ae67380cf18e61264015802f19c2086c127825900fe322c65a805f0266011c3768803194e21242ba86af288d04ce02f805d089d033e031821b04324f1a031cce7005e33842c78cd108ba118440a886300c63cd465a406384b2086a015cce7005e33842c7821b0aca064c0cb8c73196a1264376802b19a22244067402b99ce086c0cb8cb5032631cc0178ce102c6093c6458133194e01ec03e8181031a080403180e1198a00542e5802b00021ffc6428cbf0eea126a10dcc67031f063c100c8050335063e40283ed0402339c245858f0aca159c2b18cc507b633441c5864d08c2207c40b87790f7a1dd42268405197e126c642818f236e232461d8c8b223e1724874857b04c6164410a418f87da3314673848b07b633442268405080e) (ReplayFast.packedGroup 6 0x26ac06a8ab081ff177407f416198620a3c5e5415d9b960662098c1a100eb184c027831100ce04c4309804f17e20eb4402815902ba1f2433e82b1058e0d640d781c700220fc41a19495152209340b4931d2a720be421085df18ea063c2af80750896224c28b8c8f1b9e076c0fe8e631c2e1c8c6d5415d8262184c027815900ce0eb433e81af038e435c67282a9059a0e9413041318c26013c5f883ad100a1da45ed8135026213449e8806705aa4f9c013815d263a12a41e7915902063efc1628313002e0ad40bd816107a609842f98241048a363c76b91ed052e28d412a8de7043a087a14bcd87002638ba122c04b10ea38ba0bdc245065105762688613009e04d416a806717b616e43b486b5035e160c1d283971c0244640bd815c809304c402442938d3a0d0c983829b18fa4a9483080091f4906fe0df92ac84eb4a143b1868506b61ce42cd8652816b109432a4073800e02d403942718db63f4a014c00305b1008e014802284af19f41014247900a458c3e4959483e318ac3c98b9880e701cc38981f10e121c3c2fc84a9070e0114a75886a8487191c92e8a5280e71c24380824300e6095c402824684af090c12b8805099d095e2fc85fb0e121c0422b844d008a102c1a9910c848f3a141dd8e8a84870f84384870105ba1c3c9334227841615420a2c14504f61844461414584f620140a2421b8b623aba0a2d3c30c22186448f821b028a512a10dc611009a01143998fad2786080c3a0905101164f3410d818b24320a3c26d925284374f0c045933f0c22013402290f481bb03742138a348433065c8254215986210fc5fa42099392278446e866113ad080608b90a283d71d8c38a41cb94021354506402588a22b540128b00838333c4583853f15d506fe96481b182323dca008c0110ed206c4033867b1d2906c60088769000654e429040118022201460f81110b7e1674aca419da9c609e2088c0452522000c08881c104f6538a008c5bf0b3a4a4473d8805033a315c0d888f921ca004413a8251049e060a0d8c00306ca514c09c825d1eee2af4009419d809a55920c5c9f7125e062a0cdc0670b85065e308827b02d2064e40286fe82d3000c0c985b9032e1a745be83ab20423d5c15b8168832f064c2dc8611189e0eac98e82412a21064e3b490030c2217dc00387690a1207320c8c997224e264a0c7cc751f7d063619c94908317243449e82ef125106164028db28307561400940ff9eda004a002c2ed000a03fcaaf80ff05da090a07fc04d05da15bc07f804d241e00140c0c805033103fe176818100ba0d6410586110aa22dec85f8f1b023203fc14e80d781ae0672002c80505da00144664055a032265c17f8ace800b063402682ed100a028c2cf805d030600140c5820b030a08fc02a41858ed22dcc34e859f1e3605a41708185265d062e34e818b001100160c182ed009a20140518d07053e00120c6c04d05da2014051805d036a060c2f6818b1a0e19641e7418b8d3a1da42cf8b7305c21b6c9978143030b003c3b841838ed2060c176804d100a028c2cf82152b5e35bc1208359075e16220c1c04d05da20140518d0f009a0bb440280a30b3e1da47dd810901fe3e4c0c182152b5e50242f78d6f07be50441dc83ab0b4609049fe85892a220c6436d82511c860e7c1f74183809a0bb440280a30d3a03fc5bd82b500110606176834f10d505fe5b3954482f30a5418e40898726298c1c880890622299a044ca630722299c0448c1f149d02265318a6709de13544b98a5f06e201144788013022e1a6ca1880890ed21b0c8e286571dea54dc30582cf0e8e09dc17586db14c6124c222902e811329941888a6302f221043f7804511e252541cd808914b650c44d883710ebe004c64682550662225c44c8617021e417c5184179808a23c4531869b1f3a138452e90792286124a044c44903c21d7c00980890c0631dc40588590806204c2d687ef2542323417686f12b8229a20acc1b328e504f600183c8826710bc95f89088257094481a41238426080a06ac98505e22a7a067c73b0e66001c06740258a722bea00cd17f004a0352007c003001e00bc3b480072b62557c4028637089a36b40d781c70246028c00c851b0921048e08d83970bb210247eb869d1e363d7208dc41f1de60822082c02f2abd03d601790b281c31a747ae40218eb61052007c007018200bcad8800f0ed2001c030844d0f5a103440293d101c21aec1b582ad097212d436d84c1004103863b480a301ea00cc39c836e801f001c08291a5001e0e5401783592166458408d92db01c207e2082c12b0ed2048c08281330d7e0af48e2413382561da409193c5072a3d2c00180f4820b04ac3b48123278a0e5409989db1e9603d4082832b0d7607e2099c76902564f140178640825700a401983950006028a08dc76902361aec35a87c91a0e03d2091c7390d360c8208dc3150cae183c99841058d3a0c2407ac76901461b0c1978fdc8047008c20f40db81b6135427680d112b60a0c5a340db81b6136c4b140db81a2255c1418b4481af14bc0fc40d580460e7200bc06701ae050406a801721721a244a781ca802f035c0a0806701aa1a244a7928f0eca0b3c00b859d0752065206ac007075a035206bc067251e040c08380fb01b60a4c06b40db81f6041c0818067129e4a3c06b90b9020e072a06bc765000e))))) (q (q (q (ReplayFast.packedGroup 6 0x7960f281e3127907ae7238da71c96373c3388e1283b3201425741bd8686095207fc5d301fd06ee3ab8e02836f0bec1b641b38d0607aa00cc6130031051e46685c28277148c2a1410f887e0f8a085c3710c7d03f6001822681ef0a1407b408f811e0622076d06f123502a663f8eac8133001458240959d3e40e2002c099161206ec0028a2901da2c3404a8abb01322c24367833703b2087204cc0051452025455d814901da2c3419b8753000e0814486409595b6000c04a80ed000a0264486800702160d0416c4099953603b4586800514523dbc0438b0921fa4bec069409581da2c343a980051fd228a4846823d159a042c19c8007121a407c8108ae5036e071404c80950866029481782ed021e26547ac80fd02762b6c01b80a881db0014514821f161218d4076834b04ee243467f8297053e2b34150864b200e08f40a381b3037a2bfc2698fd1110e20dc41d82ed0f423c3c1a3886b15b62e640b780371f3d0a8610f8277161224340028fcb14510a7e13b890d01da087c5848005145242347e542979c424f3213bc04526a9053695383470d4a1a84a4d40ed95b60014514814d15de14dc55d8149043e2c240ec8467106e1e8413b8fc901da2fec4ca8fb7159909de0a68aef008a52e20a6cabb15b6087c5848277159a3e8467f890d000a28a47b7853b153640f441a8b5f104a0c140558aff0da205341e28ae5118e439213bc0051452052410f8b0906e20ccc13b890d008a2b6c21e853b29123d8414282ed10d62a6ca2e8227118909de10f8635000a0814514421f800a28a4003890d26ae2a445668761043e3d34344923a848b052c5d4421f95760ccc0a4820597522b6a055c6d70a9a0d42002c00508562432002c21f159a02ac02e8b0d000a2a6c10294b115b5001610f8acd03ca02ac0028b0900ba2c3430291b515b5087e001834e81570014055918926a9087656d81e98a724b92055cb09159a4f34142804515360134379400583d201745868007000642bc4868acd15b602ac0698205297e0f240024209893e3cda102c331070a02f483a82a1013229649b840ab800e24340f181e900ba2c3456d819f10763c3c8578acd00065314a588005070a079c9438103006e02ac88341e983d2243421f8ada83d3001c58481bb887a2b6a0cfc7532051043e04f93cd0c224274092810b000e2434069861f161a2b345148339114e22945828fe9088a3d84303886b15760a6c1a180bc82172c245148acd161a2c14a138483121903e64c9803d121501f600981bb13c208744f289df048a272403e8089222a0f5a03ec297043a279412289c9021601f419a89bf047a267419880f9071a277c0dd89e1111a223ca12810f08562372085c0f9048a27244ef8013052e40ba07cc21d13ca277c29a89d90a3a03e4036820881f308744f281e90dd21bc44ef810b02aa14740cf8013048a27244ef90330fca1f5c3f6879100fa08dc10e89e50376278446e820501f218bc0d5821f133907a603e82451392277c10e89e5037627840f488dd04ee0cd414f89bf00da08f484f899c84ef06ec0f4820511ba08744ef810b04ee01b44ef821d13ca14d44ec851d041109de12289c913be08744f281bb13c2004c819862f133a1f943eb88c10e4a01f411b875120c606ac10fc31f201626fa0f4c297002609144e489df043a279429a89d903d240cc3f588570fce212c085838d037627843a890390c561c942d686f50cce1aac4f193f3055d01f6122838d1392277c0dd89e1002601f413b82ad053e40cc3f5885726720a5c4eb821f20710ab613b8245071a27244ef81bb13c2004c21889d7052e409410fc605043d0a7e10e89e513be14d44ec851d06624c5a13bc27700260a66226824684ef10ac10e89e5037609144e489df0026081413b8331066a1bc44df888702a60c9c14d8ce284ef06ec46e821d13ca278412289c913be004c819862f043d08261ac931680fb09144e481bb13c208744f2875100da09dc03e88dd040a082414c9065043d0a660368277043a27940dd89e100fa082446e89df0de231e410f420991ba09144ef821d13ca06ec4f0801313ae082488586f106ad09de0368245071a27244ef821d13ca06ec4f0801304ee275c4f6860308623e3481c853511ba07a44ec427780da277c0dd89e1203e267484f807d11b909164ef81bb13c208744f2875104ee09140448297212e20ec42b8f5518ae26744c48e0313c50a5e4ef81bb0886278213bc9df043a27940dd89e1111a223c46e8205069a09dc846899d021e425c04493fb0a4d09de1a681bb040a277c10e89e5137e091404489af07fa069411b8578848b277c9fd824484e30e549a4425582a60a6c44241e9843a279419a8339137e022408481e8843f407c4ce421d84aa0866001835b0cea1a143b185f9098a12a20edc457048d06ee0dd876d13be50e429389b3061e394a0ddc9df03b6272400388dd0026111429382191ebe221c3f6943913661474408869b27da087c88a810b08d6445c29481bb07360f141ff89d68433149c4ef81db05da50a4a1c41db9392277c10e82550432076a12ac9df048b13b44f1421f821609c488a421d802618dc12342198d360aba0edc00711ba11142dc876900260a9c13b89db13ca1b6c4df810b066a40ba0e3ccab080106be22a8246831f0864051417b91fa2ac41478ab881ab) (ReplayFast.packedGroup 6 0x4f9400bd4bb008e20140018d0f028e0d6c00b40478c7618dc3b2800f008e05a41b58131016b3ee42b7402d805a01740b8402d82aa2e840348c571796254c0b08c3527e21fb43c8802d13e602ec0d580b50882068a05dcc571796254c0b08155174230d49f887e50fae1b3c064817103c201a489d829501760d640618667018207e2061c11316b102ee0aa8ba1186a315c0648bcb12a605849f887e50fae44ec14a802d0fd21e740b880690176039407c835913e63c040a88b7501860434a438aea81f32e849f887e71096052a05dcbcb12a605849f887e50fae44ec14a87e710961b3c034945b0a3a03e478a402d98ae2f2c4a9816102aa2e8461a93f10fca1f5c3f687910d9e03240b880690ebe078418881e7020604546388b751846111c3e08695182a02ec302823503b20c7c11b802d2a9907669f887ed0f2207840d590b5015e01b401b8dcc829714740a5411580d23fbc08a830b052a429489d80370356111c057417198ae2f2c03481551742254c0b08a7119ae1fb43d18171043630d20b8cc57179601a40aa8ba112a605845388cd70fda1e8c0a48cc30ec61a1405a914f0a3a21dc1ad948a82ab01a462b8bcb0ebe254c0f0816115d64ea42da8f11007e08d460a90e503f606dc83b89f305de33645ba414b961e02d2089c5e9016901a61fb89f5231205c45398069187230c429e81d9186e023408982f7179a088410a88868227076461b870b23122ddc0ec8c3700d230e43a7817114e62f34110811302964d0c11c92811745052e0348c39022605c45398bcd067202340ec8c3705fa08845bb83070e9e052c4aa81d500de05545d183431c35055684c87e710961f943eb87ed0f460ce4367861d02aa421c2c291511e862e0442a8f38822705c41048a7280d307640898fb7179a088461b821502e229cc04682fd00d21fb43c8814b12aa00fc5cc80b483b302d40b88a73186214ec0a58955087e023410081d5007e2e64787883b0ae2067c2778761187207644fa42098a8a02d20b8c20902e22f32104cc3106e202d402e8c390442052c4aa843f04125312111d5a1277d08560a5821512a907667db8bcc82e34fec1a78c37061a1c2a0a5c04502270fdc4fa40eb8d9a1d540ee814b067214c40898c7b03b203ac0b8421ba53202d2104c2ed069e2f3410489f505f60232104c2ed0791080662b82208033006426841d9822613ec27c90808397072c27790da81ef2b2407b8a96815302a4003846e839316d4a5240b595a202d401f8041128605f6022807c816b2fdc5f9817d0ed202d44d98bf7183e2edc003894315a213540b48bef046a5254414920f0e4233945b7417d97e6004c1238457008a13bc03e40b58842001c11180b482eb000c0be90e1276205d412b824701163a220e3c805119d070627880048343483c13686d5208d061e4b888a112d1058e2d081a1048e184c26888f92522532a03dc07b0f050236581808d09c22bb2046cb03011a04fe276809881f3199c125408d811a2c2c0c3890b1606078c56c8cf90002067c41b88410f421fbc07c8a2725322ae462b8acb02c6426457e80b111f103e60c38b03011a2c2c56c8cf927f62b2c66f810303ce04fc55c8335297e0bb4104408d960603e45658761030e242c046833106be0d2c0e38a26811b2c0c07c8acb0ec202340e08187121620cc36b86d900ba2bf44518ad9048a289a07cc35515b200040c38cf9011a0704189804f01f2115c6b0408d960607043418553144e153457e814b011a0d5418984ef132502365138ad9030e242c565876117520cc445186d9299e023446183e0838f2ae40a48ba915b1070604c84ed1605058e0c3890b15b22b2c585833902c6052c0e0914f0f3e1f5c412889515c6027430d901f20be08dc84440eb81d63d0c1694187960613bc0c34113822642620e0c09f11f22b2c56c8755000210420d9c6970afe2fac153835b278653820d4c00d041641ca0b5c6c5013105960228007244d056e53584c9180e11b4a6141558d9e0dd2055c71102b6071a012c2fd0b66523c1bd872923590006000805d0382000428e8025021202ac0aa868728de38c20aac687100a3e2a055c09902aa4d4a000ca7b0a3a06a40e4854117922bac36b81b31212540c055816b13220764198935b02ca20cc803948301322a5c14a829b010e000455441d993222b240d9890903b22c0c2b6828f20761fb43c8803d1731076636b85fb1d2d05ae1ad81a90156072428e8bc90a822bac0d986d7106605ac7e080990bf631fc2e1845704362c0a0b5c6d70a3a20cc0b5935b29060a6c08386891f82147c0c2939f118502ae0e481a9179215040558aea8367011436b81b30bf2120c41993fd04be01348dd8f67065906ce0d98482839328940d4c53b15ea147451192af0352055404c41a98d06076423886d703660cb43a086990779055635484ed15ee495c0aa8bc9090241e458387310d463dec2d241558d522bdc28e815500ba0092089c7a52089017e08181c880472b2413b80450046091c099861100be01ec444810304f606a2011c255008a079c030844d02260c0c268867d0046080477e4277808a09dc5ee4255808a09545ee8ac904ef28ec0ed425580be003c01781ac80bf0d6402f42278d6202620fec8ff03fa244a100d417040505560aa8200843f09b4101421d8206105a102c1310b85)) (q (ReplayFast.packedGroup 6 0x44c0808343028904be4cd81bb13a5043614582fd05f63a947a7902e81ef0284032842b0842011408680f705160bec09789a9031a25aa097c10d01ee0bec050828b05da10ac0228b3325860194210860500fa44548da902f0dca0a4c2fa40f7821a10ac0228b332586028403288050c26108407b812f0c0a05540b891b502eb2e34044811300f905c60228eea82ab04bc07b810d16660284032842b008a0d0c77580452586103c0a2c605236a0c5c3ae84210ae24d6441a82251f062094137901d04d606ac11b88792396410c5dd412f821a0bb4215804516664b0c0508065100a184c2108a2f165a266c17a8b1102260a4c58a4113a12e20dc42587a10a7a044a07bc10d05da10ac0228b332586028403288050c2610840038281034e1f143b580f705ea425c58888370f42212c1498b1502270cdc1fe81a50d9e052493e85851e2a179c036904101e21e3a086c42b008a2ccc961806501421d74210810d0ae220ec42b812f0516044a097c8870227161c277899a821b055400380f7008a4b0c21084ef13aa07244d440f7834e14f43b540eb808a001c81782fb1459033e17d8a9912f5028640286130142080c90781988143001c9f28007019e01940b28b330856184c21085bf0b3a06fc20e80a0819f05941768b3300ca10ac21080a189de027e022800712f6284405289d080cb052c2158613008a001c04f80eb00ca2b245298be1139e2ef42f485450b6a010405082ed02fe033c4c794f11ad1033e4e7804117c2294c5de85451ad6157c2ad90d90ac1028630980070142000c6a140a18006263c6a040958122201430985b5008235b46a180cf06124e9c0bb4065813e01945838095089a011450690e503f606da04ac065160e027c0228a0d08564b0c17d828b084207245a84065813e10ac21080070226289419c809500ca3d4c07b406580ca10ac0898a25012a0ce405083430006386a050c065012a0114089842b144a027c2108ee9156e316c11b901f01422b5a032c42b0226289404a885d0fca1f5c3f487d30fda0ce41b0809f050a000c003889d01221e8c02289910856289407592c3025e2aa40868171052a0afc7748ab70292410403283770c621a1c0a24171808a264416b911103f611dc55b412f800e22742158a2501d6184c34e81a9036247e40a88ee902f22ada04ac04501d6184c00382ed02fe1a7404a889d035206c411d8151041a0a743c1824916f252f40a24095808a0bb42158113144a0ce4075809f2586001c84c87eb10ae3d4c2158421012a18ac96085428227027c215804525861084145812f02e20bec4bc817d0672044a0b8c28b084216d4536412f813e0a2c2158045258610842f4817d05f611340db81c903f6439459840eb813e10ac02292c308420b6c075812f1322273c505828b0b6629b42f4807c825f04bc02292a2825f10ac04f8045025e0a2c9a9412f808a0b6c9618421025e03b48ef412f8e4a17fc30284f3169e418481a8bad046e316c54040eb808a44a204fc00718a62f742158a7f06720114504808d05f621743f287d7013e22a40228007141201040018007085629fc40286131a720d0c5d59087046e40d47c280cf1a31027e003842b14fe314c0228a09011a0bec42e87e710961f943eb87ed0fc61e8c3f4879d100a027c0758c4b02ca010426e8c3f025e2e0c94083091e6656fc5d5412f83a6043409784e901ca01a434384b508b211ac27d8c4a82c307a404441558a7a14e404441478dca0cd406a4145819e512a050c001110e26440508ae081ff011415781cb008a158421094c5000e4b0c4bb80ff0a8a0ce404a8264825b0c8c05540ff8842011400385e9014a0992076c5b10b6a0262064c8051a75015e02b8ee08143077432e40439aca359c6a3401d900a007200fc0530ef643a200ec01f008600742ce85bf02d21702038c08b241e06e2021c145003e00743e48d550b3a051c12382ed0452483c05185bd11f2307c0968a50803b05d400f8247003a010c71e862680873b3400f8247011602341168d54803b3b3400f8147048e022c90788f91aaa37a410183710b2a0234313801d04ba09446c68e050142081a00fd277048e007c0a380430b4223e2021c043003e3ae40a38247265601c41db8d55009a42f409980db09aa06b40768a9480e32a4402692768087233c03388cf0006007c0a3824711f22d7c4c7401f8006440475c8147048e3a140aa8d8d02c2355400f82290142010c16282b51d4202f41b988ff069e2d7c5c54043848e05546c68d5501423e1c742822904c6051c6de80c9008623543c092870f6603fc4748e0500e243a412d8ece82c3055488080ff02c2233a07fc24704a203fc11f818282c301340b08ce902e105567428147048e097412780c102aa068c11581711d99068e0b881750c4e02320b8c04d277e05861398ced24b6406a0aac14701823a1412c8ea1048e0dcc1278e2504ba35540648229130e3c3402f90211e3633b404687330e760a8c313831b29a228d20a5c0031fbd051e30980c5027205160018e84824f10a484941158d8a080c13988f70131044e2a28094804f04dc0228fb70596009c165813707e21b12013c4d1004e2fc41d685c304060d6c04c896711f24f7c0a2807681f317a429c885e81b3286c13f88ee819335540938dbc81871f6424480d9092d02ee34e8fb8808f) (q (ReplayFast.packedGroup 6 0x1d47498261282e32cc6f186df02be156406140318c26080c3628031099e362451a80990a0a55bc0b6815f0cd6156476f40938cfa080c5ed896702d5002605d800881231da400391c51f4a400c0704079800e140a039c007228d00160028456804b0094309800522c501b60368805242501b640287c929b5019e1e4882680cb0aa4125404f8126113400e4047830e563410840459a0e15ca01cc06f024d00de3678734805f426c08387c9028100a629e85cc800f00e43078029000e107c04d80970006088c003802f006e18f401c860f0052107c0e285f7017e4432003c5d1006e18f4014800700720114027860f0752000c0e6863b04ae2bda022c029100a49dc40280290c76066201cc44d006f20140148067119d00a63e485f7000606842b74025800a0d9401b80250122001482a800700da01e40098439086e00e4872861b203e106c88082a5013e00cc09590dd046e09041298d830f0e513c014832505ca07449998a7f17560ccc0a48805269a031c0b980470f3e415c62940398126009201bc007004a004c21b814b113900960028039006e031401c8037000a20140c48005000e4f940088007007200dc002928b00064f9497a8025100a01144358e848073184c00280c5000a000c09c8d3c804b096403c80032029007e02e8a56800b001400f86850d1202da00fc003003e00149b988050c26011400385c3004a15ac4358139033203b417484050706015c0398ee4804b001c2e18045000a4dcc9a992a302ca0a2c2da8e28803f00140d9827511960016022842b003e00144b484ef00c9001600380050b5a263c0504005803e00145998039085620143098025146a484a012c005003e2ccc04a8acf0072009403280ab019e02940d340cf8842221c29d8adc8157011417680aa8143000c0028b33003e0254567842b008a4b0c01c80250842028451a80a5153a069c30291df01570a4c37240a5847a0bca050c045003e02544cb800516662b3c01c802500ca10ac4028613084216ac54e80a10dca13947b084d915e2147409d92f081431a740d481b102a208ec14e8ff701fa098204ac065084214f404a8339205e004c2108065012a02941768339212e20ec42b842b008a001459992c3004a1d742f486fb03d2199c39286ef0c51027e30d9060812b0014599801f00ca011415d400580ca007c04a8005029601149164095803e0114927801f0856011404a8339246902561b8801f00ca00142158421008a001c2788969014a14f41768983205e1f1404f8c4d0129027e2108065008a10ac00f800509e225a484b883710961e8441a87d70a7a0294012875d100a184c36784e322223f9c7a18f15027203c48b4403980ca009400f842b08420114198834d06864b0c01c809f01421b3c0f4923c814300e400f8065008a07044cb409f808a02560e08984807310ac022834d25860d0c1988065004a007c210803915622b3c36781e9157d00e6210803900ca025484b883710960cc429e902f014a0d0c1a680250c260114158825923fe054406a8b0f0025025601c842b008a0d3496183430662009400f806508422864367816080730d34198801f00ca20143098421008a0b1415882c704b2265c8ff84e502a22bc437292591ec1009600f80070119007e032842b100a184c2108045000e00941318f552586025404f8be513a2295445888b30832425c41c88350fa61f5c050801f17260d0c11e80bd239a0a5414d81fb05ae2da200fd097106e1e841fe87dd034a16142f0823700da03c4073924d1a7600e400f40a19eaa011400382ed083a15ac34e81a9036205448fc829522222e4a04fc0ab012a019400380251eaa332c21580452586184c210809f0ae23d8441a87d7014102ae04a80251eaa10ac0038a4b23ae4182050cf55008a001c176841d0ad60bec34e81a912f628440d8815123f20a540f6409f812a01942158045000e033c04a80251eaa001c215851d014201944028421013e13c426c84e5151201a434384af002604b429c8c46814302540328007004a3d54665842b008a4b0c40284210142147462280b114960de488a80ab0fda13c426c8a89107a1a1c257812d188e067c5ff40a181d6221a04ac5b5004a113487280951eaa0194215842101ee02841c780ff092602ac23584c6814303dc012844d21ca07ec04a8065000e3d54665842b008a4b0c210840f0ae220e441d87b110ae08cc31580a10bd2010403e40f7804a113430d9061012a01940038f55199610ac02292c3100a184c21080f7081e15c441d88570c5602842f4817481ef0bec2fa8e1e81bb4b645f340958b6a0a2c04a80a180ca00947aa8170812b0a2c050842b008a00947aa92c300ca108406e8013081e17a48e387250bfe4134095906112de02541d840dd851610ac02280251eaa4b0c04880650842004c20785e9238e1c942ff904d20c209e481a80fd01b902862768064804b01942158421008a001c050875d01ee04040a592c3021a0a2c085838f0fd6215c54484f1004a3a6c0dd86eb135104363ae8421008a4b0c20785711076215c097810d05024902086c421021a011409784f1165618148da8bc0821b2f9c0dd8b2c820303dc05080650856108402282ed1fbe04342078045084210ac03280a101ee0bb47ef810d25861d7440286130ae220ec42b812f2b1a0c0433b8be70502) (ReplayFast.packedGroup 6 0x4f94008406382224edc0e7405f80c601d402f40638336001c0028805011d017e003802480a7001c406403780ce0502014c017203e01d42e18f851839006e03a85c2802f000c00c88050052005c13f801b050e023460d803700e2066201bc0750032064a00bc01b00ea017c04c8017183600da00bc053025a005c02f801900c605c4402801b00e207da031c0750132006c10e84f302e9017e029802904fa018c09b805f002e00c202fc063026e00a413e8075012a006c045806700be01e2045c02904fa01d403180950dce024c09984db09c6052c0458134812700a413e806300ea054203cc4f30135018e0148281003601d460d914502760562029c01b00ea014c031809902be306c04a406380a6006c031807901ee00de8a2803702f9018e014801b0502018c60d91450275018e101920f00a600a403a8137000e451c0998151217a135c0a5405380520dc413e8079025900a603a8029018613b406f4029805201d40298063152213b427789a680c7014c03a84ed01a5014e014807502662d3c54884f3134500a60148053169a037a029c07502b200a40298063051a038c4d2406380a6031403a84f102b1014e8c4812c806f13c40c14029806e2a5a00dc01b00522a5c00d803780ea04fa014c01b00520a1c04680750132014c548803680a70d34014807500360264141898709e204ca014c07500360264198834d06b20d0c1ad80fb01ee024c07a875b0d9e033c014805309e2031a014c1d70eb61f9443d802925d9014e03a80990fae018c888868d0d1e0a5493080fe80370d3403a801b01a600de2768132803700dc1ad834306b20cc403a80eb01c2039c08580c302021d6c17e885d03ae1b3c0a487e90fda1f943f387b1107a1e8c3eb884b210e4444099853d09e242548958c010df20f747a186ab0036029c02980cd0b9219a477881ff046100de03a827d04fe025401b814b09ae04ca01bc27d04fe00dc0d0813300ea13c404a403784fa01d413f809506b6032c3a7834301e60d6406c83310006022c0b0803710f6018c34793f90165022e08b8075020e04cc393811f028205cc0bb80b30116069ca54855b1bb905a600380172a4d018e36783670fae018c134908681f7285450d828301f503d65678a9d050602da049cab1151a0a0c078407580ea024c62b812c8127000c0b4868700ea315c1108093184902d605a808c8127024c80f90e502d205ec07a8cba82f7090410694bc81eb01d4002409380ea024c07a417982f20634046817b0a863c0c05a40f581ea48140d6808b1cae506c13c41ad81ea071a0b4c6c501eb01d49f2807521ca024c00840db974e033a05ac0fb051e286a03ac16901b603d4001800f0c6e06b403a8769263a02d20d6c0072b620eaca3141a1813609fc4cd40b596e602d206dc769000e00747a48f250342315c0d6827d0512036c2118012834300740d08012835f0bb40a040a183c20282012c02503b501c60128070822b009408a40d9804a0362016c025005906a601281e4834f00940fe417b804a05ea0d2c0252a9d068e01282428267009409941a1804a31fa030c02500c1032e01280ca832b00940f740e3804a038a0c6c0250565030601280c0831700947a24187804a36920c1c02514a105f6012860882f300947c44177804a062a0bac0250e3105ce0128e8e82e300946c0416d804a176a0b5c025097905960128a3a82c30094225415f804a240a0acc02508690556012955682a30094949414b804a164a0a2c02524b904ee0128960827300949e64137804a219a09ac025233d04c601293f4825f0094a24412d804a23e2095c02522fd049e0129238822700948d2407f804a01fa088c02503e5043601288e2821700944884101804a222a07fc02511f503ee01288e881ef009447f40f3804a24aa078c02511f903ae01288ea81cf009449140e1804a244a06fc0251239036e012891681ab009449d40cf804a2422063c02511a9031601288d68187009449040bf804a238205dc02511c902de012890e8167009449240ab804a23ba052c02511e9028601288f2813f0094494409b804a236a04bc02512710256012893c81270094229404b804a24c2018c93f004b20140124027a24a146200cc04d004e19f4309801900064efc8a280310f922fc409e80930b86505c79186df01b6012a049c4d10cfa184c008917f0261012e001861300622fc433e90c7100a1f2400c9145282e1b7c1ec8e1c8093201471740318cfa080c00c8003228a009c0ac86130b2e4f440248031009628d407986e1182e23e42c48007228e22aa025c61327a219f410180031196026440284cf06e648aa024c61327a220149a54031900a536a00cc0190cfa29f416386c50022096409840198006096c01393bf003200c4163867d0c2601242d0824d0229012601393bf003200c433e8a911e4619f4101809909da02ca018c67d0c261f242e1941717e2168479186df01b5006633e82b1135a0b1c0138613100a4d8c01887c9282e2fc41d680190b42096c36f8e1d094e31d472c40319c3a4d8c0f54027858a00c430993d10596009c06080932522081466e81ae8063184c5f893d1020e0b2c01380c1012601d4a0b86df0329009e1658031004e005c06f4031820e0b2c09b9145026a040c30980c1009219f41ca82b505c603ec9e8804b17e20c0c0188111000e)))) (q (q (ReplayFast.packedGroup 6 0x221c176801510d625a419c8333005a265a020c0870012023400e8991089240bc000807c807f02ac009403b83c6077c00e4037801205fc6718147295e1b9201ac08d00ae0c0417b80588063017c00b94e3228a0224004875b033a019c03b8203011602ba016c14d1309008e01f80410039005617683c910d654a41768029079201340c0904700460d6417683c910d60184016805d0d4e3ccc86c909b0e4e55d41d0921d094201e40a18014805b0bb41e49120804704241ca80290012040c026808f02d60a3c9a440158416497c173829d14b2005485f806b072e1622005c0a100250026004802300161384034400b806e008c0048035005a13845e840098016002401d80230062078c01a8081001601d405a803701222a0c2b8883b10ae010c02a80491135010e2778022807700ec0118031006a002c03a80b5006e024477584ef0a72078c0cf86870102015402491b521223f84392899b0b5a40040588c1926da25fc184847324e60424032403b8012002a018c031006b08640054031806e00c4031802d801601d402f804a8047002c03a80b5012e016c01185b5043200fc05d8be08047002c529803517c2025c01180b500760494022804d09d200b402f83590d0e001402140618232047452c80b88017002c951402f800a358a005c095014a02d409e8071005e02245ef80610016295c222875d107e3c445ec8f19007e2cac5e38fd11a2a186c04e88390e4a1fec27e83c5083e0e6c1e1402f89da01fc042830709b6139c068802f17950216014821f016901fe27680b5027a01c404a807f00b63c445e2883f010a2c9a04ac09509da025a05dc037087217a40f840b5959213b40448052816704a40b7401f8d52007a03dc07b02aa0072039cffb14550076002807d00e602fc21e801c815b425c41b884b0f4220d43eb853d0d9e0cdc88885851e2a0a540728667069a07e204fc349047a00e2042c0052201020e02680c88073009c130401f8b6e0042005c061006e02540058be717be06a4a4f883b10ae3ec4595853901ba1d7400f8bc700720f140874039800a106a00fc061006e02540058be717be06a4a4f883b10ae03743ae80890c59002e00f806117be00dc04f8bcf012a3dbc59580b1172a02245ef8533012a01bc03081a908ce20dc0a4875d08923b7407780e910763c3c40484f7116e02b401c8083010a02cc2f1800b07f102ce233883710124094300800b07f5027e02f854d2939019e03a8f5b002d015e02b82f500cd01ee05d82f5013d0036006807b0ee2090411f80fd154d012e2f4801280135194004804a802303b40464007800e0042057c00702f101a60038068805b001c016408d800e0232055c0070321022e003808a814f001c54240a5800e0f9a051c0071ea50286003818a8123001c0c3408f800e15aa044c007011d021e00381308103001c665407f800e1d6203cc0070edd01ce003810c80cf001c5074063800e0352030c00717c5016e0038bdc80b3001c4db4057800e2e2202ac00713a10016003800480a33994376806c8053001c2e1400f8332003c9a44027800e009c12c825d00521a2403b824f00ba3f04095829100fe016408980510a9a015404d800316be015c2bf93d7042e045202bc0c103f20aa402b920f1b5a0a6202bc0c12af612148f94055804e0174089801700a3009c014824f1efa44fc9864049800e01e44ea4027900a009c12c8049049e014c00b80270052030433184b4809303040fc402780ae00a434082b70582121c127825904ba030403f812b025e044c028805900b646c46888017009216841be837f036a1cc439782e7004e084c249855b1c9e36ac70b8e271a5e374c1c481f48093001c3438055190249b40b18049024628d202ac013009a34244bf807d00aa386a02bc0290d021a1c15b824f04b2030402b802480ab001c2b585e900aa284a012c007002e009202bcd1119da053c0e280d680a7001c012404f800e1a42014c00700520092019c033000e013c52a82890149013e146828b015500ce00380b48053001c1ca824f0051006e003801a80272014724400982c6001e001806300a60064003856f009e018440280130012046c9a44009800e002400c880507c9002600c856f006620140c7400780a6015c0048007100a3bea02bc0570b5a04140338057045e089a02bc053100a0024003805701022b7a033c00900a6006400388051e4d018e0298063242e00647974063803215ba029c053000600640cb801700c6483c15540638032000c2b740538006006440280a302ba0622022c037086e10ec04b40098012140403f80090006019a004c0030011003e1d380168013014c007856f0ed2070c0488fb900121a7436186590089014e043926d100a028c6878805010e4d2403980a3002e0664029826d208e00cc7c284a121b23ccc603812114b2018a043d12101820502011c9cf0046294a040c197002d012e1888c18806f004c012804b0e5a08645e18bbd088a078c009804f0c1e00dc044909710763c3c55f803f015e020404380a7163d00de39680a102060c4401b40a78c3e012c22288ad115e417c0b48b8d0c0e2f0a050c07d09de2ef204dc09b0006232a04dc6850ec6257473d80030951024e0b280da8073075401c400d801a3322047c0750271022e03a819480f317a44e84071828a191c05081a28023) (ReplayFast.packedGroup 4 0x6bc023400780320014014824d003e0662002c075006a001403a8687003209c2002c0030d8a00140034035900a0064027402f80320662016c035051a01ea012c15b004900ae05e8024804703f401240219c4a009200fcf85004900768548024803709040124017847e0092008c0230001003600f80888017080c000c00b009a0004010801d011a049c0548053002e4234006803d034a02dc06780ad01e1003603a8011003602a4017400b807e0006016803b0152017c00e800903ba0084000804105fe02248178331001628d401c823d0049002e054801d0012077401d80010042010417f8089205e002c012833101320bc4176805f0056003401b402b800202341a28153037a08f49948885155e055c365872f0bd203e413385ad0cce00aa005c01d001200840ee803b00820bfc044805f00150106046800108ce21043f780a900be0024950933b1ec2005c0b8809f02d900ee02f8021011a028c0498012805b00742778ad68043083c1ad805d001202a400e808d0136026491e82ff0002000c04184f1019e28940498fe500de00843f681ab0f4602ca00ec02d011a00744c8844900764d4c1e38997008225a40568985211a0092020c02d007f4fec9a9402d805a0104198809b010e017c01f402d8082021c004808d003a2644224807d0002)) (q (ReplayFast.packedGroup 2 0x8dc00b801b04da1e1c005802522ce00c2003c805004e00640028007002600060049189003a00840008011004600b40644009800a00a4004800d00da0dcc0c280c91b0a00440b392870065004e0038027003200140148d771c5e369c70e8167002a017ca16834f2312004c053805100e500560b38005002a) (q (ReplayFast.packedGroup 1 0x6401382cb00060b1c0004007800600640028029000e00241ca847b020e002c2d381808013001c1628019000a00a445a82b5005600bc007801f1e66) (ReplayFast.packedGroup 0 0x3800500a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31535 : (runProg 6 (evenMask 217) (s31535,get4 s31535 0) p31535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h34 h36 h44 h82 h86 h88 h90 h100 h102 h108 h112
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31535 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,Z5046,Z926,Z926⟩,⟨Z2001,(R Z5805 u102 102),Z2001,Z2001⟩,⟨(R u63 Z2808 63),Z7440,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨Z1189,(R Z5188 u112 112),Z1189,Z1189⟩,⟨Z2133,Z6168,Z2133,Z2133⟩,⟨(R u90 Z3001 90),(R Z7643 u34 34),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4775 u84 84) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1414,(R Z5306 u84 84),Z1414,Z1414⟩,⟨Z2327,Z6720,Z2327,Z2327⟩,Z3211⟩,⟨⟨Z706,(R Z4922 u84 84),Z706,Z706⟩,⟨Z1655,Z5645,Z1655,Z1655⟩,⟨(R u113 Z2532 113),(R Z6972 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z977,(R Z5067 u84 84),Z977,Z977⟩,⟨Z2030,(R Z5834 u112 112),Z2030,Z2030⟩,⟨Z2871,(R Z7504 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z365,(R Z4227 u84 84),Z365,Z365⟩,⟨(R u90 Z1267 90),(R Z5236 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2170,(R Z6398 u88 88),Z2170,Z2170⟩,⟨(R u127 Z3057 127),(R Z7690 u34 34),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4811,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,Z5457,Z1490,Z1490⟩,⟨Z2350,(R Z6779 u88 88),Z2350,Z2350⟩,(R u63 Z3234 63)⟩,⟨⟨Z722,Z4960,Z722,Z722⟩,⟨Z1808,(R Z5689 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R Z7082 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3764,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u86 Z1053 86),(R Z5123 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2046,(R Z5858 u112 112),Z2046,Z2046⟩,⟨(R Z2907 u88 88),(R (R Z7524 u34 34) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4660 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5260 u84 84),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2230,(R Z6536 u34 34),Z2230,Z2230⟩,⟨Z3119,(R Z7741 u34 34),Z3119,Z3119⟩⟩,⟨⟨(R Z615 u108 108),(R Z4868 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u86 Z1528 86),Z5492,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2366,Z6826,Z2366,Z2366⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z749 79),Z4996,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5723 u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z7133 u34 34),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3832,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5160 u102 102),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2104,Z6000,Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R Z7562 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4747 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z5288 u84 84) u112 112),Z1382,Z1382⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6563 u34 34),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3165 127),(R Z7766 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,(R Z4898 u112 112),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5600,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2401,Z6865,Z2401,Z2401⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z766 15),(R Z5026 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),(R Z5749 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,(R Z7343 u34 34),Z2753,Z2753⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R Z5051 u112 112),Z941,Z941⟩,⟨Z2007,(R (R Z5811 u102 102) u112 112),Z2007,Z2007⟩,⟨(R u63 Z2826 63),(R Z7451 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1199,Z5192,Z1199,Z1199⟩,⟨(R u44 Z2137 44),(R Z6310 u34 34),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u90 Z3010 90),(R Z7648 u34 34),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4780 u84 84) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1424 90),(R Z5310 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2331,(R Z6734 u88 88),Z2331,Z2331⟩,Z3217⟩,⟨⟨Z710,(R (R Z4928 u84 84) u102 102),Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5650,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6992 u34 34),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z987,(R Z5071 u84 84),Z987,Z987⟩,⟨Z2034,(R Z5843 u112 112),Z2034,Z2034⟩,⟨Z2880,(R Z7509 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z375,Z4328,Z375,Z375⟩,⟨(R Z1287 u81 81),(R (R Z5243 u84 84) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2180,(R Z6412 u34 34),Z2180,Z2180⟩,⟨Z3071,(R Z7695 u34 34),Z3071,Z3071⟩⟩,⟨⟨(R u44 Z580 44),Z4836,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1495,Z5461,Z1495,Z1495⟩,⟨Z2354,(R Z6795 u88 88),Z2354,Z2354⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z730 15),Z4965,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1814 u100 100),(R Z5698 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),(R Z7087 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3773,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1065,(R Z5134 u112 112),Z1065,Z1065⟩,⟨Z2050,Z5862,Z2050,Z2050⟩,⟨(R Z2911 u88 88),(R (R Z7529 u34 34) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4693 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1333 90),(R (R Z5264 u84 84) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2238 u108 108),(R Z6542 u34 34),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3123 u108 108),(R Z7747 u34 34),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4873 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1534 86),(R Z5499 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2370,Z6835,Z2370,Z2370⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z753 79),(R Z5003 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z5732,Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z7146,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1133,(R Z5164 u102 102),Z1133,Z1133⟩,⟨Z2109,(R Z6064 u34 34),Z2109,Z2109⟩,⟨Z2966,(R Z7578 u34 34),Z2966,Z2966⟩⟩,⟨⟨Z466,(R Z4751 u84 84),Z466,Z466⟩,⟨Z1392,(R Z5293 u84 84),Z1392,Z1392⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6568 u34 34),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3185,Z7799,Z3185,Z3185⟩⟩,⟨⟨Z689,(R Z4904 u84 84),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5605,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6878,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z786 79),Z5030,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1932,(R Z5789 u102 102),Z1932,Z1932⟩,⟨Z2767,(R Z7355 u34 34),Z2767,Z2767⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z963,Z5055,Z963,Z963⟩,⟨Z2016,(R Z5815 u102 102),Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z7490 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4100,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1203 u22 22),(R (R Z5213 u84 84) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2143,(R Z6358 u88 88),Z2143,Z2143⟩,⟨(R u63 Z3031 63),Z7656,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4801,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1436 90),Z5432,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2341,Z6745,Z2341,Z2341⟩,Z3222⟩,⟨⟨Z714,(R (R Z4933 u84 84) u112 112),Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5659 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z6997 u34 34),Z2594,Z2594⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z994 u18 18),(R Z5093 u102 102),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2038,(R Z5847 u112 112),Z2038,Z2038⟩,⟨Z2885,(R Z7515 u88 88),Z2885,Z2885⟩⟩,⟨⟨Z379,Z4541,Z379,Z379⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5247 u84 84),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2184 u108 108),Z6478,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u44 Z3091 44),Z7727,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z593,(R Z4850 u102 102),Z593,Z593⟩,⟨Z1500,(R (R Z5477 u102 102) u112 112),Z1500,Z1500⟩,⟨Z2358,(R Z6803 u88 88),Z2358,Z2358⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z741 15),Z4984,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1824 36),Z5706,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2664 36),Z7104,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3510⟩⟩,⟨⟨⟨Z194,Z3814,Z194,Z194⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5141,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5869 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),(R Z7545 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4721,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R (R Z5278 u84 84) u102 102),Z1343,Z1343⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6547 u34 34),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3140 63),(R Z7753 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4879 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1539 90),(R Z5505 u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2384,(R Z6839 u34 34),Z2384,Z2384⟩,(R u63 Z3266 63)⟩,⟨⟨Z758,Z5009,Z758,Z758⟩,⟨Z1897,Z5737,Z1897,Z1897⟩,⟨(R u113 Z2732 113),(R Z7313 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3572⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3860,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1167,(R Z5174 u112 112),Z1167,Z1167⟩,⟨Z2115,(R Z6130 u34 34),Z2115,Z2115⟩,⟨(R Z2989 u26 26),(R Z7595 u34 34),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4759 u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1400,(R Z5297 u84 84),Z1400,Z1400⟩,⟨(R u44 Z2261 44),Z6638,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3197⟩,⟨⟨Z694,Z4910,Z694,Z694⟩,⟨Z1606,(R Z5623 u102 102),Z1606,Z1606⟩,⟨Z2478,(R Z6891 u34 34),Z2478,Z2478⟩,Z3317⟩,⟨⟨(R u79 Z792 79),Z5036,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1939,(R Z5797 u102 102),Z1939,Z1939⟩,⟨(R Z2778 u22 22),Z7380,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3701,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5061 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2025,Z5826,Z2025,Z2025⟩,⟨(R u127 Z2850 127),(R Z7500 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4155 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1260 u26 26),(R Z5219 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2152 44),(R (R Z6364 u34 34) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3049 127),Z7684,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4806,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z5451,Z1452,Z1452⟩,⟨Z2345,(R Z6769 u34 34),Z2345,Z2345⟩,Z3226⟩,⟨⟨Z718,Z4953,Z718,Z718⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R Z5676 u102 102) u112 112),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u113 Z2621 113),(R Z7058 u34 34),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3417⟩⟩,⟨⟨⟨Z149,Z3760,Z149,Z149⟩,⟨(R Z1046 u22 22),Z5100,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u36 Z2042 36),Z5851,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2896,(R Z7520 u88 88),Z2896,Z2896⟩⟩,⟨⟨Z390,(R Z4613 u102 102),Z390,Z390⟩,⟨(R u90 Z1324 90),(R Z5255 u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2188 u108 108),Z6518,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3108,(R Z7734 u34 34),Z3108,Z3108⟩⟩,⟨⟨Z608,(R Z4855 u112 112),Z608,Z608⟩,⟨Z1516,Z5486,Z1516,Z1516⟩,⟨Z2362,Z6818,Z2362,Z2362⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z745 79),Z4989,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1828 36),(R Z5719 u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2678,(R Z7128 u34 34),Z2678,Z2678⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5147,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2083,(R Z5974 u88 88),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z7551 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4738,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R (R Z5282 u84 84) u102 102),Z1364,Z1364⟩,⟨(R u44 Z2249 44),(R Z6558 u34 34),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3154 127),(R Z7758 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4891,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5587,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2397 u112 112),(R Z6844 u34 34),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z762 15),(R Z5022 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1917,Z5745,Z1917,Z1917⟩,⟨(R u113 Z2743 113),(R Z7333 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u86 Z276 86),Z3868,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1180 u88 88),Z5181,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,Z6148,Z2122,Z2122⟩,⟨Z2994,Z7639,Z2994,Z2994⟩⟩,⟨⟨Z486,(R Z4769 u84 84),Z486,Z486⟩,⟨Z1404,(R Z5302 u84 84),Z1404,Z1404⟩,⟨Z2300,Z6672,Z2300,Z2300⟩,Z3201⟩,⟨⟨Z702,(R Z4917 u112 112),Z702,Z702⟩,⟨Z1630,Z5636,Z1630,Z1630⟩,⟨(R u49 Z2518 49),(R Z6955 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5041,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1946 u34 34),(R Z5801 u102 102),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u86 Z2788 86),(R (R Z7401 u34 34) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,(R Z5047 u112 112),Z934,Z934⟩,⟨Z2002,(R (R Z5807 u102 102) u112 112),Z2002,Z2002⟩,⟨(R u63 Z2814 63),(R Z7445 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3879,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1190,(R Z5189 u112 112),Z1190,Z1190⟩,⟨Z2134,(R Z6254 u34 34),Z2134,Z2134⟩,⟨Z3003,(R Z7644 u34 34),Z3003,Z3003⟩⟩,⟨⟨(R u90 Z497 90),(R Z4776 u84 84),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1415 u26 26),(R (R Z5307 u84 84) u112 112),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2328,(R Z6721 u34 34),Z2328,Z2328⟩,Z3212⟩,⟨⟨Z707,(R Z4924 u84 84),Z707,Z707⟩,⟨(R Z1656 u88 88),(R Z5647 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2534 113),Z6975,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3730,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z978,(R Z5068 u84 84),Z978,Z978⟩,⟨(R u36 Z2031 36),(R Z5839 u112 112),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2872,(R Z7505 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z366,(R Z4244 u84 84),Z366,Z366⟩,⟨(R u90 Z1268 90),(R (R Z5238 u84 84) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2171,(R Z6400 u88 88),Z2171,Z2171⟩,⟨(R u127 Z3061 127),(R Z7691 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z562,Z4812,Z562,Z562⟩,⟨Z1491,Z5458,Z1491,Z1491⟩,⟨Z2351,(R Z6783 u34 34),Z2351,Z2351⟩,(R u63 Z3235 63)⟩,⟨⟨Z723,(R Z4962 u112 112),Z723,Z723⟩,⟨Z1809,Z5690,Z1809,Z1809⟩,⟨(R u113 Z2633 113),(R Z7083 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3456⟩⟩,⟨⟨⟨Z162,Z3765,Z162,Z162⟩,⟨(R u86 Z1057 86),Z5125,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u36 Z2047 36),(R Z5859 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2908 u88 88),(R (R Z7525 u34 34) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z401,Z4668,Z401,Z401⟩,⟨(R u90 Z1330 90),(R Z5261 u84 84),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2235,(R Z6538 u34 34),Z2235,Z2235⟩,⟨(R Z3120 u108 108),(R Z7744 u34 34),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4869 u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5493,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2367,Z6827,Z2367,Z2367⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z750 79),Z4999,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 (R Z1841 u34 34) 36),(R Z5724 u102 102),(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R Z7134 u34 34),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,(R (R Z5161 u102 102) u112 112),Z1129,Z1129⟩,⟨Z2105,Z6016,Z2105,Z2105⟩,⟨(R u113 Z2958 113),(R Z7563 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z4748,Z455,Z455⟩,⟨Z1388,(R Z5289 u84 84),Z1388,Z1388⟩,⟨(R u44 Z2254 44),(R Z6564 u34 34),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3166 127),(R Z7767 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,(R Z4899 u112 112),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5601,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6866,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z767 15),(R Z5027 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1926,Z5750,Z1926,Z1926⟩,⟨Z2756,Z7349,Z2756,Z2756⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,(R Z5052 u112 112),Z960,Z960⟩,⟨Z2009,(R (R Z5812 u102 102) u112 112),Z2009,Z2009⟩,⟨(R u127 Z2834 127),Z7470,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3991,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1200,(R Z5209 u84 84),Z1200,Z1200⟩,⟨(R u44 Z2139 44),(R Z6311 u34 34),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3012 u114 114),(R Z7649 u34 34),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R Z507 u66 66),(R Z4781 u84 84),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1430,(R Z5311 u84 84),Z1430,Z1430⟩,⟨Z2338,Z6737,Z2338,Z2338⟩,Z3218⟩,⟨⟨Z711,(R Z4929 u84 84),Z711,Z711⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5652,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6993 u34 34),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z988,(R Z5072 u84 84),Z988,Z988⟩,⟨(R u36 Z2035 36),Z5844,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2882,(R Z7510 u88 88),Z2882,Z2882⟩⟩,⟨⟨Z376,Z4360,Z376,Z376⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5244 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2181,(R Z6454 u34 34),Z2181,Z2181⟩,⟨(R u44 Z3085 44),(R Z7696 u34 34),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u44 Z581 44),Z4838,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1496,Z5462,Z1496,Z1496⟩,⟨Z2355,(R (R Z6796 u34 34) u88 88),Z2355,Z2355⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z732 15),Z4979,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),(R Z5702 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2645,(R Z7091 u88 88),Z2645,Z2645⟩,Z3465⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3774,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R Z1075 u81 81),Z5135,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2066,(R Z5863 u112 112),Z2066,Z2066⟩,⟨Z2912,(R (R Z7530 u34 34) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z405 u88 88),(R Z4696 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5265 u84 84),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2240 u108 108),(R Z6543 u34 34),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R Z7750 u34 34),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),(R Z4874 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1535 86),Z5501,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2371,Z6836,Z2371,Z2371⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z754 79),Z5005,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1892,(R Z5734 u112 112),Z1892,Z1892⟩,⟨(R u49 Z2719 49),(R Z7308 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3557⟩⟩,⟨⟨⟨Z244,Z3854,Z244,Z244⟩,⟨Z1151,(R Z5168 u112 112),Z1151,Z1151⟩,⟨Z2110,Z6118,Z2110,Z2110⟩,⟨Z2977,(R Z7588 u34 34),Z2977,Z2977⟩⟩,⟨⟨Z470,Z4753,Z470,Z470⟩,⟨Z1393,(R (R Z5294 u84 84) u112 112),Z1393,Z1393⟩,⟨(R u44 Z2258 44),Z6572,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3194,Z7812,Z3194,Z3194⟩⟩,⟨⟨Z690,Z4906,Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5606,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6879,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z787 79),(R Z5032 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1933,(R (R Z5792 u102 102) u112 112),Z1933,Z1933⟩,⟨(R Z2775 u22 22),(R Z7359 u34 34),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5056,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2019,(R Z5816 u102 102),Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R (R Z7491 u34 34) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4108 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1205 u22 22),(R Z5215 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2146,(R Z6360 u88 88),Z2146,Z2146⟩,⟨(R u63 Z3036 63),Z7670,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4802,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1439,Z5436,Z1439,Z1439⟩,⟨Z2342,(R Z6765 u88 88),Z2342,Z2342⟩,Z3223⟩,⟨⟨Z715,(R Z4934 u84 84),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5660,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6998 u34 34),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,Z5095,Z995,Z995⟩,⟨Z2039,(R Z5848 u112 112),Z2039,Z2039⟩,⟨Z2886,(R Z7516 u88 88),Z2886,Z2886⟩⟩,⟨⟨Z380,Z4543,Z380,Z380⟩,⟨(R u90 Z1320 90),(R (R Z5249 u84 84) u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2185 u108 108),(R Z6494 u34 34),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3093,Z7728,Z3093,Z3093⟩⟩,⟨⟨Z599,Z4851,Z599,Z599⟩,⟨Z1503,(R Z5478 u102 102),Z1503,Z1503⟩,⟨Z2359,(R Z6804 u88 88),Z2359,Z2359⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z742 79),Z4985,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1825 36),Z5707,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2665,(R Z7108 u34 34),Z2665,Z2665⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3816,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1110 86),(R Z5144 u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5870 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2940 113),(R Z7548 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4733,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,(R (R Z5279 u84 84) u102 102),Z1344,Z1344⟩,⟨(R u44 Z2246 44),(R Z6548 u34 34),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3151 127),(R Z7755 u34 34),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4885 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1540 86),Z5506,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2393,(R Z6840 u34 34),Z2393,Z2393⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z759 15),Z5010,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R Z5739 u112 112),Z1911,Z1911⟩,⟨(R u113 Z2733 113),(R Z7316 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3575⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3861,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1176 u88 88),Z5175,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,(R Z6131 u34 34),Z2116,Z2116⟩,⟨(R Z2990 u26 26),(R Z7596 u34 34),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4764 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1401,(R (R Z5299 u84 84) u112 112),Z1401,Z1401⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6647,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3198⟩,⟨⟨Z695,(R Z4912 u102 102),Z695,Z695⟩,⟨Z1617,Z5632,Z1617,Z1617⟩,⟨(R u49 Z2510 49),(R Z6947 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3318⟩,⟨⟨(R Z810 u112 112),(R Z5038 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1940,(R (R Z5798 u102 102) u112 112),Z1940,Z1940⟩,⟨(R Z2779 u22 22),Z7393,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3703,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u81 81),(R Z5062 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2027,(R Z5828 u112 112),Z2027,Z2027⟩,⟨(R u127 Z2852 127),(R Z7501 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4196 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1262 90),(R Z5220 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2155,(R Z6374 u88 88),Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z7687,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4807,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,Z5452,Z1464,Z1464⟩,⟨Z2347,Z6772,Z2347,Z2347⟩,Z3227⟩,⟨⟨Z719,Z4955,Z719,Z719⟩,⟨Z1765,(R Z5677 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2622 113),(R Z7068 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3418⟩⟩,⟨⟨⟨Z158,Z3761,Z158,Z158⟩,⟨(R Z1048 u22 22),Z5101,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2043 36),(R Z5853 u112 112),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2897,(R Z7521 u88 88),Z2897,Z2897⟩⟩,⟨⟨Z392,(R Z4615 u102 102),Z392,Z392⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5256 u84 84),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2189,Z6519,Z2189,Z2189⟩,⟨Z3112,(R Z7738 u34 34),Z3112,Z3112⟩⟩,⟨⟨Z612,Z4856,Z612,Z612⟩,⟨(R (R Z1522 u22 22) u26 26),Z5488,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2363,(R Z6819 u34 34),Z2363,Z2363⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z746 79),Z4990,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5720 u102 102),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z7129 u34 34),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5157 u102 102),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2084,(R Z5990 u34 34),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z7555 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4740,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z5283 u84 84) u102 102),Z1369,Z1369⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6559 u34 34),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3162 127),(R Z7763 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4892,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5589 u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6845 u34 34),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z763 15),(R Z5023 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1918 u102 102),Z5746,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z7336,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u86 Z281 86),Z3873,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1181,(R Z5183 u112 112),Z1181,Z1181⟩,⟨Z2125,Z6155,Z2125,Z2125⟩,⟨(R u90 Z2995 90),Z7640,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4771 u84 84),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1411,(R (R Z5303 u84 84) u112 112),Z1411,Z1411⟩,⟨Z2318,Z6712,Z2318,Z2318⟩,Z3203⟩,⟨⟨Z703,Z4918,Z703,Z703⟩,⟨Z1631,(R Z5639 u112 112),Z1631,Z1631⟩,⟨(R u49 Z2524 49),(R Z6956 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨Z917,(R Z5043 u112 112),Z917,Z917⟩,⟨Z1948,(R Z5802 u102 102),Z1948,Z1948⟩,⟨(R u86 Z2794 86),(R Z7404 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z5049,Z935,Z935⟩,⟨Z2004,(R Z5809 u102 102),Z2004,Z2004⟩,⟨(R u63 Z2815 63),(R Z7446 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3880,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1191,Z5190,Z1191,Z1191⟩,⟨Z2135,(R Z6255 u34 34),Z2135,Z2135⟩,⟨(R u90 Z3004 90),(R Z7645 u34 34),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z498,(R Z4777 u84 84),Z498,Z498⟩,⟨(R u90 Z1421 90),(R (R Z5308 u84 84) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2329,Z6727,Z2329,Z2329⟩,Z3214⟩,⟨⟨Z708,(R Z4925 u84 84),Z708,Z708⟩,⟨(R Z1657 u88 88),(R Z5648 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2535 113),Z6979,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,(R (R Z5069 u84 84) u112 112),Z979,Z979⟩,⟨Z2032,Z5840,Z2032,Z2032⟩,⟨Z2875,(R Z7506 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z369,(R Z4245 u84 84),Z369,Z369⟩,⟨Z1277,(R Z5239 u84 84),Z1277,Z1277⟩,⟨Z2172,(R Z6410 u34 34),Z2172,Z2172⟩,⟨(R u127 Z3062 127),(R Z7693 u34 34),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z565,Z4827,Z565,Z565⟩,⟨Z1493,Z5459,Z1493,Z1493⟩,⟨Z2352,(R Z6793 u88 88),Z2352,Z2352⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z726 15),Z4963,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),Z5692,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),(R Z7084 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3458⟩⟩,⟨⟨⟨Z172,Z3769,Z172,Z172⟩,⟨(R u86 Z1058 86),(R Z5129 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u36 Z2048 36),Z5860,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2909 u88 88),(R (R Z7527 u34 34) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4680 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5262 u84 84),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z2236 u108 108),(R Z6539 u34 34),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3121 u108 108),(R Z7745 u34 34),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4871 u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u90 Z1532 90),(R Z5495 u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2368,(R Z6829 u34 34),Z2368,Z2368⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z751 79),Z5000,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5728 u112 112),Z1871,Z1871⟩,⟨Z2700,(R Z7135 u34 34),Z2700,Z2700⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3845,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1130,(R Z5162 u102 102),Z1130,Z1130⟩,⟨Z2107,(R Z6062 u34 34),Z2107,Z2107⟩,⟨Z2961,(R Z7565 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z459,Z4749,Z459,Z459⟩,⟨Z1389,(R Z5290 u84 84),Z1389,Z1389⟩,⟨(R u44 Z2255 44),(R Z6566 u34 34),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3175,(R Z7768 u34 34),Z3175,Z3175⟩⟩,⟨⟨Z681,Z4901,Z681,Z681⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5602,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6867,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z768 15),(R Z5028 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1927,Z5751,Z1927,Z1927⟩,⟨Z2761,Z7350,Z2761,Z2761⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5053 u112 112),Z961,Z961⟩,⟨Z2010,(R (R Z5813 u102 102) u112 112),Z2010,Z2010⟩,⟨(R u127 Z2837 127),Z7484,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4085 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1201,(R Z5210 u84 84),Z1201,Z1201⟩,⟨(R u44 Z2140 44),(R Z6312 u34 34),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3018,(R Z7650 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),(R Z4782 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1432 90),(R Z5312 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2339,(R Z6738 u34 34),Z2339,Z2339⟩,Z3219⟩,⟨⟨Z712,(R Z4930 u84 84),Z712,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5654 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6994 u34 34),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,Z5090,Z989,Z989⟩,⟨(R u36 Z2036 36),Z5845,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2883,(R Z7511 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z377,(R Z4517 u102 102),Z377,Z377⟩,⟨(R u90 Z1317 90),(R Z5245 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2182,(R Z6455 u34 34),Z2182,Z2182⟩,⟨Z3086,Z7701,Z3086,Z3086⟩⟩,⟨⟨(R u44 Z585 44),(R Z4840 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1497,Z5463,Z1497,Z1497⟩,⟨Z2356,(R Z6799 u88 88),Z2356,Z2356⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z734 15),Z4980,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1817,(R Z5703 u112 112),Z1817,Z1817⟩,⟨Z2647,(R Z7092 u88 88),Z2647,Z2647⟩,Z3500⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3810,(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5136,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5864 u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2920 49),(R Z7532 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4704,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1337 90),(R Z5266 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2241,(R Z6544 u34 34),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z7751 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4875 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5503 u112 112),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2380,Z6837,Z2380,Z2380⟩,Z3264⟩,⟨⟨(R u79 Z755 79),Z5006,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1894,Z5735,Z1894,Z1894⟩,⟨(R u113 Z2727 113),(R Z7309 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3560⟩⟩,⟨⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1153,Z5170,Z1153,Z1153⟩,⟨Z2112,Z6124,Z2112,Z2112⟩,⟨(R Z2987 u26 26),(R Z7590 u34 34),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z472,Z4756,Z472,Z472⟩,⟨Z1394,(R Z5295 u84 84),Z1394,Z1394⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6588,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3195,Z7849,Z3195,Z3195⟩⟩,⟨⟨Z691,Z4908,Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5607,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6881,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z789 79),Z5033,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1934,(R Z5793 u102 102),Z1934,Z1934⟩,⟨(R Z2776 u22 22),(R Z7360 u34 34),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3697,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5058 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2022,(R Z5819 u112 112),Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R Z7494 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4116,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,(R Z5216 u84 84),Z1235,Z1235⟩,⟨(R u44 Z2148 44),(R (R Z6362 u34 34) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3037 63),Z7682,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4804 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1445 u84 84),Z5443,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2343,Z6767,Z2343,Z2343⟩,Z3224⟩,⟨⟨Z716,(R Z4935 u84 84),Z716,Z716⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5661,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2598 49),(R Z6999 u34 34),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3412⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨(R Z996 u18 18),(R Z5098 u112 112),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2040,(R Z5849 u112 112),Z2040,Z2040⟩,⟨Z2888,(R Z7518 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z383,Z4544,Z383,Z383⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5251 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2186 u108 108),(R Z6495 u34 34),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3099,Z7730,Z3099,Z3099⟩⟩,⟨⟨Z602,Z4852,Z602,Z602⟩,⟨Z1504,(R Z5479 u102 102),Z1504,Z1504⟩,⟨Z2360,(R Z6805 u88 88),Z2360,Z2360⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z743 79),(R Z4987 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5717 u102 102),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u36 Z2666 36),(R Z7118 u34 34),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3817,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1111 86),Z5145,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5871 u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2943 113),(R Z7549 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4734 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1345,(R (R Z5280 u84 84) u102 102),Z1345,Z1345⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6555 u34 34),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3152 127),(R Z7756 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4886,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1541 86),Z5507,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6841 u34 34),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z760 15),Z5011,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,Z5741,Z1912,Z1912⟩,⟨(R u113 Z2738 113),(R Z7317 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3585⟩⟩,⟨⟨⟨(R Z273 u22 22),Z3864,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1177 u88 88),Z5177,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2119,(R Z6132 u34 34),Z2119,Z2119⟩,⟨(R Z2991 u26 26),(R Z7633 u34 34),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4765,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1402,(R Z5300 u84 84),Z1402,Z1402⟩,⟨(R u44 Z2265 44),Z6659,(R u44 Z2265 44),(R u44 Z2265 44)⟩,Z3199⟩,⟨⟨Z696,Z4914,Z696,Z696⟩,⟨Z1628,(R Z5634 u112 112),Z1628,Z1628⟩,⟨(R u49 Z2511 49),(R Z6948 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5039,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1944,(R Z5799 u102 102),Z1944,Z1944⟩,⟨Z2781,(R Z7399 u88 88),Z2781,Z2781⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3704,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z975,(R (R Z5064 u84 84) u102 102),Z975,Z975⟩,⟨Z2028,(R Z5832 u112 112),Z2028,Z2028⟩,⟨Z2855,(R (R Z7502 u34 34) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),(R Z4212 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1264 90),(R Z5221 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2168,(R Z6378 u88 88),Z2168,Z2168⟩,⟨(R u127 Z3051 127),(R Z7688 u34 34),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4809 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,Z5453,Z1470,Z1470⟩,⟨Z2348,Z6775,Z2348,Z2348⟩,Z3228⟩,⟨⟨Z720,(R Z4957 u102 102),Z720,Z720⟩,⟨(R u36 Z1770 36),(R Z5678 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2623 113),Z7069,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3762,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u86 Z1051 86),Z5116,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2044,Z5855,Z2044,Z2044⟩,⟨Z2899,(R (R Z7522 u34 34) u88 88),Z2899,Z2899⟩⟩,⟨⟨Z394,Z4652,Z394,Z394⟩,⟨(R u90 Z1327 90),(R Z5257 u84 84),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2191 44),(R Z6534 u34 34),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3115,(R Z7739 u34 34),Z3115,Z3115⟩⟩,⟨⟨(R Z613 u108 108),Z4857,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5490 u112 112),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2364,Z6822,Z2364,Z2364⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z747 79),Z4991,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z5721 u102 102) u112 112),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z7130 u34 34),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5158 u102 102),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2089,(R Z5991 u34 34),Z2089,Z2089⟩,⟨(R u113 Z2953 113),(R Z7556 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4742 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,(R (R Z5284 u84 84) u102 102),Z1370,Z1370⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6560 u34 34),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3163 127),(R Z7764 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4894 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1545 90),Z5596,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2399 u102 102),(R Z6846 u34 34),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z764 15),(R Z5024 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1919 u102 102),(R Z5747 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),Z7339,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3874,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1187,Z5186,Z1187,Z1187⟩,⟨Z2130,Z6156,Z2130,Z2130⟩,⟨Z2997,Z7641,Z2997,Z2997⟩⟩,⟨⟨Z489,(R Z4772 u84 84),Z489,Z489⟩,⟨Z1412,(R Z5304 u84 84),Z1412,Z1412⟩,⟨Z2319,Z6713,Z2319,Z2319⟩,Z3208⟩,⟨⟨Z704,Z4919,Z704,Z704⟩,⟨(R Z1653 u88 88),Z5641,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2530 113),(R Z6961 u34 34),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3326⟩,⟨⟨Z922,Z5044,Z922,Z922⟩,⟨Z1977,(R (R Z5803 u102 102) u112 112),Z1977,Z1977⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z7407 u88 88),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,Z5050,Z940,Z940⟩,⟨Z2006,(R Z5810 u102 102),Z2006,Z2006⟩,⟨(R u63 Z2824 63),(R Z7450 u34 34),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1192,Z5191,Z1192,Z1192⟩,⟨Z2136,(R Z6256 u34 34),Z2136,Z2136⟩,⟨(R u90 Z3007 90),(R Z7646 u34 34),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4778 u84 84),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1423 90),(R (R Z5309 u84 84) u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2330,Z6728,Z2330,Z2330⟩,Z3215⟩,⟨⟨Z709,(R Z4926 u84 84),Z709,Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5649 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6982 u34 34),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,(R Z5070 u84 84),Z980,Z980⟩,⟨Z2033,Z5841,Z2033,Z2033⟩,⟨Z2878,(R Z7508 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z372,(R Z4247 u84 84),Z372,Z372⟩,⟨Z1280,(R Z5240 u84 84),Z1280,Z1280⟩,⟨Z2179,(R Z6411 u34 34),Z2179,Z2179⟩,⟨(R u127 Z3063 127),(R Z7694 u34 34),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,(R Z4829 u102 102),Z579,Z579⟩,⟨Z1494,(R Z5460 u112 112),Z1494,Z1494⟩,⟨Z2353,(R Z6794 u88 88),Z2353,Z2353⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z728 15),Z4964,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1813 u100 100),(R Z5694 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2635 113),(R (R Z7085 u34 34) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3771,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u86 Z1059 86),Z5131,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u36 Z2049 36),Z5861,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2910 u88 88),(R (R Z7528 u34 34) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z403 u88 88),Z4688,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5263 u84 84),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z2237 u108 108),(R Z6540 u34 34),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3122 u108 108),(R Z7746 u34 34),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z618,(R (R Z4872 u102 102) u112 112),Z618,Z618⟩,⟨(R u90 Z1533 90),Z5497,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2369,Z6832,Z2369,Z2369⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z752 79),Z5001,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1873,Z5730,Z1873,Z1873⟩,⟨(R u49 Z2706 49),(R Z7136 u34 34),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3847,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1132,(R Z5163 u102 102),Z1132,Z1132⟩,⟨Z2108,(R Z6063 u34 34),Z2108,Z2108⟩,⟨Z2965,(R Z7566 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z460,Z4750,Z460,Z460⟩,⟨Z1390,(R Z5292 u84 84),Z1390,Z1390⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6567 u34 34),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3177,Z7778,Z3177,Z3177⟩⟩,⟨⟨Z688,Z4902,Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5604 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6868,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z785 79),Z5029,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1928,Z5752,Z1928,Z1928⟩,⟨Z2764,(R Z7354 u34 34),Z2764,Z2764⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,Z5054,Z962,Z962⟩,⟨Z2015,(R Z5814 u102 102),Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R Z7489 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4087 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1202,(R Z5211 u84 84),Z1202,Z1202⟩,⟨Z2142,(R Z6354 u88 88),Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R Z7651 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4783 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1433 90),Z5431,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2340,Z6744,Z2340,Z2340⟩,Z3220⟩,⟨⟨Z713,(R Z4931 u84 84),Z713,Z713⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5656,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6995 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,Z5091,Z990,Z990⟩,⟨(R u36 Z2037 36),Z5846,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2884,(R (R Z7512 u34 34) u88 88),Z2884,Z2884⟩⟩,⟨⟨Z378,(R Z4519 u102 102),Z378,Z378⟩,⟨(R u90 Z1318 90),(R Z5246 u84 84),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2183 u108 108),(R Z6456 u34 34),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3087 44),Z7715,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z586,Z4848,Z586,Z586⟩,⟨Z1499,(R Z5474 u102 102),Z1499,Z1499⟩,⟨Z2357,(R Z6802 u88 88),Z2357,Z2357⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z737 15),(R Z4982 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5704 u112 112),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2652,(R Z7097 u34 34),Z2652,Z2652⟩,Z3501⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3813,(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5139 u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5865 u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2921 49),(R Z7542 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4716 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R Z5267 u84 84),Z1341,Z1341⟩,⟨(R u44 Z2243 44),(R Z6546 u34 34),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3128 63),(R Z7752 u34 34),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4876,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1538 90),(R Z5504 u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2381,Z6838,Z2381,Z2381⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z757 79),(R Z5008 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,Z5736,Z1896,Z1896⟩,⟨(R u113 Z2731 113),(R (R Z7310 u34 34) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3561⟩⟩,⟨⟨⟨Z262,Z3859,Z262,Z262⟩,⟨Z1154,Z5173,Z1154,Z1154⟩,⟨Z2113,Z6128,Z2113,Z2113⟩,⟨(R Z2988 u26 26),(R Z7594 u34 34),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z477,Z4757,Z477,Z477⟩,⟨Z1399,(R Z5296 u84 84),Z1399,Z1399⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6628,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3196,Z7850,Z3196,Z3196⟩⟩,⟨⟨Z693,Z4909,Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5618 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6887 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z790 79),Z5034,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1938,(R Z5796 u102 102),Z1938,Z1938⟩,⟨(R Z2777 u22 22),(R Z7361 u34 34),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3699,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5060 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2024,(R Z5824 u112 112),Z2024,Z2024⟩,⟨(R u127 Z2849 127),(R Z7497 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4153 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),(R (R Z5218 u84 84) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2149 44),(R (R Z6363 u34 34) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3045 127),Z7683,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4805,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1447,Z5447,Z1447,Z1447⟩,⟨Z2344,Z6768,Z2344,Z2344⟩,Z3225⟩,⟨⟨Z717,(R Z4936 u84 84),Z717,Z717⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),Z5662,(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2610 49),(R Z7000 u34 34),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3415⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1023,Z5099,Z1023,Z1023⟩,⟨(R u36 Z2041 36),Z5850,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2891,(R Z7519 u88 88),Z2891,Z2891⟩⟩,⟨⟨Z386,Z4545,Z386,Z386⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z5254 u84 84) u112 112),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2187,(R Z6496 u34 34),Z2187,Z2187⟩,⟨Z3106,Z7731,Z3106,Z3106⟩⟩,⟨⟨Z605,Z4853,Z605,Z605⟩,⟨Z1510,(R Z5484 u112 112),Z1510,Z1510⟩,⟨Z2361,(R Z6808 u34 34),Z2361,Z2361⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z744 79),Z4988,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5718 u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u36 Z2667 36),Z7124,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3823,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1112 86),Z5146,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5915 u34 34),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2946 113),(R Z7550 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4736,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R (R Z5281 u84 84) u102 102) u112 112),Z1362,Z1362⟩,⟨(R u44 Z2248 44),(R Z6556 u34 34),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3153 127),(R Z7757 u34 34),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4890 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1542,Z5508,Z1542,Z1542⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6842 u34 34),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z761 15),(R Z5021 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1913,(R Z5743 u112 112),Z1913,Z1913⟩,⟨(R u113 Z2739 113),Z7332,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3589⟩⟩,⟨⟨⟨Z275,Z3866,Z275,Z275⟩,⟨(R Z1179 u88 88),(R Z5179 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,Z6140,Z2121,Z2121⟩,⟨Z2992,Z7637,Z2992,Z2992⟩⟩,⟨⟨(R Z485 u26 26),Z4767,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1403,(R Z5301 u84 84),Z1403,Z1403⟩,⟨Z2295,Z6667,Z2295,Z2295⟩,Z3200⟩,⟨⟨Z697,Z4915,Z697,Z697⟩,⟨Z1629,Z5635,Z1629,Z1629⟩,⟨(R u49 Z2515 49),(R (R Z6949 u34 34) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5040,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1945 u34 34),(R Z5800 u102 102),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u86 Z2783 86),(R Z7400 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3706,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z976,(R Z5066 u84 84),Z976,Z976⟩,⟨Z2029,(R Z5833 u112 112),Z2029,Z2029⟩,⟨Z2859,(R Z7503 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z353,(R Z4225 u84 84),Z353,Z353⟩,⟨(R u90 Z1265 90),(R Z5235 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2169,(R Z6390 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3056 127),(R Z7689 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4810,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R Z5455 u102 102),Z1471,Z1471⟩,⟨Z2349,Z6776,Z2349,Z2349⟩,Z3229⟩,⟨⟨Z721,Z4959,Z721,Z721⟩,⟨Z1791,(R Z5679 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2624 113),(R Z7072 u34 34),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3763,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u86 Z1052 86),(R Z5118 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2045,(R Z5857 u112 112),Z2045,Z2045⟩,⟨Z2902,(R (R Z7523 u34 34) u88 88),Z2902,Z2902⟩⟩,⟨⟨Z397,(R Z4657 u112 112),Z397,Z397⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5259 u84 84) u102 102),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2229,(R Z6535 u34 34),Z2229,Z2229⟩,⟨(R Z3118 u108 108),(R Z7740 u34 34),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z614 u108 108),Z4858,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5491,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2365,Z6825,Z2365,Z2365⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z748 79),(R Z4993 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1837 36),(R Z5722 u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z7131 u34 34),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1122 86),(R Z5159 u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2095,(R Z5992 u34 34),Z2095,Z2095⟩,⟨(R u113 Z2955 113),(R Z7561 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4744,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R Z5285 u84 84),Z1375,Z1375⟩,⟨(R u44 Z2252 44),(R Z6562 u34 34),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3164 127),(R Z7765 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4895,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1546 86),(R Z5599 u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6847 u34 34),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z765 15),(R (R Z5025 u102 102) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1920 u102 102),(R Z5748 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,Z7340,Z2750,Z2750⟩,Z3598⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z3875,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1188,(R Z5187 u112 112),Z1188,Z1188⟩,⟨Z2131,Z6163,Z2131,Z2131⟩,⟨(R u90 Z2998 90),Z7642,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4773 u84 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1413,(R Z5305 u84 84),Z1413,Z1413⟩,⟨Z2326,Z6719,Z2326,Z2326⟩,Z3209⟩,⟨⟨Z705,Z4920,Z705,Z705⟩,⟨(R Z1654 u88 88),(R Z5643 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2531 113),Z6971,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3327⟩,⟨⟨Z925,Z5045,Z925,Z925⟩,⟨Z1999,(R Z5804 u102 102),Z1999,Z1999⟩,⟨Z2806,(R Z7410 u88 88),Z2806,Z2806⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31535 ok31535)
