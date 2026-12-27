import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s31033 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490139) (lf 127554758180906) (lf 155653)) (node (lf 1026919682161262724) (lf 810727103401459728) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 981884780365381686) (lf 1613893) (lf 1613893)) (node (lf 2056427) (lf 8117315064743311228936) (lf 2056427) (lf 2056427))) (node (node (lf 11476770955) (lf 1116999919636250640) (lf 108864805060676) (lf 11476770955)) (node (lf 16040452263) (lf 837755300919853084) (lf 16040452263) (lf 16040452263)) (node (lf 14832738445) (lf 860280996711710732) (lf 14832738445) (lf 14832738445)) (node (lf 68727329169461) (lf 8560054939110678544396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570453523) (lf 119857706909740) (lf 5570453523) (lf 5570453523)) (node (lf 1098981675520925874) (lf 963875879145439272) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120901717) (lf 1004406082405629994) (lf 8120901717) (lf 8120901717)) (node (lf 16846315707) (lf 990899676335603732) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638221) (lf 107215269298240) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029098) (lf 1080977167783411756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 1099000917913403462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 108862657576996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3285391) (lf 115460666966066) (lf 1335443)) (node (lf 1035927981531652258) (lf 1116971880478834704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575395639430) (lf 9150512907644345892928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 8117414143935113560072) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 981891931620196380) (lf 8560280149878373056580) (lf 86321394720907)) (node (lf 32439284424723) (lf 1116978477548601372) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438002440724053245970) (lf 122606552645652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 111060070252556) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237139) (lf 107214061338670) (lf 1237139) (lf 1237139)) (node (lf 100617327796375) (lf 8322187304) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 945860937054306354) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 990910671452045332) (lf 1007735) (lf 1007735))) (node (node (lf 516111) (lf 963883583041880142) (lf 516111) (lf 516111)) (node (lf 35738221977629) (lf 810743596075876398) (lf 35738221977629) (lf 35738221977629)) (node (lf 8929278100447367282850) (lf 1098993770618060882) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 6936741474914936373286) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 108863999754296) (lf 13221568645)) (node (lf 32438747504683) (lf 783712100156801052) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829040082955) (lf 1117012562409111636) (lf 58829040082955) (lf 58829040082955)) (node (lf 1974385) (lf 134149546344456) (lf 1974385) (lf 1974385))) (node (node (lf 3154239499) (lf 105564055535656) (lf 127557442535506) (lf 3154239499)) (node (lf 33538930286643) (lf 810743593928343592) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672078421) (lf 122609640030228) (lf 64327672078421) (lf 64327672078421)) (node (lf 66527500640313) (lf 11006148628) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101165808402568) (lf 963877534721294388) (lf 101165808402568) (lf 101165808402568)) (node (lf 66524816023605) (lf 864790088797028396) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294605) (lf 1004421476508172344) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445859000902036996286) (lf 6789167521225479897124) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 1080983770423492698) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 105565801365660) (lf 7084369478396991160372) (lf 105565801365660) (lf 105565801365660)) (node (lf 16443547813) (lf 76974940848136) (lf 16443547813) (lf 16443547813)) (node (lf 3506491) (lf 103365233573926) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 13086916643) (lf 8560172059089269456956) (lf 13355901063)) (node (lf 33538124898341) (lf 6862999529118679597084) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058123378647646346) (lf 860290892048072712) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846332147) (lf 8117306059743079727116) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971784716) (lf 98966985670700) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661720085) (lf 98964368425000) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 12819136548) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 1098976173398310932) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550627467) (lf 107214598537270) (lf 12550627467) (lf 12550627467)) (node (lf 1116998273120780468) (lf 1080966172666970156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510666272924) (lf 13153894463) (lf 121510666272924) (lf 121510666272924)) (node (lf 3219847) (lf 101166076067876) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 810727101253877776) (lf 417827) (lf 417827)) (node (lf 11806492703664705601568) (lf 1080962874132299828) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274537) (lf 7231862342004387381256) (lf 7047274537) (lf 7047274537)) (node (lf 3490121) (lf 9002956955159259398182) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 9003056036550084984874) (lf 1106053)) (node (lf 25841275035655) (lf 819734302656217104) (lf 25841275035655) (lf 25841275035655)) (node (lf 112163408068740) (lf 7527136375461634375738) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040943787) (lf 93467615510536) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 89620667007004) (lf 8117477227315245695044) (lf 11476885643)) (node (lf 12953444497) (lf 864776898684125212) (lf 12953444497) (lf 12953444497)) (node (lf 1504245711217672206) (lf 1004406080392364044) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 112434676543674628493180980) (lf 8560117989505461846028) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161240211) (lf 10939760684) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 105561438289960) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 972882534281707562) (lf 1794139) (lf 1794139)) (node (lf 1130536563082215610) (lf 972886377069330452) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 846764701413228684) (lf 1080969474624847936) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548349) (lf 136347495596076) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1098989372571549770) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 118758262374436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3457393) (lf 9003056040948131495986) (lf 872488965)) (node (lf 31338833174565) (lf 783712100156768284) (lf 31338833174565) (lf 31338833174565)) (node (lf 4765294601) (lf 105561438453824) (lf 4765294601) (lf 4765294601)) (node (lf 7449927759) (lf 107761266884616) (lf 7449927759) (lf 7449927759))) (node (node (lf 112709673787525) (lf 107212853706780) (lf 118760544075846) (lf 112709673787525)) (node (lf 92487031319405306755432466) (lf 1116978477817331740) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089988771729391762) (lf 122607492284436) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130775) (lf 127552744914956) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 1080959579020197934) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 119855089664040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 990896933328093234) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 1098999263142838292) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 113262784905294) (lf 1319055) (lf 1319055)) (node (lf 68723839311901) (lf 837765193840148526) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 1044953873624399960) (lf 7047258149) (lf 7047258149)) (node (lf 3162419) (lf 9002776811174164250662) (lf 3162419) (lf 3162419)))) (node (node (node (lf 882795696314450053) (lf 3375485) (lf 115461069619256) (lf 882795696314450053)) (node (lf 58827831894059) (lf 864776894657429532) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233316286277107722) (lf 136347764326484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 202318730371176) (lf 8560280116893024223240) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 9731956875) (lf 13086916648) (lf 127558113624156) (lf 9731956875)) (node (lf 33538661834789) (lf 95663149137960) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327403610133) (lf 127556167467028) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445145505848) (lf 1098968476816801812) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972878685320429704) (lf 837769597188259894) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11511308765289750364200) (lf 1116991671687872556) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6241820749) (lf 1099000916973879352) (lf 6241820749) (lf 6241820749)) (node (lf 8658067521) (lf 8117333094534983532580) (lf 8658067521) (lf 8658067521))) (node (node (lf 270365) (lf 1117024662070427760) (lf 270365) (lf 270365)) (node (lf 532543) (lf 837768492375031860) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 828737101985120264) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 9002857875967457067046) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2751602697) (lf 107212047712272) (lf 115461338054716) (lf 2751602697)) (node (lf 1351112876580225060) (lf 8855247889082935050268) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 42336231399437) (lf 891817738707189768) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 6789149493632830849036) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 100060054863916) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 100061195714600) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116066455) (lf 1044940127917113380) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 945857082320945172) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1286173) (lf 927848738104918074) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 927847081589604396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 1004418178778546244) (lf 1827031) (lf 1827031)) (node (lf 3457291) (lf 9002839860469435924516) (lf 3457291) (lf 3457291))) (node (node (lf 1466531) (lf 1080943082922639376) (lf 1466531) (lf 1466531)) (node (lf 17248559293) (lf 981883683135504436) (lf 17248559293) (lf 17248559293)) (node (lf 8121032745) (lf 7748371176069194350600) (lf 8121032745) (lf 8121032745)) (node (lf 3440975) (lf 6789203553321033809962) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 9002839868166017318962) (lf 1597573)) (node (lf 56628540203047) (lf 7600923328666862616592) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839118407) (lf 927843783457488954) (lf 5839118407) (lf 5839118407)) (node (lf 16175161549) (lf 97865662087176) (lf 16175161549) (lf 16175161549))) (node (node (lf 1155085) (lf 819744752848519196) (lf 127556503011396) (lf 1155085)) (node (lf 12886327440) (lf 8043699236229295472668) (lf 12886327440) (lf 12886327440)) (node (lf 131405532717199) (lf 12818939916) (lf 131405532717199) (lf 131405532717199)) (node (lf 136355885498596) (lf 8117414146134136815628) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10182836931262867980292) (lf 819750800632234030) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633258023) (lf 1080976068271767592) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694859) (lf 1004403883919212594) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227619420) (lf 14496235540) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 990895282651873420) (lf 107215269625920) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311931) (lf 117656066375724) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 14967046232) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 8560235096289913225252) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 7969840217733447778360) (lf 1409392645)) (node (lf 57728185999399) (lf 864776894657396764) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047159877) (lf 981896874993287244) (lf 7047159877) (lf 7047159877)) (node (lf 16175194319) (lf 108860778528776) (lf 16175194319) (lf 16175194319))) (node (node (lf 7526974222789667537028) (lf 95668450738216) (lf 8117513257211776352326) (lf 7526974222789667537028)) (node (lf 133603213615283) (lf 102258474057768) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369429) (lf 107764957872148) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 8560262104693537964044) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 95668451377198) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 810743593928343596) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1004406083345154104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 6789149506826970382372) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 131952334995540) (lf 1269903) (lf 1269903)) (node (lf 68723570745373) (lf 918829987132964910) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908965) (lf 1098999268176199772) (lf 1908965) (lf 1908965)) (node (lf 3506487) (lf 7231952430489609371686) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 134152767569976) (lf 4765048839)) (node (lf 90068884532267569981440010) (lf 963856087935975452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455051) (lf 1004379691844468744) (lf 113813212455051) (lf 113813212455051)) (node (lf 17248952553) (lf 747674506507747340) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 119859854393384) (lf 9002984000946279481426) (lf 11745222795)) (node (lf 64324987412517) (lf 864790088797028392) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 1004400584444756004) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456473) (lf 945847186716147732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107144219) (lf 918841538581725238) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297269) (lf 918834384642424876) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241755165) (lf 1004413780195098684) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 7231925407792333471780) (lf 1056881) (lf 1056881))) (node (node (lf 1319069) (lf 702640709660016656) (lf 1319069) (lf 1319069)) (node (lf 1581247) (lf 864790090139303988) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 945830694041583624) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 8117450189224807006246) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79174032212100) (lf 819744752043212816) (lf 134153036005436) (lf 79174032212100)) (node (lf 61026049810471) (lf 7084369465202851627036) (lf 61026049810471) (lf 61026049810471)) (node (lf 1495245658989821964) (lf 14966390792) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 2007157) (lf 8560036924712169029644) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 107214866432044) (lf 10805715085) (lf 10805715085)) (node (lf 134702859460787) (lf 864793387331960872) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002144061472918) (lf 1004410480183771174) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9187586568371679461560) (lf 12616957972) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51129237020685) (lf 1080971125435793466) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 1080969471201902636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337443753328672) (lf 1044942878508122180) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3490065) (lf 8117414159328276348964) (lf 3490065) (lf 3490065))) (node (node (lf 55528357437477) (lf 819734300642869264) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 837769591886659638) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465828) (lf 9002749773083725561864) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293523) (lf 8560118005998136262698) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 8560136024794692288562) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 9150449830861283524624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486173319) (lf 102262903570490) (lf 127007486173319) (lf 127007486173319)) (node (lf 131957100675276) (lf 8560117987306438590472) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 42334217805837) (lf 927831143905607708) (lf 8560235113882099269700) (lf 42334217805837)) (node (lf 131954281660560) (lf 927827290783072284) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998018190) (lf 1004421473555382284) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 134706416615604) (lf 8560172032700990390284) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10182981059645553156100) (lf 878307492130979886) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101717107957911) (lf 1117005965339246632) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 1004411580500721714) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020088513050675216444) (lf 972892974139195412) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 270351) (lf 981896882039767116) (lf 270351) (lf 270351)) (node (lf 33539064438813) (lf 131949717749804) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 16376127604) (lf 1925283) (lf 1925283)) (node (lf 3309867) (lf 8560280132286187012132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 7748515317645549535288) (lf 4630683653)) (node (lf 57727112224777) (lf 981870486713860124) (lf 57727112224777) (lf 57727112224777)) (node (lf 1477237858288320520) (lf 1080977167783460942) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16040911055) (lf 115457848393736) (lf 16040911055) (lf 16040911055))) (node (node (lf 918820095555379332) (lf 100066497314856) (lf 120959835799626) (lf 918820095555379332)) (node (lf 8929043885775664726162) (lf 5637505064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135158341) (lf 111063492804628) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 801730896981164052) (lf 2039929) (lf 2039929))) (node (node (lf 12416458889) (lf 837768497676632116) (lf 12416458889) (lf 12416458889)) (node (lf 35737953558569) (lf 95663149137964) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869909) (lf 909832140437930040) (lf 6241869909) (lf 6241869909)) (node (lf 2023647) (lf 7969741127546529169444) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 981902379597906006) (lf 1564823) (lf 1564823)) (node (lf 106115557138589) (lf 1080959575597416494) (lf 106115557138589) (lf 106115557138589)) (node (lf 2007269) (lf 6124949611188743929864) (lf 2007269) (lf 2007269)) (node (lf 3309881) (lf 8117396146029278461990) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 8560280143281303289912) (lf 13355786375)) (node (lf 1053944579064422562) (lf 85770228826140) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410416439435) (lf 1004393985495842824) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 6272631652368769122316) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 10939760680) (lf 9003002018643323879512) (lf 13892968591)) (node (lf 64325524332597) (lf 963869282075574312) (lf 64325524332597) (lf 64325524332597)) (node (lf 12618104419557713690646) (lf 1004406082002976804) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141303956283609) (lf 882803388063301652) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550643867) (lf 981884785264377910) (lf 12550643867) (lf 12550643867)) (node (lf 12953526453) (lf 100063880069164) (lf 12953526453) (lf 12953526453)) (node (lf 68725718491165) (lf 1099000917242314812) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018049) (lf 9002812838871671652388) (lf 17249018049) (lf 17249018049))) (node (node (lf 1581217) (lf 702640712344371216) (lf 1581217) (lf 1581217)) (node (lf 1581121) (lf 918833288352202804) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 6272631650169745866760) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 118758396592166) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033517067) (lf 864770297789153296) (lf 9002983988851651575868) (lf 5033517067)) (node (lf 11745452199) (lf 7084387479601361141788) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849485) (lf 1004423672310235144) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867093) (lf 6936741460621285212172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 10939433004) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 1116994970222805032) (lf 134702591025317) (lf 134702591025317)) (node (lf 729175) (lf 1004418176765280294) (lf 729175) (lf 729175)) (node (lf 8389615707) (lf 891820483057057812) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 918841539252813888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260109995) (lf 1080976068271767596) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 1004418178912763974) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 107763145932836) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414894044026257412) (lf 1116971880478507024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 9150449851752004452406) (lf 1614019) (lf 1614019)) (node (lf 136355549880548) (lf 7231871349203642138632) (lf 136355549880548) (lf 136355549880548)) (node (lf 3473751) (lf 8117414162626811232298) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 155655) (lf 3293533) (lf 134151828045866) (lf 155655)) (node (lf 1026919682161262724) (lf 8855247882485865283600) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5704884293) (lf 1080963973643927606) (lf 5704884293) (lf 5704884293)) (node (lf 1925323) (lf 8560036922513145774088) (lf 1925323) (lf 1925323))) (node (node (lf 13624254603) (lf 89619862355984) (lf 7748524331441874059332) (lf 13624254603)) (node (lf 16040452239) (lf 7527136358968959959068) (lf 16040452239) (lf 16040452239)) (node (lf 990904631520952460) (lf 860285394758287372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676557187077582389300) (lf 6789203536828359393292) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 119859854393388) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 981890277923356712) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 991321) (lf 882810541734133802) (lf 991321) (lf 991321)) (node (lf 16846250203) (lf 1044942872669356052) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 963877535526600768) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227824150620029082) (lf 113258019799084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 13557555274) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 8560181053094384680996) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3375473) (lf 118759201898546) (lf 1597587)) (node (lf 1035923583015338118) (lf 79173159387152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 963875879145603136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 8560136001704948105224) (lf 7584211023) (lf 7584211023))) (node (node (lf 112709673787531) (lf 1080953531236483100) (lf 9003002007648207601732) (lf 112709673787531)) (node (lf 63225878470707) (lf 85770229153820) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020455122562727954) (lf 122606686879764) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 115458116829196) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237127) (lf 963877534318641198) (lf 1237127) (lf 1237127)) (node (lf 135801968418983) (lf 1117010363385823272) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 1004418177570586674) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007727) (lf 1044953867785797652) (lf 1007727) (lf 1007727))) (node (node (lf 10551816850932691550222) (lf 981897981551394894) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 68723839311925) (lf 9150395804158429397038) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 1099000918718709842) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 93469628776486) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 7748524324844804292664) (lf 11074117765)) (node (lf 32438613270539) (lf 810733698323677212) (lf 32438613270539) (lf 32438613270539)) (node (lf 58829979639883) (lf 119855089664084) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317723713640) (lf 8117513223126915891208) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 5301723147) (lf 107215269134376) (lf 134154512400466) (lf 5301723147)) (node (lf 31339638579237) (lf 819750793317302312) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133264076821) (lf 118760074313748) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445950943320) (lf 945846087204503572) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 118757994446984) (lf 1080962877555081268) (lf 118757994446984) (lf 118757994446984)) (node (lf 66524279119913) (lf 918833285130780716) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605909) (lf 990896933730746424) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067577) (lf 6936741473815424745508) (lf 8658067577) (lf 8658067577))) (node (node (lf 1318945) (lf 1117012567442522202) (lf 1318945) (lf 1318945)) (node (lf 103916332548252) (lf 819754093865517108) (lf 103916332548252) (lf 103916332548252)) (node (lf 15369543845) (lf 7969624018563054534664) (lf 15369543845) (lf 15369543845)) (node (lf 3522875) (lf 7969840207837843128358) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 734172510832263184) (lf 9002893916859104002108) (lf 13356032135)) (node (lf 24741897609229) (lf 7084360458003596869660) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 1004406080123928584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 8560027917512914272268) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784712) (lf 98960543219756) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299813) (lf 837769590141796392) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441649815) (lf 14966620196) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 846777889042399252) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698111115) (lf 864793393975787578) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 1116994970222805036) (lf 1531963) (lf 1531963)) (node (lf 14832844956) (lf 13154902084) (lf 14832844956) (lf 14832844956)) (node (lf 3293443) (lf 7969822192339821985828) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 864770297587630096) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705568800) (lf 1116991671688134708) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121098345) (lf 7305649318299359805448) (lf 8121098345) (lf 8121098345)) (node (lf 3162443) (lf 8560262118987189125158) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 6936804531906789441586) (lf 1138821)) (node (lf 30239321546759) (lf 7084387473004291375120) (lf 30239321546759) (lf 30239321546759)) (node (lf 125357547602052) (lf 9150449853951027707962) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 8560054936911655288840) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 107212853051420) (lf 115461874925636) (lf 13624369291)) (node (lf 16174817455) (lf 7600977378459460927516) (lf 16174817455) (lf 16174817455)) (node (lf 1504262753983479822) (lf 882810539720867852) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 112434676557187076642734132) (lf 9002839847275296391180) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161436819) (lf 13087244332) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 112155823800360) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 990896932791222314) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084829) (lf 990900775847247892) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 990879889489084556) (lf 1080971125838446656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738222026805) (lf 8322187308) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876131) (lf 14094426194) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 120957285662756) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 7231970454783723536440) (lf 1409359877)) (node (lf 22542605918217) (lf 810733698323644444) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047159879) (lf 9150666030031676768320) (lf 7047159879) (lf 7047159879)) (node (lf 7449731119) (lf 7748515291257270468616) (lf 7449731119) (lf 7449731119))) (node (node (lf 112710479126669) (lf 10939105320) (lf 120959567364166) (lf 112710479126669)) (node (lf 102816619602099) (lf 95660598984744) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970752647314) (lf 105015708942356) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 134149814779916) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 1080971124630487086) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 1117024657037197352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 1044940128856637490) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 1099005860212703252) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 117660831105108) (lf 1564833) (lf 1564833)) (node (lf 33538661785629) (lf 864786791604420654) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564549) (lf 1098997069152944216) (lf 7852564549) (lf 7852564549)) (node (lf 3309875) (lf 97867675353126) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3391869) (lf 118759604551736) (lf 1105927)) (node (lf 90068884532267570048622626) (lf 918820090991181852) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99740291233317385788735498) (lf 9150566962934502342742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194345) (lf 9003001974662858768392) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956871) (lf 117658683621416) (lf 134155183489116) (lf 9731956871)) (node (lf 33538661834773) (lf 1116988373152940072) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045637) (lf 134153237331988) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955257345633878072) (lf 765703198936973332) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118759605141640) (lf 878304194132918326) (lf 118759605141640) (lf 118759605141640)) (node (lf 11511308769138242388008) (lf 98964368425004) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8389369941) (lf 882810542942093372) (lf 8389369941) (lf 8389369941)) (node (lf 8658034801) (lf 8560054952304818077732) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 131954482577520) (lf 4362346513) (lf 4362346513)) (node (lf 516155) (lf 9150422829054728552500) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 882780298318872584) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 7305793449980110340134) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061023700435124228) (lf 89619861700624) (lf 118759872987196) (lf 9740061023700435124228)) (node (lf 1351112876580225036) (lf 9150395794262824747036) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51132458688525) (lf 1004411577682149384) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 6936723446222775697420) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956873) (lf 107214597963820) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740197) (lf 1080963973643681832) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 1099000915631702052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 990893079265738772) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 33537051025429) (lf 102265520816186) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399648939) (lf 105558753935404) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 972885284470063172) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 7231970443788607258660) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 1116971880478474256) (lf 1351717) (lf 1351717)) (node (lf 12953526433) (lf 9150666023434607001652) (lf 12953526433) (lf 12953526433)) (node (lf 108807751488355205487820840) (lf 7969732104954111623176) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457359) (lf 6936777505910978658346) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 103366038880306) (lf 1138823)) (node (lf 56628540137479) (lf 864770298930003984) (lf 56628540137479) (lf 56628540137479)) (node (lf 56630687948871) (lf 981886979388637242) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175112397) (lf 6936804508817045258248) (lf 16175112397) (lf 16175112397))) (node (node (lf 24740957921293) (lf 837759151358033948) (lf 134153572876356) (lf 24740957921293)) (node (lf 16107700398) (lf 8855355975473992138780) (lf 16107700398) (lf 16107700398)) (node (lf 1071978770998051014) (lf 14966423564) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1117027414004498612) (lf 8560136003903971360780) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10182981059645553156114) (lf 878301994572759086) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 93696104730989123407855638) (lf 1117004865827602472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191374922) (lf 1004406082942500914) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14020102025499227619388) (lf 14764703764) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 990895282853224588) (lf 927853686511222860) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 33539064504365) (lf 1080983764853276716) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892515) (lf 14967079004) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 9002956954059747770404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 8560136028093227171896) (lf 2483134469)) (node (lf 57727112241161) (lf 918820090991149084) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973254153) (lf 1117004865827668044) (lf 5973254153) (lf 5973254153)) (node (lf 16175194287) (lf 8117459179931387346952) (lf 16175194287) (lf 16175194287))) (node (node (lf 918813498284261508) (lf 107214061027368) (lf 8560280150977884684358) (lf 918813498284261508)) (node (lf 133603213598867) (lf 105557411594280) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995625029) (lf 122608700391444) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 8560280119092047478796) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376969) (lf 107214061666350) (lf 12416376969) (lf 12416376969)) (node (lf 35737953558581) (lf 819750793317302316) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 882810542673657912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 6936723459416915230756) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 131954482479188) (lf 1564827) (lf 1564827)) (node (lf 106115557187765) (lf 927837186387722286) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443580645) (lf 1099005865245966440) (lf 16443580645) (lf 16443580645)) (node (lf 3178809) (lf 7305739406784581795878) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 8560235107285029503032) (lf 9597689991)) (node (lf 102816082649227) (lf 981870486713892892) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314784459) (lf 105012487421960) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974505) (lf 9395404812) (lf 1974505) (lf 1974505))) (node (node (lf 13892706443) (lf 131952334995496) (lf 8560280157574954451026) (lf 13892706443)) (node (lf 64324987412501) (lf 918833285130780712) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 860288694903832612) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 1044926379994693652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107389979) (lf 927848737836482614) (lf 6107389979) (lf 6107389979)) (node (lf 12953526455) (lf 100061195714604) (lf 12953526455) (lf 12953526455)) (node (lf 8389369885) (lf 12819333180) (lf 8389369885) (lf 8389369885)) (node (lf 8657969217) (lf 97867541135396) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813393) (lf 6641530507245635469328) (lf 10805813393) (lf 10805813393)) (node (lf 1564859) (lf 9150449850652492824628) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 1044909887320129544) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 8560172046994641551398) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 878301992559493136) (lf 9002956967253887303740) (lf 1138699)) (node (lf 11142112669538808283150) (lf 7527091322972686172188) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758980293) (lf 945860934235734024) (lf 13758980293) (lf 13758980293)) (node (lf 68727597867123) (lf 9002758782482003574796) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805715081) (lf 105564055535660) (lf 10805715081) (lf 10805715081)) (node (lf 134702322573477) (lf 918836583665713192) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 1004411579695415334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302006923448) (lf 972880879511109652) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51131384569877) (lf 1116999922454822970) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393259) (lf 1116998268757737516) (lf 138001394393259) (lf 138001394393259)) (node (lf 193522637176864) (lf 1098986074036666436) (lf 193522637176864) (lf 193522637176864)) (node (lf 3522833) (lf 8560136017098110894116) (lf 3522833) (lf 3522833))) (node (node (lf 88253503491431971867082756) (lf 864770297587662864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 7527136373262611120182) (lf 565315) (lf 565315)) (node (lf 131957033582820) (lf 6272640657369000624136) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359063) (lf 9002839863767970807850) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 9002857882564526833714) (lf 1204363)) (node (lf 127005875364007) (lf 864770301614358544) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575865442498) (lf 918839882737614912) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16108044492) (lf 9002839845076273135624) (lf 16108044492) (lf 16108044492))) (node (node (lf 81000833945388945089052676) (lf 89620667334684) (lf 9002956971651933814852) (lf 81000833945388945089052676)) (node (lf 16107700368) (lf 963856087936303132) (lf 16107700368) (lf 16107700368)) (node (lf 8781650092016033906830) (lf 990896930777956364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136355885383860) (lf 108861046964236) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 3691175955) (lf 927848737299611694) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669491) (lf 119852807913512) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 909832140035276850) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025498824769596) (lf 990907372917112852) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 221207) (lf 1117004870861127756) (lf 221207) (lf 221207)) (node (lf 68723570860077) (lf 136347764326444) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 16376389748) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 9003056033251550101540) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 7969876246530466807864) (lf 4630814725)) (node (lf 57728185999369) (lf 1080949679992406044) (lf 57728185999369) (lf 57728185999369)) (node (lf 1477237858288304136) (lf 113258019848270) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 16040911023) (lf 118756383326216) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 107214597963816) (lf 127556905664586) (lf 1171471)) (node (lf 8929061900174174208146) (lf 131948911886376) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 46734814781461) (lf 1564692) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077785) (lf 828752495148040212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563942537) (lf 878307492533633076) (lf 14563942537) (lf 14563942537)) (node (lf 66524816023607) (lf 95665833492524) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869901) (lf 12819300408) (lf 6241869901) (lf 6241869901)) (node (lf 2023615) (lf 8117315080136474017828) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 1080981571400237142) (lf 1826967) (lf 1826967)) (node (lf 864795044787683484) (lf 1116988373153251374) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876165) (lf 6789032397843495747592) (lf 1876165) (lf 1876165)) (node (lf 3359035) (lf 8560118003799113007142) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 9003056044246666379320) (lf 11208351879)) (node (lf 1053937981793255562) (lf 7527055294175667142684) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478226456770) (lf 1004396184519131144) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679219) (lf 6789140486433576091660) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 13087244328) (lf 9003056064037875679324) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 981883680853491752) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 882810541331480612) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283577) (lf 11945787412) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698127515) (lf 981891933365026870) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184565) (lf 864793387331960876) (lf 136902151184565) (lf 136902151184565)) (node (lf 105181121517887267174711324) (lf 891820491177246788) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17248952513) (lf 6936804524210208047140) (lf 17248952513) (lf 17248952513))) (node (node (lf 303139) (lf 8043483056850111528976) (lf 303139) (lf 303139)) (node (lf 11806208975238779568160) (lf 927840484922605620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 6567779555349635563528) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 120957419880486) (lf 3342661) (lf 3342661)))) (node (node (node (lf 80396297311661228071944203) (lf 878307490117713936) (lf 8560280145480326545468) (lf 80396297311661228071944203)) (node (lf 11745452175) (lf 7527109337371195686940) (lf 11745452175) (lf 11745452175)) (node (lf 13758980237) (lf 1044940126038065160) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 93467883945996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 13086916652) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460773) (lf 918839882200645672) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901719) (lf 1004421475300212774) (lf 8120901719) (lf 8120901719)) (node (lf 8389615675) (lf 13153894420) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 927847087293972544) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260109979) (lf 1117004865827602476) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 1004421477447696454) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 7748515306650433257508) (lf 3326229) (lf 3326229))) (node (node (lf 98967120789636) (lf 7084333429808762830864) (lf 98967120789636) (lf 98967120789636)) (node (lf 1630403) (lf 864791192335286326) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 7305658325498614562824) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 8560136020396645777450) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 8560235099588448108586) (lf 155659)) (node (lf 1368103) (lf 9150395787665754980368) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 1116992771199762486) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925291) (lf 9002758780282980319240) (lf 1925291) (lf 1925291))) (node (node (lf 11476787339) (lf 107212048400400) (lf 8117459212916736180292) (lf 11476787339)) (node (lf 131403384971407) (lf 864776895999770652) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 860288693293219852) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582258228) (lf 97865930522636) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161207443) (lf 136350381572140) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574692) (lf 1080969471201902632) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711885015) (lf 12819185706) (lf 16711885015) (lf 16711885015)) (node (lf 16846250171) (lf 1098986069003108372) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 981890282822516800) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150619963546) (lf 119852807913516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 14966931530) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 111061680865316) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 127555295051826) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 981863891926204432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973270597) (lf 1080969471202066496) (lf 5973270597) (lf 5973270597)) (node (lf 7584210991) (lf 9002857859474782650376) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479093899) (lf 1116999920441557020) (lf 9003056050843736145988) (lf 112710479093899)) (node (lf 92484965266054652776169490) (lf 981870488995971100) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970954113218) (lf 105014769303572) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130803) (lf 118756651761676) (lf 16712130803) (lf 16712130803))) (node (node (lf 1499287) (lf 981880387217866798) (lf 1499287) (lf 1499287)) (node (lf 135801968418967) (lf 1080983764853276712) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855819) (lf 972882534818578482) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889000144529899582) (lf 1098997064119549972) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1319067) (lf 1080977173353726030) (lf 1319067) (lf 1319067)) (node (lf 35738221912093) (lf 7084369475098456277038) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 990910678095855704) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 7969759143044550311974) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 7969885253729721565240) (lf 13221601413)) (node (lf 58827831877675) (lf 819740897712635932) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 1117024657037197396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202318730371182) (lf 9002956938666584981512) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 5301723143) (lf 113262784528424) (lf 127557845188696) (lf 5301723143)) (node (lf 31339638579221) (lf 837765192095219752) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 122610042732564) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950812216) (lf 972867685371379732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118759605141654) (lf 98966986260532) (lf 118759605141654) (lf 118759605141654)) (node (lf 66524816023593) (lf 98961684070444) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 1044940129259290680) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067569) (lf 93469494558756) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 119857707188314) (lf 2214830097) (lf 2214830097)) (node (lf 105565801316508) (lf 9150404814656219037748) (lf 105565801316508) (lf 105565801316508)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 8117414160427787976742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 878287698908119056) (lf 108864268189756) (lf 7305658333200028598407)) (node (lf 33538124898317) (lf 7527082315773431414812) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 882810539452432392) (lf 1679437) (lf 1679437)) (node (lf 16443662515) (lf 6272640659568023879692) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971768328) (lf 107214463729708) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325524299797) (lf 864791188308672552) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164807) (lf 1004418176631062564) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 882806686598234132) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698373275) (lf 878307492936286266) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487979) (lf 102262903357484) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832730268) (lf 14966882372) (lf 14832730268) (lf 14832730268)) (node (lf 3482023) (lf 8117396144929766834212) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 918813493921382416) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 98964368687156) (lf 12953559225) (lf 12953559225)) (node (lf 66528037642281) (lf 7453223270889304653832) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391821) (lf 8560280133385698639910) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 101167015591986) (lf 1204357)) (node (lf 56628540153895) (lf 837748701165731856) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026932878448541828) (lf 864793391358541882) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250155) (lf 6789203534629336137736) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 783715955829489692) (lf 118760409858116) (lf 13624500363)) (node (lf 16174669969) (lf 918820091528314908) (lf 16174669969) (lf 16174669969)) (node (lf 1504262753983447054) (lf 891817738975625228) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 136905641320629) (lf 103363488743436) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 945853788618670227) (lf 810743601377476654) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339772796951) (lf 963882476215304232) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978123) (lf 1098983323848310826) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558109) (lf 13556596756) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 990895282853224602) (lf 1116999922857476160) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738222026797) (lf 1080981565829988396) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925351) (lf 14966997074) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 127554355527716) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 103366441533496) (lf 2483101701)) (node (lf 57727112241189) (lf 819740897712603164) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973270537) (lf 1116998269026631744) (lf 5973270537) (lf 5973270537)) (node (lf 16175194347) (lf 8117450172732132589576) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093893) (lf 4496654376) (lf 127556637229126) (lf 112710479093893)) (node (lf 100617462112403) (lf 98959536521256) (lf 100617462112403) (lf 100617462112403)) (node (lf 8929206034056095482002) (lf 122607894986772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 8560235083095773691916) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 1116988376039227438) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 131949717749800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 1098983324385181746) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 6272640672762163413028) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 119857706909780) (lf 1826977) (lf 1826977)) (node (lf 68723570810925) (lf 9150449847353957941294) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564517) (lf 1099000919121363032) (lf 7852564517) (lf 7852564517)) (node (lf 3326259) (lf 9002812839971183280166) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 120958627840056) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 927827290380140572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 1117010363654537302) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974511) (lf 9003056017858387312648) (lf 1974511) (lf 1974511))) (node (node (lf 11745239183) (lf 117660831105064) (lf 134155988795496) (lf 11745239183)) (node (lf 64325524299827) (lf 819754091852234792) (lf 64325524299827) (lf 64325524299827)) (node (lf 51132995510293) (lf 134155384815636) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554777) (lf 882796790993436692) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1269787) (lf 864791194952532022) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 837769590141796396) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 1004410481660166204) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 6789203550022498926628) (lf 1056889) (lf 1056889))) (node (node (lf 270353) (lf 136352529088632) (lf 270353) (lf 270353)) (node (lf 516151) (lf 837768495059386420) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 909801896485748744) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 107763280150566) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9731907719) (lf 783715955024183312) (lf 120958896275516) (lf 9731907719)) (node (lf 1351112876580175884) (lf 810733703155580956) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 51132458639373) (lf 1004413776705437704) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 91268860657676) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 102265520603180) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702591025331) (lf 1116992771199516712) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191327264458147414166) (lf 1004400584578973734) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812360888) (lf 1044936275599491092) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537319477269) (lf 107214866645050) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648923) (lf 963875879145439276) (lf 103916399648923) (lf 103916399648923)) (node (lf 193522637176920) (lf 1004421477313478724) (lf 193522637176920) (lf 193522637176920)) (node (lf 3375377) (lf 103365099356196) (lf 3375377) (lf 3375377))) (node (node (lf 29140078370853) (lf 79173159026704) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559289) (lf 1080962874937835572) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803303) (lf 8117306057544056471560) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490127) (lf 6936804527508742930474) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 7969840214434912895026) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 7896071233846752313360) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 127008023109831) (lf 1080966172667183162) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957100675276) (lf 101164197019656) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 42333143965709) (lf 864780749122306076) (lf 7969939303522319876164) (lf 42333143965709)) (node (lf 16107552912) (lf 9150503880653881835548) (lf 16107552912) (lf 16107552912)) (node (lf 999912930287337614) (lf 945860934504169484) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136355885498548) (lf 7305793435686459179020) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 10182981059645083369476) (lf 837765199141748782) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407757334) (lf 112158508154920) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191374874) (lf 882810542271004722) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672658288700) (lf 15570108436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 112163272949836) (lf 270363) (lf 270363)) (node (lf 33539064504349) (lf 119855089664044) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 15570821224) (lf 1990891) (lf 1990891)) (node (lf 3522857) (lf 8560262117887677497380) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 9002857885863061717048) (lf 4630618117)) (node (lf 31338833158153) (lf 927827290380107804) (lf 31338833158153) (lf 31338833158153)) (node (lf 7046995977) (lf 112158508220492) (lf 7046995977) (lf 7046995977)) (node (lf 16040943823) (lf 7748542312855034740744) (lf 16040943823) (lf 16040943823))) (node (node (lf 918820095555379338) (lf 98966985670696) (lf 9003002008747719229510) (lf 918820095555379338)) (node (lf 6863008549520194945170) (lf 112155286667304) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045651) (lf 108864469516308) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 9003056020057410568204) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563860617) (lf 819754099167117364) (lf 14563860617) (lf 14563860617)) (node (lf 31339772813353) (lf 837765192095219756) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956382669815962) (lf 1004410481391730744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 91270471270436) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 136352529055828) (lf 1826971) (lf 1826971)) (node (lf 106115557187741) (lf 963865983540953134) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241477) (lf 630578715964833800) (lf 15638241477) (lf 15638241477)) (node (lf 3211577) (lf 101166210285606) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 9002956965054864048184) (lf 10134560903)) (node (lf 129205167055019) (lf 1080949679992438812) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221707) (lf 122604673466376) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105585) (lf 972854491231715340) (lf 2105585) (lf 2105585))) (node (node (lf 11745222791) (lf 131954482479144) (lf 9003002015344788996178) (lf 11745222791)) (node (lf 33538930286629) (lf 927840484519739432) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587207) (lf 1004403882979688484) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775325369) (lf 1098969576328445972) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537361555) (lf 107214598209590) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184567) (lf 1080963973643681836) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556749) (lf 1004418178241675324) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056833) (lf 7969795170742057713700) (lf 1056833) (lf 1056833))) (node (node (lf 12953329821) (lf 7084252365015470014480) (lf 12953329821) (lf 12953329821)) (node (lf 1564855) (lf 864790092823658548) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 1098953083653881864) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 9002893904764476096550) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 837759150552727568) (lf 8117540273311982485564) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 819740899725983772) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 1004418174752014344) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528306159701) (lf 6567806579146423091212) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 720655664502898824) (lf 107215269134380) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916265447589) (lf 102260219002920) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 12819152934) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 1044938474622779412) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51131384569869) (lf 102265521143866) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 105561438289964) (lf 138001394393243) (lf 138001394393243)) (node (lf 193522637144096) (lf 1099000917779185732) (lf 193522637144096) (lf 193522637144096)) (node (lf 3178773) (lf 9002857874867945439268) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414894044227608610) (lf 79170474704912) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 614467) (lf 7600923349557583544374) (lf 614467) (lf 614467)) (node (lf 136355080093924) (lf 6789149491433807593480) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408215) (lf 103365502009386) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 107764085456946) (lf 1335435)) (node (lf 127005338427527) (lf 918813494458548240) (lf 127005338427527) (lf 127005338427527)) (node (lf 963883583311200390) (lf 9150503900445091135552) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15705342156) (lf 7231970428395444469768) (lf 15705342156) (lf 15705342156))) (node (node (lf 81000834017446539126980612) (lf 107212853379100) (lf 8117540277710028996676) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 981870486714220572) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1044940126306500620) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7969885229540465754124) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 95668451049518) (lf 5838659603) (lf 5838659603)) (node (lf 101717107859607) (lf 131948912214056) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 12819251250) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 1044950569250865172) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 112163273277516) (lf 221199) (lf 221199)) (node (lf 68723570860061) (lf 6862999539014284247086) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1004421478253002834) (lf 1990819) (lf 1990819)) (node (lf 3506477) (lf 6567806593440074252326) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 8560172056890246201400) (lf 9463472261)) (node (lf 10920940896786378424328) (lf 1116978477548240924) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1663051) (lf 1117010363385823316) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 120955406614536) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 102265520603176) (lf 134153975529546) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 136347495268392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 1826836) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 846766893925957652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14564139169) (lf 918841538447507508) (lf 14564139169) (lf 14564139169)) (node (lf 66524279136297) (lf 819754091852234796) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369947) (lf 14966784056) (lf 8389369947) (lf 8389369947)) (node (lf 1958111) (lf 8560036937906308562980) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 1117010368419266646) (lf 1564815) (lf 1564815)) (node (lf 105565801365684) (lf 95665833803822) (lf 105565801365684) (lf 105565801365684)) (node (lf 1876133) (lf 7231754255613330292744) (lf 1876133) (lf 1876133)) (node (lf 3391803) (lf 9002839861568947552294) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 107764756545596) (lf 13355835527)) (node (lf 1053944578863022218) (lf 783712102706954268) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8043708269824413548682) (lf 1004400582565707784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7718199347) (lf 90169349013516) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 95668450738220) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 1080962874132037672) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415315) (lf 1004410480049553444) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 972875381952888852) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627475) (lf 1116992774085738550) (lf 12550627475) (lf 12550627475)) (node (lf 16711622837) (lf 918836583665713196) (lf 16711622837) (lf 16711622837)) (node (lf 121510733389981) (lf 1004411581708681284) (lf 121510733389981) (lf 121510733389981)) (node (lf 141303889133760) (lf 7231952429390097743908) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 319523) (lf 702640715028725776) (lf 319523) (lf 319523)) (node (lf 11806492703664705601592) (lf 9150512901047276126260) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 6789140484234552836104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424585) (lf 127554489745446) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597722763) (lf 107212048072720) (lf 9003002003250161090620) (lf 9597722763)) (node (lf 16040452267) (lf 837755298235498524) (lf 16040452267) (lf 16040452267)) (node (lf 14832738501) (lf 1099000913752653832) (lf 14832738501) (lf 14832738501)) (node (lf 66528306045013) (lf 7969759128750899150860) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570207763) (lf 117658683621420) (lf 5570207763) (lf 5570207763)) (node (lf 846777897163571364) (lf 927847081589604392) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8120901719) (lf 1099000915765919782) (lf 8120901719) (lf 8120901719)) (node (lf 8255135803) (lf 945863679390810132) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 927848738507571264) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260044443) (lf 112158508154924) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 1004423676470984774) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 8560172045895129923620) (lf 3391773) (lf 3391773))) (node (node (lf 125356406513826) (lf 783705505637187600) (lf 125356406513826) (lf 125356406513826)) (node (lf 1663171) (lf 918834385179476022) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 91268592222216) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 107763548586026) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 8560262121186212380714) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 7084369458605781860368) (lf 30239724216359) (lf 30239724216359)) (node (lf 125358017388738) (lf 100063880314934) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040943819) (lf 7453250292487068925960) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 89620666974236) (lf 111063828348996) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 9150449837458353291292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 860290892316508172) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434528969722038816768052) (lf 101164465455116) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013756563) (lf 136352529055788) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520925860) (lf 1116998268757737512) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16644776150) (lf 945860936517435434) (lf 16644776150) (lf 16644776150)) (node (lf 16846119099) (lf 945864778902454292) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 981891934036115520) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224227823600260169882) (lf 131948912214060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 1004421477716131914) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 115459727441956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3441009) (lf 134152364916786) (lf 1089541)) (node (lf 8486322024707295297670) (lf 85764860084252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047012421) (lf 1116998268757901376) (lf 7047012421) (lf 7047012421)) (node (lf 7449960527) (lf 7305793433487435923464) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321394720901) (lf 89620667662364) (lf 115462009143366) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 9150666010240467468316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 981902380672499858) (lf 105015306240020) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130791) (lf 120955675049996) (lf 16712130791) (lf 16712130791))) (node (node (lf 1761431) (lf 981891932828155950) (lf 1761431) (lf 1761431)) (node (lf 7010591510958326464662) (lf 1117012562409111592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1004421476105519154) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 1044956066809085972) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 1117005970372755534) (lf 1319063) (lf 1319063)) (node (lf 68723839311917) (lf 819750795330633774) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 1004423677678944344) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 8560054953404329705510) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 9002902921859335503928) (lf 13221798021)) (node (lf 32438747488267) (lf 837755296490553372) (lf 32438747488267) (lf 32438747488267)) (node (lf 99740291179273090748661770) (lf 131949717749844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723048) (lf 8560262102494514708488) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301985295) (lf 10939433000) (lf 134154915053656) (lf 5301985295)) (node (lf 64325255864371) (lf 864786790262095912) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972254741) (lf 120959097602068) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643491687329514818043960) (lf 1044925280483049492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 118759605059720) (lf 107214464319540) (lf 118759605059720) (lf 118759605059720)) (node (lf 11511308769138242404404) (lf 1080962874132037676) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 68725718605853) (lf 1098983324787834936) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056893) (lf 7969759141945038684196) (lf 1056893) (lf 1056893))) (node (node (lf 4362346525) (lf 119859854671962) (lf 4362346525) (lf 4362346525)) (node (lf 1564735) (lf 7084387492795500675124) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 738665108095533064) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 8560136018197622521894) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 89619861667856) (lf 8117459208518689669180) (lf 1122313)) (node (lf 33538124849165) (lf 810733700471226396) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688581) (lf 1004410478170505224) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880275) (lf 6567788564747913576460) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 100066497314860) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 918834384642424872) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1004421475165995044) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956054201) (lf 12348489748) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8043618171440365453450) (lf 927843788759089210) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 918839882200645676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 945863686705791044) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 8560118002699601379364) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 79170474672144) (lf 1400995) (lf 1400995)) (node (lf 12953559201) (lf 9150566944242804670516) (lf 12953559201) (lf 12953559201)) (node (lf 7584161833) (lf 90169080578056) (lf 7584161833) (lf 7584161833)) (node (lf 3359055) (lf 9003056034351061729318) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 8560118010396182773810) (lf 1335429)) (node (lf 30239724199943) (lf 837748703850086416) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 918836586887086138) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 7453286321284087955464) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 878297595318222876) (lf 120959433146436) (lf 7453250302387237781643)) (node (lf 16174817425) (lf 7896125283639350624284) (lf 16174817425) (lf 16174817425)) (node (lf 113813078204559) (lf 909832137485139980) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205941) (lf 7969840193544191967244) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801187861) (lf 878300895061114926) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 981896874993221672) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 860288695843356722) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329235005) (lf 14093533204) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939724) (lf 105564056027200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738222026781) (lf 1117010363385823276) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 14497079384) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 134151425392676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 7748479288848530505784) (lf 4630585349)) (node (lf 31338833174537) (lf 837755296490520604) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047012361) (lf 963882476215369804) (lf 7047012361) (lf 7047012361)) (node (lf 16175194343) (lf 9002893888271801679880) (lf 16175194343) (lf 16175194343))) (node (node (lf 702640716170477700) (lf 13086588968) (lf 134153707094086) (lf 702640716170477700)) (node (lf 133602945179827) (lf 100059182366760) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610195) (lf 122608163454996) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880247) (lf 8117540246923703418892) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 1116999921649516590) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 136347764326440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 1099000916571226162) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 6567788577942053109796) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 119859854393428) (lf 1269911) (lf 1269911)) (node (lf 68723570810909) (lf 864786794288775214) (lf 68723570810909) (lf 68723570810909)) (node (lf 6778560549) (lf 1044956072647655516) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 6936804525309719674918) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 127555697705016) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 85767544471580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206509478091) (lf 1117012562677792858) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194345) (lf 738667307118788620) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892722831) (lf 119857706909736) (lf 8117540285406610391122) (lf 13892722831)) (node (lf 29140480991253) (lf 837768490630152232) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045589) (lf 1004393987374891044) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 11140382740) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959660571) (lf 878307492667850806) (lf 3959660571) (lf 3959660571)) (node (lf 12416639157) (lf 864791188308672556) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 1004411581171810364) (lf 8389369933) (lf 8389369933)) (node (lf 8658034753) (lf 6936777502612443775012) (lf 8658034753) (lf 8658034753))) (node (node (lf 532513) (lf 702640709391581200) (lf 532513) (lf 532513)) (node (lf 516143) (lf 7527136372163099492404) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 9126969352) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 7748515307749944885286) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9731907717) (lf 878297594512916496) (lf 127555966140476) (lf 9731907717)) (node (lf 1433647) (lf 6863008536317934354460) (lf 1433647) (lf 1433647)) (node (lf 1495245658989871116) (lf 12818907144) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16309182643) (lf 7969741114352389636108) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940489) (lf 102259078152236) (lf 9731940489) (lf 9731940489)) (node (lf 103915996995749) (lf 100063880069160) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571222) (lf 1004403883113906214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 1098979471933243412) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537050976269) (lf 981886984287633466) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393267) (lf 981890277923356716) (lf 138001394393267) (lf 138001394393267)) (node (lf 193520221224992) (lf 990899682979577924) (lf 193520221224992) (lf 193520221224992)) (node (lf 3457297) (lf 7969840206738331500580) (lf 3457297) (lf 3457297))) (node (node (lf 24741763391493) (lf 810727101253910544) (lf 24741763391493) (lf 24741763391493)) (node (lf 9445602264933595545760) (lf 1116991671956865076) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803301) (lf 8560027915313891016712) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162451) (lf 101166478721066) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 8117414167024857743410) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 8043645186436697161744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151111) (lf 1116994970223018042) (lf 118211393151111) (lf 118211393151111)) (node (lf 16108044516) (lf 8117396129536604045320) (lf 16108044516) (lf 16108044516))) (node (node (lf 42334217707533) (lf 878307490923020316) (lf 8117513256112264724548) (lf 42334217707533)) (node (lf 131954281660560) (lf 918820094212669468) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998050958) (lf 972882532268441612) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1117027414004498612) (lf 107761535320076) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83418980840616371454885892) (lf 864786796906020910) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 113255335444520) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191309338) (lf 1004410480989077554) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020102025499227422780) (lf 16375513108) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270359) (lf 963882483530252364) (lf 270359) (lf 270359)) (node (lf 68723570860085) (lf 1117024657037197356) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 15571083368) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 9002983975657512042532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3342709) (lf 107764488110136) (lf 2483200005)) (node (lf 57728185999397) (lf 85767544438812) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047159817) (lf 981896877275037772) (lf 7047159817) (lf 7047159817)) (node (lf 16040943791) (lf 8117477194329896861704) (lf 16040943791) (lf 16040943791))) (node (node (lf 918820095354028164) (lf 107214463729704) (lf 115462277578826) (lf 918820095354028164)) (node (lf 8929061901273753084066) (lf 113254932512808) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51132995624981) (lf 122608834625556) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 747687700647411732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14564139159) (lf 878301994975412276) (lf 14564139159) (lf 14564139159)) (node (lf 66524279136309) (lf 864786790262095916) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 1004411580903374904) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 7748380198661611896868) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 13087244372) (lf 1237135) (lf 1237135)) (node (lf 103916399665309) (lf 981880382318870574) (lf 103916399665309) (lf 103916399665309)) (node (lf 15638241445) (lf 6051162634893771505672) (lf 15638241445) (lf 15638241445)) (node (lf 3277113) (lf 7969822193439333613606) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 8560262128882793775160) (lf 11208302727)) (node (lf 837765199679471754) (lf 1116978477548273692) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129207314800843) (lf 1004392885984198664) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 6125057699778824273932) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 136350381572136) (lf 9003056058540317540434) (lf 13892706439)) (node (lf 33538930286613) (lf 98961684070440) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713788950) (lf 860290893927120932) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956283625) (lf 846774590507466772) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 963877534855512118) (lf 10537361547) (lf 10537361547)) (node (lf 16711622839) (lf 1116992771199516716) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 1044940129527726140) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018097) (lf 8560090981101837107236) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319057) (lf 7526974222785304559632) (lf 1319057) (lf 1319057)) (node (lf 1564847) (lf 9150503893848021368884) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 6125057697579801018376) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 8560181054193896308774) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033271307) (lf 864780748316999696) (lf 8560262131081817030716) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 9150404801462079504412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832738507) (lf 1004421473286946824) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867109) (lf 6789167508031340363788) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1204243) (lf 113260637044780) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 1080966172666970152) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401685) (lf 14966636582) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 1098981670956531732) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 107214866972730) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 112155823800364) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 14966898758) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 7305793448880598712356) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 1080943082922672144) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 864791189650931766) (lf 680003) (lf 680003)) (node (lf 136355549880550) (lf 6936723444023752441864) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424599) (lf 7969840210036866383914) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3342697) (lf 9002893911361545863218) (lf 1597579)) (node (lf 819750800901554310) (lf 1080943082922999824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035941177349128326) (lf 918839885421969472) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16107995340) (lf 103363220307976) (lf 16107995340) (lf 16107995340))) (node (node (lf 81000834017453136196747268) (lf 981874339434151964) (lf 9002983993249698086980) (lf 81000834017453136196747268)) (node (lf 32439284441139) (lf 1080949679992766492) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 1098983321835044876) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 8560181039900245147660) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 95663149309998) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 136347495596072) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 14966734898) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 1098993765584617492) (lf 1056879) (lf 1056879))) (node (node (lf 188431) (lf 113262784577614) (lf 188431) (lf 188431)) (node (lf 35738221977645) (lf 7084360467899201519662) (lf 35738221977645) (lf 35738221977645)) (node (lf 1597603) (lf 990907379560972370) (lf 1597603) (lf 1597603)) (node (lf 3522861) (lf 6789167522324991524902) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 9002893914660080746552) (lf 11074084997)) (node (lf 1400875) (lf 85770228793372) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 1080983764853276756) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855513644349823500462) (lf 127552476479496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 107214866432040) (lf 120960372670546) (lf 5301739535)) (node (lf 1482805) (lf 8321859624) (lf 1482805) (lf 1482805)) (node (lf 51133264076869) (lf 115461539381268) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528305946681) (lf 882795691481792532) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14564139145) (lf 107214463991860) (lf 14564139145) (lf 14564139145)) (node (lf 35737953542185) (lf 837768490630152236) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241869853) (lf 972882535221231672) (lf 6241869853) (lf 6241869853)) (node (lf 1958079) (lf 9002758795676143108132) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 117660831416406) (lf 1826959) (lf 1826959)) (node (lf 864795044787683484) (lf 6863008549512073887796) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16443547845) (lf 7305541231908302716936) (lf 16443547845) (lf 16443547845)) (node (lf 3473723) (lf 7231970444888118886438) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 95668450910254) (lf 8117450201319434911804) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 6715425576528734748700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 1004403881100640264) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577896691) (lf 7969732107153134878732) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224988445433233416) (lf 95662008287276) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 1116991671687872552) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 1004411579561197604) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238713) (lf 1044932977064558612) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111123) (lf 100066497888310) (lf 14698111123) (lf 14698111123)) (node (lf 16711688377) (lf 102260219002924) (lf 16711688377) (lf 16711688377)) (node (lf 14832845004) (lf 909834889686761540) (lf 14832845004) (lf 14832845004)) (node (lf 3162371) (lf 7305739405685070168100) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 79167790317584) (lf 352291) (lf 352291)) (node (lf 96718788228421268288241696) (lf 981883680853753908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 6936714436824497684488) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 8560235097389424853030) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10403029131) (lf 981891930814890000) (lf 9003056046445689634876) (lf 10403029131)) (node (lf 11745419407) (lf 9150422815860589019164) (lf 11745419407) (lf 11745419407)) (node (lf 13758931085) (lf 105012755857420) (lf 13758931085) (lf 13758931085)) (node (lf 66528305913909) (lf 8117333081340843999244) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570256915) (lf 117660831105068) (lf 5570256915) (lf 5570256915)) (node (lf 9002857885867424759972) (lf 105558753935400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729173) (lf 860290894329774122) (lf 729173) (lf 729173)) (node (lf 16846315739) (lf 972885277557686292) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730843) (lf 105564055699520) (lf 121508719730843) (lf 121508719730843)) (node (lf 7010609527555859234970) (lf 113255335444524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 1044943978019749958) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 9002893903664964468772) (lf 3490077) (lf 3490077))) (node (node (lf 125355399856260) (lf 7527082309176361648144) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728707) (lf 9150503894947532996662) (lf 1728707) (lf 1728707)) (node (lf 1958123) (lf 7969741112153366380552) (lf 1958123) (lf 1958123)) (node (lf 3391835) (lf 120957688315946) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p31033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96a12cc1e704b114b62b3852c880f0fe4203446387fa118a22ec3fd08b9116e1fe845a892b15ac24a44938ad6124a24cc56b09310ca61ea8328865b0f54196432f87aa0cba252c3ff09490e1e1e9838687030f4c1c0437f87a60dfa112c1e5044908860f28220844f0794113425d83ce097215ac1e905690ae60f482b8895b0ffc25644a787fe129a10fc1e5043d10861fd842089e715a427944f18ad213c2277c56909dd0cae1ea832a857b07a415e42b783d20ada15dc1e90575097e0f3825e88470fec211441f87f6107a20dc3fb083510761fd841c88bf0ff422f446187fa1182255c3ff095513ae2b484ea89db15a427643ef87a20fba86fc63121bd14d62b385348a63159c298452f8ace14ba299c5670a65393e1fe8e4ea39b0fec8e651c586ae47128d0c5bd226946561ff9194a2ff079c8bf459f8b3e46828b8c1e322e1443e2b4910e832707a40c9511d87aa44728ebc54b17c51e163c281a28ef320143bc81149fc3049c7f081428ff720443fd50fda1fa0a9a8eac1590311080610f82210012160c1004fd59da23f528e9c27b010a096a8e8d16d1069473e2ec85d10dd920762dd881ca39b018c2ed8422a39703540688024a39300442c481fea38f164400c8222a38b0f5435581250655470e3aa85709f9f3f3c84ac4af0992131477e4fcf9f9e12f425c8efe9f9f3c64268909489530ffc2544ed1a3863b442688fcea38712f425c8ecca3830e942a6918ea37f078c01f91970b0607fa8dec1e30ba243bc0048224a377053c0bb51b9897a425a8dbc4d1097a42628dac163019207023fac74d2362127c3fe87ff10ae213440387f522ca065c26b51b38b6217d23c0c7d30f01463e0e7918ea363054c37e91af893e14528d6c1d70281102e020840aa35715a428351a98ba217d28d3c62f0c5a1682193c3d5024a0c9a8d2c80b107b20fc41e51a3839215342b84dd39c4637140b78dd2a0e709e412c4e4b8b86392a5b1cf29214612ec86a44a98cde12a253fcb63150e29fc1c68a569fc315a487091970d6213c27eaced51fc212ec7ea50639dee41cc25d90628953042c254518f8eaa15c489c876496c7463c5b9838f16c546862c8801904490e0e1e98382a33f06940d78140a33b06b40dd8140a33707440d7818ca333464c8cbc057044946562b385690949464e2ec85d50e810a9e0f082a6a32307440a0518f87320e94605518d87fe12a28c5c5bd03fd1d9e4028766a313075c0a45187824a0cb28c2c1e50ba208828c1c0bd04ed0e161e98384a30305640c7517f8c1e023412e517d8e8619ec38a463b8c7618dc2d0424f83be01d4127517b8e621c9c3795179824e13ba8bbc3d30cc219941c35175834a06bc0a1517383be01e4127420383c6080a3ecc8050fb145c62e18047040145be8848114a2db20143bc41fb808607ea101c043040545ae2dc86928ef71f143bd4e4b808e07fa721ce431c9612e471651698b1a163c38450e18bb643828b3c10f02ed087639a8733043a0a1a8b2c5010ae1458e312869aa2c318941e780bd04e90f863a383c9039e0e9c1f0515f8c4a19128aec74907bd456e3a88572a2b31e5c3c451578f521dd28aac3fb0ad615a421146e58da61b943a0515389920452126c07904991ea642287a8a2a3075c0a5c0cf01e9051e0a381a70295453e08584ac86270f341895131879244c28a6c08308b91e8642b87a0a29706ac0de80f4a29320243bec84d0ef9451e0ec90f3824e052205cd0f30fcd02d605a800b0171088e0f28222a28b020c22f50e183ca43828a1c19d01c1125e2b580d9092d45060418460a27f180c30c513d839e44c489dc57322731f3c407c811101d44de2db9135808607fa899c3cd067244c60e783e2a25f04940ec8353029144b637e815306cd44ae1e987050c5a1d02894c56707a61c1c3a041938cde042c15c4191832206940c9512785a6134407d81168deb16a40fb46f18dea1ca43785125807a03bc059512383a20512890c3710381447e0c080ed015d447635a81310655446e009800b00e1446600f800b0815445e2d5803909a2101288ac66d0e0e0aea889c4bd01fa045a888c5ad05ce07e2887c6b5026213ba886c1c9034615c43c18857100d442e08b91098f1a1dde4108776a20f16dc0fe5105810202ba881c6d10dc61d02880c3fd0c1e023422f50ff810209e412d50fd8f52211441844978c7a125a87dc56b0c7a126a204c3f9081143e6092834f028143de2b58496a1eb1c94323885521e7215c41147e3908a1f8a206c3f908191e5e4228796a1e3049c0e0481d88fa10323b0c761103943be2db81fea1db0fe420550eb83c607ea0ffc1e303fd1e4e4228792a1d3078c10150e781ca1dbe406861f90561dba30dc61f0b0a186a094c12d02520092872c12302420092871c0bd01c511be04b846ea1c3018c11250df8ace113424b41a18342067437d83690e2e43763dd885710911d961e483e08d3720343b288290c891a5634d85870d294046808834106660cfc5765011a0222fe419a8b06a0230cdc1a18ae49c9f055c0ad846085830b0472790dd1eea0b0c80d42c1a0220b6416082d51eb1437616382dd1e9d393e7279011a0220b341718f4ca0233da416490109c9f3d6c80582d1206936d602d805f038100a686e8db5005200b47274db5a1ba371c0198db4a1bb00ac01880371b6d) (ReplayFast.packedGroup 6 0x1dfc3e744798122281429b847922b6125c4068bdd0c3e2f9e05f80e097af28140e2922d0f9e1dfc3b883a924c603848a18ba3017e15642a38bdd17ae486c5f3527d8c4602fc417527b824e13ca93bc14f24ed49e60aa8157004949de1ce925ca4eb145425787108ee7179c03486430ee60392411c8230c8947862f3806923c149ce0e680bd01c2187c40685730e8e2fba938c75122c6475c8ad526f8d5a1d02936c43f091718ac24546698cd21d02935c62b04e946060ea9180a43f0e9c90f52698ec21e2a933c7cf101e15d28b2c2690a6e14f48b2818ea4cb02f4312882ea45b0ea49165263817a0382930c5530e8e15ca92fc14f24bb1bec1b4525b8c0a096292cc5bf21d943c62b490f0a4af1d248ae47df8fbe203292ac24106d1494e3fb84d8a40f073c90351f9a3f21912928c0450811493e3c887daa49b1dbc2ba524b8f421db2924c1b70281491e063848ca48b154c90452438e0e14d2904c1c90126456c904880d033a187c070524189f2104491fc6a3023e136291cc125065548163119204a46b02f490cc765241e0382159c70102ba0acc1c351fb82ca14ca8fbc78110a53e8e0a986fd06d109a61348bef23ae0e248fb4bcb835206dc0a1426997de486456f838904d247ec1da8b4917961bec1f2828f051628145d181cd048248d45eb92391fde08dc11a8229200238247d1923d8ba248ea8fdcbef243229ac14791fb140948ee02b8222a473184412c5237836e051291ac7470a9e47d28fdc1cd0e8e0e242a98573101220343be861f23f6450e8a18178a2bb1d948ae87c8a467174411152318b76101a917d20f0ec948b63a48764a457056c299522980d2038a913c5db084148960c59223836203d2910c6f90a2d48260e49208a4330e245f7921917a6073c90fd1d7240d4876228808ea4332fac5f7921907120ed45a48bcb23e62e8c1448a0523ae484290dc44d092d48463a2921122b547ce37d884d0c4a090441187a10f7647cc13a41a18df61c5c0d088490f4209d290ccbeb17de1d141c48a6b0aa607249088572a42f113490ac1650e0e14ca324c8290c87192438f8642a4232024406882110524842909c7530ec9484638b87230c89483e3b887cea41b1d543b2520b807e43a2904d15b229205e2903c75522761d92902c0bf0915480e06790dea40316cc2fa51ff810602da8fec28f17d547ee0498b48a30f00fc8c3426997de475c13451f9a3d615d2134c38904d247de5e9918f17c713fc5f151e78df21c5a134d1e717de0e241da8b4917961bec3a38269140a07348fad15f0ae547ce0ce8368a3e344f403851ef8b7a07f28f3cbef14d6479c8f783c4a35f054437c91aea3df29ac5f78adf0e8e07248f78a0500d215cc5a4880d0126187c07251ef8e8e0a3c1448beb174621348f6c57323d7203c41651e987ca0f128f3c55717c547962e89196a3c7173c2fa51e181c61dcc32351df8df214528eec4691ef1476e4108808a36b456c3b780e2a33302ac0c551878b6e43a28c1c787100d45960ad8be6a2bf20248aec8210e2d454e042808d21ed439e0e6809721ce15ca89ec05300aa07023cfc0070ed109a614782690e8a2faa134c6fb05122e8c12082690e2e1e7c4295133a1ce456a417c0e10c8a1dce3b9882ea24f18c424c511f817e038a888c03f21d543fe3a385530ae141ce11f83689fc3042c33782ba90bb07947f047f58d3e1fd242dc3d5230d21660f2919890af00ac8a948558e9a4592426c74522bd212e1e4913c908f159c8da484583ca41ca41fc3cf230520ce1e4915c849b17f4126482b806e444237ac1db0de920463aa9132900b00f488f48018072449a3e9c1e721fd0a960f082a483e7076c0f943e387920f8a13ac3cf04e9092e0ef824a84a3077c128444b87ea112a18ac3cd062908660ee8218842b077410a421783ba085a13bc3cf04ed09ce1e78272888f0fd422341f783b607da0fac1db03e907e60ed81f88553078415443df87920f7a1eec3c907b90f6e1e483da880b0fcc20244a187ee12823e8c7d30fa11f0e3e987c28f4f1f4c3d3479f8fa61e7a3cac7d30f291dce3e987728eff20443bf47ed90221fb23f0c81110011dc640887708f8b20443f047918f8a1e423d6c7c50f59001e402800690072014401476b900a1daa3f8c8050fe101ee415807a905320ac41447eb90561faa3efc82b0fbd1e9641587a48fef20fc3fb47dd907e1f72410c84d10951ffe42687fe8fcb21343f247bd909a1ef23cdc84d0f351e1e42b87868ec7215c3b147fd90ae1ff23f9c8570fe51f9e42b87e68f77215c3dd47af90ae1eba40cc82110651ede41087b68f6b211c3da4581908a16023afc8450ebd1fbe42287ee8e4b2174392481790b21c9240ac85b0e491e1e42a87248b0320542c04783903216023b4c8170b01068e3c381a28ec71e0c0d1407b8ed201ea003c763000d1d7e3af800686cf0f2c1b3436987960da2222c3f5088911261fa844889470fdc25151d383ce474a40ec3f91039470e0e791c288170fe4205519783ca465a8bcc56922f107ee0f181faa2b707348ad51318eaa44c28b9c5fd22e5087606a821ca29b0ff48a6514f8cde453a8a0c3fd2281445e1f99116a22b07a488a512d879644b2883c1e3220d45161fe9144a3b316d4876428787ae0a1a0fec1e303f9126e2b5849a84af079c12b425b83ce)) (q (ReplayFast.packedGroup 6 0x4c9c9a686f50f1e45b463784d126de362a637cc9118de4c346824c6f807631a411686f5264e362c3c787d922da31a42e483d307aa03f425d8117080a10d40b484651b120af4006801b016203bc6374d898cae19946c4534d87a60f5415f82e7056e19946cc4d8987e631a40ee87890f1e1fbc2c087d9094617f420285091b1211949a6518588f64d326bfc50b089131a69b38c6908fe4dda67acc8b04c6340a634d18519ea36ac63480671afe4dd2634d18519ea36ac634935719e946168c28d94a6ef33d4971914b26954dd6632842f1ab54dce00490ec9aff461467a8dab086a10a46bf53718cc646329b7c0fd0229368607e83d307aa4c9c15e86651b414d5603a80771a064d546af536d85ba07da9b5c00903fd4da69b485a90b4e336a9b4cd710b5e33a29b3ccf507aa0f5c11093658b06163430e53638b06163c34853618b721a442ca8614a6bf160c2c68618980b0ce460251458c0645129aec5b90d214d6e3708694a4d349a42f5535987a60f541eb821f002a0af42c78220a62b0f4c1ea8d73262a3452634c427086a31a204ec07501394d5e9718c6498d34b8c634535587a60f5c307808d04bd46168c28cf4a6a7002420644478bfa111a9a8c75f0f1207da99cc5a505a64ce2985c0fb059e4c2a99cc65b26714d3e003878e9b570f541eb8da98bb6018c1134d479a8e4d3c6d586bd1b514d3e36086bf1b65351e69f8d450d76351a8c2c3d507ae46129a6c60322814d2e1eb83d105214d2626d934780b210829a2c0790bfa11229a1c18707814d0632985f6a67f061c99ec3d307a20f0299dc5190abd4ce635d84c90d0d4cde0b483c0a66b0e745ad533388fe1032998c1b903560502997c6dd265b198c348532b806e0452994c5b5080d4c9e1e983d5264b042c33782bca6470104206532187ae0f4498fc65305254c762e081fea61b0f4c1eb930ca6370ce4513531987a60f5c92d5317822a474434353158cca0ada989c38f179929865318a61072229b2988c3d307a20ef2987c6bb04d14c360408256a617045488486f4a61316ec23e8406a60f00dc982c115260744240fb530189b64bfe2e78420a5fb197408084a0a5f716fc20552f990321e323bcc2a70ef21eaa97bc3d307aa0adc15a858725eb003487452f389ea050a978c6630d314bbe32d8686a5db2b5c19c8bd0a5d716d420552e989fe2b5a973c76f25854b9601f85c121d14b8e1ea83d725c3015c10f52df87961bec3c352dd83964862334c66d0cd14b6e37d8716a5b33b9c82882e71ec14b5e01b81f28d871a7c27e86c2a5ab178c32152d38ebe1fe63ba81148917031c24547f3824e050a0c7c0ab03a6063a3f5c0bf0ff21fcc3f58807091a1c7c96152d182ca1c1c29852538e8e494a967c0c901960092966c15702aa4b2e037806d0049483e90783e2a593053c37d8366a58f1d1c29e8572a58b14ec21f90b897cf07345f352c3839a15d2960c6a3023e0c5292fc3b10482497a95fc55302f14af63388304a577154c59052b9a3b61c6a95bc129004a0ab419552b58392154c8fa4e5582e605d472a4c4d989a2e5429f8a58989b14f42a98a529897140c27c8c4b0a7a3132959c13109e54ac637c91f4a55f1a7c36252ad821204140e045518a9e154429d8aa4a557153c2a8854915454aa61ac8140a54f05641db8188a54b0f4c0ac81c0a54705641c24c4f8df6313a229c15b08a614ca5d1c25b0c6a2e8a950c63d01b2126290ec15701a6487294fc38d04823e8a94ec369253a1d92906c1cf04820e3437e8153241a0da494ec7bd0f914a6e04092998c0a096a94bc1cf2419459e0a8854522cd2b7e8eb816515be0e12411c1b123a60e122fcc787104517de2fb85830bf14a4e04a9292a52b02fc949c1c525014a463b780e0a51f1d440e6927ca51b00f40575289a512057c15a528983264a2415b528b8c1a0972944c66d0a614a1e398911506554a163f5880ca5070a7c896527f826213c2939c12709e149c62a59210a4a715c490fd1db0e29068612081a0a3eb1d1c8fa51fd87fe0ff429751fb82b206328ebc45502c614ca8b2c681021e3ca23f4d2530fd144ce0af81c097df04940a0806701c52fae8fb81788f33001c3cc4be3808a20725e9d1db0ae1102602084089747183c87b4b498bae1082535c77d02f1213624080b484d32fbc1348bd31692073c90f426984d20a3c535884d0156186a426cbef04d229ac0e9828f17d60a245d1884d105a203c3a2916517c615b25ebc12502892f162e081fc95bf096c12b860f23f529ae5f78a6b039229ac9308269101a204c41487d1245a2f4c1448ba3109a47f2502c1d1031909a65a48bef04d22f4c50281cb243d1926201847088f338fc6f3822d1bf909a6134809117de281423c8beb05162e8c8eb927288f32fbc3a38a0504d2024456f81fb08f2475c0e686490ae511e650281cd17de49c45d1864108f2186a134cbef17ae07545a48a0504d207343a391650ae6201c40487a1104244cc5f5875b05160fbc5d18adf017a49cc1a98bc5040e20fc139872304ca1c5a899c747140a07345eb81d522ca15cc40688290c86179c56f4bd797ae2fba324d1331f16203411c864897af2d245028a6b012607145eb8bd324fe2fac1458ba3017a4a06070861f101a498293fcb49140a49161d89244a2871dbc93147ff8ffe20225eec76502f2) (ReplayFast.packedGroup 6 0x8343cf416b81f60b3c10a825f054a321417b816b193d0a96634830b0421097e63483d307aa0f5c5e18bc904be2e8210ac0fb059e16bc01d84bb099a131c2688c951936325c64f8663042a3214123c2f726b50856634830b045207dc3c487930f521f8c15382a50afe15f410a8219048e012c0288c8d09b6107425284850a1214642258c8e80f70f4c1e8807b07e6329c26693431a510fce03d83f30f0629bc26684cb096612fc6648ccb197e297c6614a6f80f60fcc3c18a6f0976131c268933f1b6236bc6cf8da514bf16cc99747838f06297c537d33f198d297e63485c9045a16bc01d81bd07aa0f5c1e884cb096612fc6658cbf1986198c52f8cab06160b0c0fb87890f261ea410a82191922000c025805118a60a9465a80ef0482136c20e8297094a437c2018b5094bf0bdc3ccc6e122d51e0e634822d0b5e00ec16780fb03ee1e3c8b6933d02d20442220c1c717b90fce98683d307a2329426693431a1501ee986807b1a0905b61e983d1266e1e3a03dcd1d007631a465d807b045a4c2a03dc07b197605b40b593211b6505ae07d85af00760fcc63481dd07a60f5c32d816b105607dc108820b041a081c5d48243048a1e7a12fc24704bd05b616882cf199501ee1e983d100f605b46538441057e0ef2220cc6907a60f5c108830b19560bdc5e48ba1061f09045a2416d80f216bc01d8c6907a60f5c1e8816d059e03ec108830b04be2e8417b83c102d2061c08b8d430eee119c3eb840484bf16bc01d83f303ba081c107935084230f4c1ea83d717e22e9c1208b5282db16bc01d8c6907a60f441de83c1057e0bdc0c38d0f1a5208a42338d2d03ed01ee1878d1b19720b3c07d85af007631a41e983d1077a0f0417b816900f634e20b5c0fb22dd01ee08b8229260501ce6a98ce100d606ac0d9807b1916320c63f8189007616bc16480fb02da07e43c4878f0f221ea48b6821105fa0c1403982a90cae4d7437086df192e10c464e407381f601cc08b84bb098e32540b58c9680e70d9464080fb07e60f541eb83d1073a0e3c5fd8baf054631a40ee83d307ae01ca108c0fb07e6297c220825f06ca0844640425f98d20f4c9b7421198d207741e983d707a20a8c1c78b9f00e7084410787830ebe17ec039825e888303ec088416d84c2030698c8c8080f73384035807b018201ac68a82c918d20f4c1ea83d7261a29bc68140c19962345418280fb006e31a40ee83d307aa0f5c9868d0304c20d9418788ef169a2cd46af820f00f21e648b9407b807616bc5df82bf05fa0c14060878f0fb201ec653816d0976131c690816b1a4905b6202846502da0f1e2dc92f682db1b8436f8d25086234aa03dc03b0b5e0afc06087890f2e01ec0b683c704c24dd21e3d37506ca45cc65c830f8b7211ec125c6030c3905b601d85af057e03043c487a90f2e03ec0b6826106ca0a94154857f049631a410383d3156105b698684c70976341c684816b8b72198c3708690818331a41eb83d1018101ee15f85af007631a41eb83d126fa4dec03d80c183ee08b463d829080f703ec15f83f318d207741e383d507ae0f443c4878f22da1f6408b840502da05ac9bc838f17ee2eac18782a30422083c2c0875f0882030403d81a2a6f331a41e983d507ae4de29bdcc6907a60f541eb937aa6fb31a41e983d507ae4c34652937b86ca4de65f88ba9040e2bd2696c78f0fb210125dfc3d3177e34b465382c917920d949ba4d2d87a60f441708bc917a20e345a24bbf977e34b2978c6e106c134b665384d11a5a12ec9788d209a1b16e434c4bbf977e4dd425d84d11a194dde1c88b409a1b4c346868d0725e316e49785375a61a32925dfc2c918d20f4c1ea83d714dd2e763e8884294df0d945ce8a6f177d4dbe1eb8b9d14df081c56747ad85521eb43c14a2f94de081c517536787522d9299bd16d266e045a9a5c585264f16543484a5f87a60f541e88bbf17820e3c52f52f79b121a423bcc0fb00721de253fc7d9222d1dee3ed877b022901ae0358a7f19c14b5e3af877494ff474453f91a1193d47461e983d50cca0bcc15b4a7fa34229fc6428da185d64bda53fc3d307a229fc17783bc94ff06ac0d98c8703120cc433883d30e5e1cec1e89321193a1bb435e8a7e8b471a1c8e8811680d74c9c14e8c6903d601ac2d193690b5e16b46458d67262a35cc15f82ed05e219949868d331a9632c46818229006e368413092d70f1e45b408a84b126f635aa035c06b2695362e0068c73803602ca637c01301651d9e2c785870be901ae65d8c6918de08a406e936700764c9c16d81f70f1e45b43b3806b1b164dbc9ba84bb01de31ca9bacda118d200ec11482db2609368607b8da0a6df4c9c26880ef26de31ca6c5cc69007608a416d81f70f1e45b49938c9501fa12ec08a4c6fa6ce31bc9bb803b264e32ec69d937526f2362a9bad3751b314dee36e8690a6f30b9c9bc81f6a6ef31ec9908c9ca6eb0f4c1ea866505da0ada63dcc6904560f5c1e880ef0526194c63d5367a64e0a746348c8b1ace32c401b936726964ddc9bc81f704564dd29bcc4bd01fa45ba9bbc0dd053a4d9c01b8c69262a35cc1768d33045207dc3c7876700d64dd60778c6480d701340355367857e4d5e1739314a69b0f5c1e88653052d36262c385950c39358e35e868698df31bc65d4c91837206ac033814098df358c01d8c69045a))) (q (q (ReplayFast.packedGroup 6 0x171a913c5831b3f163430b4d7983f2353e3c7916d022112b62b4856701ee03f42568cf899e700fc0ff411581fa12c408a4ced897a1a1a651c4bb1add31ee3d481e10b020aa42fd8c7a8bc30be497245c7807a03bc03845778b8a17242e385e118b2367c65e85c90b8e178462c8577057e17146798ca325ee482c972858724320b7c1698cef19da1eaa651c2cf05b61eac6518cee9a33005415c4ced99e60c5c15c80150421178621b85e08f5715a42b58cec8bc3171c2e48cfb0bc210d491345e18aee0afc2e385c90bc233bc65e82db22e24bda2f0ccbd0b8a31ac2bb82bf0b8e17243d592190dc216fc34b86651a320b2c16785e08f5715dc2e382e505ce17866a792f68aef171c2e485e10f5633ec09f8c59197a171c2e4930f243217146358cf30bc215dc2be85690ace00ac98192f726f61e243c787a922da35e49bf8cf925f2129a9bfc0fd097a04526a7cd4f05ea45c2981d30326fd4df617c9170a6f708e40fb530f8b8e17243d58cfb0bc21b848d552f9802a08926bcc309062e346407d82a699874be40fb47ab8b8e17243d5921909ea4c3c2f085c5037606b40a1834f26f5328e02b82108f57171c2e487ab199233e23d5cca326fa35e43d585c90b8e10dc62c47ab8bc2171c2e4857d0b8a35fc679919700ae084418491711a324bdc08082a70f5645b49958cbc994735e42f085c70b9215dc2be85c505f20bb497b8ca3006e03f408a87750eee1ea43c681f7047231646bf8cf31a32330c8cb537d8862489a6bcc5c70b924df46bc9218a6fb132465e4d798b8e17246648cf9096232f2676cd19239a33b267cc5690ad633e48e68d788bc317848ce4d63846e07da2f0d37d1a52171c6bf8d7919464e0c9c080fd0b9233bc2bb81150eee45b43c688351ac648642f081f725ee1704179920a9ac715dc2be8d62a707171c2e484bb097a489c97d9218a7034e0401b92f6a70332f401c937f9c96489a9bec1bb0e720cac2e385c90b8a46749bdcd7f232e33ca635c5690ad6106a62cc5690ad631ac8e68c58a61f19c42e385c90e5a1ce42ef86eb261e33ea677c5690ad634dc8e68ceea6f308b411c8c58a5ef15a42b592f6a6eb020412d536f808a43b29b0c42b084e35b29a8c04326394d361328175013d4d0e3c08724a67f19fc623533d8cb21a1a2e1c5c308154cde08082a8a66735fc66f42178b9201341198216a65f4c0c6cb53218c0a0972981c435084e35dc6bf8c70a5ef17242e38ccf999e473466f52f18cca3432959c1cf0eaa0f8c89c91c2994715a42b585c90b8e328c8e68cb6a4d702fc0e6924da49a038a913c5690ad617242e3922399e247346ae4cfb8ad215ac67d91cd1af548662b4856b19fa47346c04c41988214f462451738b7643b28b7c6050c2d4576618853d1869453e2a68553188536ce1b2917280f716bc03d4db185f207f26d7c0450b764cca6d2d1a50d91367e02c91549aff15a42b58c9c953b02440d681b50ace05c40c5850b096e2a726b7c469080935ae23e8c9e9abf163c15c4d5b84de03741484d43880a493c03d4d398ace2a8c29f8c429a5b159c2b5808d0c1e118a22ec013015d03162b3856b08ba116c00585850819030e06180c50ebd34ae0fd818a840717041014d298ad2159c6634d2588da1012690c1cd017e486268ec6650d31346e063926a9a1f11dc6534d0b8392341c2b94d098ea2456c683d1eb0c8d332e32086169993198c8ca4cc787fe453a661c309054d32fe2de8cb985ea07f265ac03f231532ae17381f6994f159c2b58ca58c06116a64fc5670abd327602c841c8e371d1c38d4c9b9546325e29e8a9c992b1c1c0b2838499231d2437c915c991f018c9134c8d8a9619e442a8c85a34a1b12641c7570de5320607d865b05a604548ab82a898ff06949114c7b86c60972639c07708d635fa629c57f09452efe3028bbe97f7173c20f4bf18fe21eaa5eec2e304ce07e25dfc36b04b92ebe302861c973f181430c4b5184f24a62537c60308bd297e3078460923f09e4111479f827a04dc0e047838abe056c2b2444b8abe0c3e2b282a582b614d212fc2d11db5084618b822482db0c5c15c416b824e13b2060c6b5256501ee01d81f880e70f4c1e882f70779012e670806b07a60f44039807b1a2a322c6588037059e03ec0608d6b02d605b41088d7300961e240fb93690dba194c9a683c101564d82025cc69037a0f5c1e887930f520a9c2be86570cba08646b3804b009a01446328d5b007a03bc26d8297094a463420e90df18e508462d6865b03ee0a9c3d4878882db31a4114822b1a6604fc632416b99c205ac6b5806b1a2a31a41858d3319160f4c1e8816d1ae6133c12f416d87aa0f4417b92f082d701ac68a80fb059e322c6348211061634cc187806b1a2a31a46458211061634cc9868d0301f60b3c1e983d717422ea417b82a302d90306645930d1a0601ac68a8cb101f60b3c1eb816b054a0304108830f17420bdc0b6cd730b5a0f5c48f83d3175200dc6348b3902da0fce122824304290c3e108930d1a0631a41e9820702da35cc17b830f179105b601b85ad02da07da108d30d0422340a152ccb107a60f44152416b99620f4c1e8816b054b130c12fd3431add05ae32d8d7307a60f5406082f717860a8c5e440c189ea06e40d5814480f701cc670806b00f631fc0358c8302d6030210ac1dd0416) (ReplayFast.packedGroup 6 0x36aa0bc2ab2239505680084351ff9504e098832ea8232f4c38d540f823e135a95cc55324c20ebc95c540186aa1bb2844d1490ae140a63a68b2a9ea740a4a0090891f35097e12f8f8f1d820b4c7a9540d9d521af475553899b823aa421a8e96a1130b4c1738f568fd31d1c2a58570891b1fa4246443f8a8210fc8444f23a7123e32784c55307524efa095c12b09553bfe77f8f09084e3c8a9c3d38721254e269c48f78a81706bc19754098a6614b40af918ca80f0e7c9de513b8eaa44ec9cc54058ea215d2a01c7510ad950068148ec69a0f178c68353ff948a0ea45ac53fd833e12327bbc435085e3dda9fdcde71ef210d47c653f98a064ef2683c5031a0d4fde01d84049a0f1d446838574a7eb041c0e04d9d8b1616246ce53f382ca057425553f182620cb29f7c03b03ed4fb63d78314a79f041c9e753eb838e0ea44194beb82a22fac8f353e98dd217da9e9d3d30a654f9e1b58302a6874d0c95f53e585ce13446a14aeb960a0cec57553e380be08929f0c35f0bed4f2603f93c8a7bf3f8419753dd85ea44429edc74d1b494f660b28386a7af018c11143df87be2e743644c858cf632142ba533f8cf64cfa9eac6a119194f4e0b2815b07854f4603084e308414f3e1b682baa79b3c0c9c08f2a88bb002422e53cb858e3d4a9e1d3c316ae0ccc5b953c982f602ba9dec1cf27794f1e03f817b016d1f7e3ef8574a78b0dc412e53c3866e0d045a753c1882213629dfd1c322724e629dec75524ce4e629ddc6fd23054ee600d80ae9b4b140c6d28574a76f1a843644bfb80b22fea9dad3b507460e2c5b253b596b60e5c5ba53b3810202ca9d8cb7d16ba0e445b352d7a5ae045a9d7c10305714eb601e80b2a757074c0c453a980b2107a9d3c65b01f60aa29d2cb09076228c29d1c117000a027a9d0cabf144e0ea4559539f8026096a9cec15502194d3603a934c994700e46514c8d8e863232958c53d25614c2e01b930aa57f072495f539b869e2f5a56fc70715bd47ce1cd91f2a46b072c91a51658aae45923fac4fb0fe921669718858a60b07249824d438b5e350a987c037261d4aa62dc86169adf00d46b750fd85a643f2692c0351a4949b60ec92a8a35f031c93645458a8a46ba100c1e304014b261ce92c888a71574229522d838e48b2930c1c924c109360ef824c9057076c41553998eaa0f72877c03f21dd449e0679126a72f07a40f39395877a0f140ac8386a3ff011423a91fea72714642304d638b4e00ec6b1527f8d6a49fa2e6c5cb0b9a1d02176c66505da1a5a48fc5d1123d32362808c8c86271a8418953918ae64a14246538f85b60b7c6f8538d80c210729c5c1af034e062a7aac05d03813b767aa8edd05923b127aac2e105963d529c1c1d3019607029c0c4cb09a23c9a713ce2727024e0c2179090a7034e047144e27a7164e04713538ba70642029c4c4271f014e1e857842721994e1607d87aa84bf097c16782e7204d097e12f8f16a0534e1481482e71dbd4e1616882cf1e554e0e21a842921594e0671f84271c613f5e21a84291fad4df6174818c9a8b31a411682291a894dee33482baa60b14fc2b84cf989f633e28acc6350b41212e3aa884aa2ab02fc311848ca26719943484d438076350a885c08104b9211e0eb88472596159c8994db183a602ac0a54da783aa0fba6ced0e50281361e1ae814499fb07240bb4cfb839a4b1a67cc74d255d326632d82a6953b0b9c1698cd0818b06b40da8567018a33e46648cfb22b232646ce8cbd1ad6062c6d38171153a33f46538d8699fb142c2358a90953b32f46d38a9d08e6361a67dcdaf19f303149b084ac99e30bb415c4c9f81fa03ec6914c7986a60512062c0c519791eae01b910b03ed031667d8cf9018a337401b8cc91ad203f467885a90f5612b42178c6719fa4c12062c4ad085e32f466492fb18ea16fc8aa804518a236c464f80c518f145562068db19b5e11f42398c5118f331e454e8c6c8f5733ec8aa85c10f5633cc633823b1b6234d23d5d2fb0f55455667d937b19c633ec11c915518e14dee11b823b19ba4bec62b53738b820bec0fe53398b7245ba987c2db03ed4be62dc916b0b2a185a976d2ed19a20b8468952ed859e0b2c66c522387ca4c3a639d2ed1785314e2858c5318e548662b48567232a129c2c3800d21d9456621584aca1fb03ec32d90fd267135f60ed882b22b2093267ec72d0e72177c15f82e705c20b6c1678d7d19fa35646a48d2f062e04fc37583e506c135f616d8d7d22ab4bec09f8d349afb12b421582cf057e35b469386650b7e1a62678c4ad084e33c46b24cfb884e12b267cc5c119e636c48ce4cf38b8233ca678c5bb081612b46b58cf919e212dc2178c7499f3332467884cf085e31f2678c42f18f1316626784c31b591eae9be919c8f3306242b144ad895a1eac97c8c592316011c21a8798999f00248c547ab8ad215ac66744ad895a32f23ccc5690ad6488a256c5690ad612b43cc8cf9097a12ec25b92190f56473467885bf19df4dcc20e47ab9aba35ac6be47998ad2159c66484a7232a486400680150b1e133c26891551afa20746ae44ad895a4be462c802d047216a43cc9304895b03f407d84ad19f219bc3d54799a60633ec15f82e705b60b3c90c8cef0f5619943cc530f862e0d82981d2f925e706b40dd92f2a5f335fc6bb52f78b1e160c34c52e580ae)) (q (ReplayFast.packedGroup 6 0xa6a82bd34f03e5342e3a88d0a9f6f179c3214ae795ce507a60ed0e5108d2ffe0eb92cd03111fd629c87f4855f1abc1574bf38d6a4fc23d6c5db27ad114e381845283c307843d64ae795ce2ffc5f98c1c97ff0ce41a28bfe97e70cf45f94f63a0ae3d8c1168fb68b97192c2e554c9a99208dc1188f38a9933e541148fe2a98f413c7da822d1ec1522e7438fef04c63d827dccfdd04523e3279dc231046e3cea4e0cfb920b208b47b249bb9376270424f89b296cf2d9ca458a4aa15b42b4840842b212142b62188425215953161168f2aa9873e247ec822d2189530609981c0a97f3dcca5ece9304c63fea7e1d0771f8608b47b744bf898212fc84954bba2fe120aa5cce811e8a099472e54b79f8252dc7b6481d80822072a5bc22d20dd52d62dd840aa967015c6fa54b188ce3a82293c08b0a4e059aa57c2631fe9418672b82651e593a06133826120aa08b47404f2ba1ae12ec7954ec389721344761822d1e393b36766822d236e4292705cec31c163b22761c4b909a23b0a7dfd07f1f9208b47ba4f6b9f7e3dac1169060813705c408b800501353b3675f8ecd045a3c0aa56cf791f9a08b484854ab84c635f2a54d0c1214e10bc71c54a786762ba281fc7510d36500a774d03f1dd208e41158fe48bab175411051ed8ea247b43224e47a8ee05026dccdc5046236e26ffcab3157a0cec5574ae796262bec19d8ae69bd7391c6ff822d1bd552960e781c91461528e9de8ab2a94336fc2138dc4a93b17a42f38c44888f01e422350d58962130c86a4f1b899213042578f1a96bf2dac527838f16bd415613382611cc93fde7478f6f04c63fda81fce011bda08b47244e639cc608ac7384fbb9f7636dc1328dd89f773e4c1318df29f2736e41168dc49e63398c1198e569dd33e641198f3a9dcb3f54115949c9c8b43948d64e2f9dca3bbc25c8ee89c570d1419e8b4e9c330c1c18b83049bab38ac6ea8def1bae08c46ee4dd59baa08dc1148e029bab375470c4e2b9c5608ec11782351e7938ae7158f3104663d9a715c23904563eea6fac5d5044537561168df49ba3374426884bb20a9374681f84bd2071372e7158dcb1ba212e46ea4e2b9c56134425d8e449c5738bc25e8e2a9c1712ec7c94df39c1608b46f946898cb21a22a4fd49f1c46377c1168df6a93f527c7b982331e65527e11582391f8d52767ea82331f3646dc7634f7b9ef63afc25e8f7e8b97172ca4dc5b10be5526693d8506a92349447134aeb95d62caa71dce3b1f1208ac7ec4b238a062c8a6fecdfd2921525e8c78ab29bfb525c6fe8de6a92f08bc11a8f34a9233ed47b0822b1c2911e6a4884789bfb08a46fe5495a06e385421a904ea927524c11982391e59524e7a5822b1f4d5246a48823304723cd2a48cf8d04563f72a0ad4151c11510e70f906f086a4172942c66f2885122e942848aa91f14fc618548d8282051c0938506a9170e3c1d28b5ca9130e646045487a55a129a05bc00f003a02daa42c5e30c8d3c0678d84b91e01520e3a983e2a903500c8f5d1eb0c8551fe9339130a8fb10a474f51f98ea247e2a3dc1cf28f31d542ba9139252d51de0d381b701e91cf639e82bc990b1d3464254758a9e15ca047c1af036e023c87254738626066c1b354718606161c15e53bb8cf214042a59252a4ef4eec93b4395872a0e5c54440b1807a02c2a37c2e11e2d51b682786bb20a151ae82590c70d7a4312a34cee320160b3c7ad5467839e15d2a32c8210e21510e08584aaa7eb386c214903ea7230aaca21838287bf1a8419d83dea66f1d1c9c84eb1839a4f6a74ece9d085e3ac2822c65b266d40ee8229057084e40ea5e9c55317a51cf639f873d02064fd23efc7df08714c161e59304a8c7174c21154618cca0ae2a2fc0cf09290f7e3a783dea8bb032c03250a99c7642a421790c4a8b738ec84684292151516671d908d086a4312a2bc5d3083551561c583a107462a0222fc60708bd42ce85984292141514e03f807d0381448639f873d287a50948905451820e0db415a53fd80ba107a26cc69f08224ff426c544f87820bf2a26c60904b52c8e27c8b22a89702240e0544983924f52a23c59d095551162818720a88706bc19554418012004c05b53bba1ba4b6a982d3bb260942262a99089257d50fe0e693d4a87b182412c543b808644128b3c3a122cd4b0610392c0973b10445ce8574a48f172c2f94b9da50a491a246c017083d031e063848c855f0d3c1574833838e0ea44198b9d09d518fe2c785950c7d04b61958329025a088a0bbc55702ed1c863a181c90e4150e62ff8616a86f07940f48328a34b46943634721875e154c33d87210ae150d696f86fb073a212438a51598c724562275c7430cf21b12097c4ef09d604bc20f543387fe0fec2755431920a241c2d04f9786764eda157c2af24713e0e1728f96971f140c27c8b8e8e3b3e0c2148f7c8d97178c2f48aba8d8f1b2c38e86c6a85f056c255542b8e8e50aaa16c15b0315509e06d81c0a81319ec3a69426861f0c3ca04542b8a9e15b2a14c5490a962df2a13c56d0e43202c404883d10421b14390917c825713c409584eaa84b021412d51f7a18a423421390a8891b047c24641778e2a47dc0bb54238d0209a25e9cbd325b5123620886a3091950867eb8fd2a83f413c8208427206d10ee2f4843aa83b127c861541b8e9a15d2a0cc01b002a) (ReplayFast.packedGroup 6 0x3e12561c73729660cb2517c4691b0523be2cc954c91d3535c24148e3aa820bfa46fc8df16fa0e445ae48df874e0e3460748ad8212511c93c482b83d6378480f82cf1e0917c62c9858b0be1083e2cb85890c29082e0f394d0841349fc3d68bf283e71aac19541aba4f20622035c1ab19b60f54477820903e6082c9aa80331962083c68a931505ce01ac59e420f98d20f54167882b167a0774150829f040e083c471905690570f541eb8b31053e2cca105c1ab009508260d58ac283e706ac02582bf0356336c1eb83d1006607cc0fc931f26d107ce0f98d15041203ec65842098f1206ac66d803326aa0f5410588e907ae2ccc63481dd0ebe0824557420b83e6345447781ab19b631a41eb82a1061634cc5178d4b05ee32c40258d73006e4d5441587890416237c10388ac841731a40ee83d70ebe083c1058aaa945f474447741f399620f5415f806b155e06ac66d8c6907ae0f440f9406b8356336c63483d707a201ac0f9c22d0526194c6b8406b87aa0f4c9928d6707ee06ac66d8c6900d600cc9aa80fd03ba0f5c0f987890ebe083c55548ef8356336c63481dd07a60f541eb8ac51962012c01b9355145e2cd44778207041e2d3415f81f30f121d7c07d80fd1a2a4c946b34b4d8356012c5178cb119b60f4c59f82cf26ad2b160d583d307aa2d34561c04b145f06ac66d8091263233d20d5cac51a2a31a40d58d3306162b0c1e983d518ca2b8c55782411a0506ae8d08ac51a2a32c46d082f51a962b0c0d581b3191606240b78a2f23a30d94681d3191a0528be63483d307aa28ba6d0c3d707a20a4488881fb22952b168e88da11a652b0e9698ac31b423452561d3ed18d20f4c0de81ab07ae0f44561956315892b0e56192d318d206f40d583d707a20a7c14894e11ae208cc5638ac115560bd41c68d4a958731a40de81ab07aa0f5c1e88ac32ac708cc1488d7129c344dca7052d398d20f541eb8d3323a234541858ac318cb31a4117823118ca43bc6b851d198d20f4c1ea932500d647446b393551ae632c41fb80fd097a00c416f92d327db32d463252d383ba0134969409f806205bc04f4da58a061d342f4833d040e4edc6d28839032e4fb261aca8d0aa630d2aa9c5690ad6554aab0c6530be5330e302955e8d1316b46618688aabf16c43298616a8231d1ca08555d81fa12f4251c659094544fe2dd913ea8e70f947a74713866e0a7c37d87430cf651cc4248712a8e71ebc3dd9472aab71eb406c8f76aab3154c0e49252a273538c89c9482a363150c8d8555785ee0512aaac2f12239554e2e7841a82bf058c0af5515807a5452aa8c35d0d31553e0e88142aa9b162c30e4833867620caaa4c165248612a4aa4554b82ca55263838382aa8f0d7c0ec83ee8ecb1f443b255458b7250e2aa1c6632a4955062c5859d0d2154fe2dc861c880f16fc203553d8b661a42a9dc639082a1262a92c3fd0b7254920afc15f004954e61ae8146aa6f06c42478534a9bf537c2d055358c061182a99c493092a1cdc0db84f2aa6306c429a552f8156120a921c16524851bfe37f87030b4154b631890f6aa5716b425a870f05c61a22a94c2790f59549e02180aeaa4b180c2d055238c9a1d02a90c7f110694db611b936caa3f05a4089551d88f6546e04180b2aa330a3c1e2551784de0a52a8ac0830049544e00a918caa2301f404190f6aa1f08dc987550d88fe02d2153c65d054d46260369188aa17188c2a68d0aa9b71414a6d51538c62454c94c513b839e44ea945c3d50d561d0252fc08d14bd3dde031928a9db317bc2f685a09d7f1aa43764db59b6a089a6f0cebf05ce0b4476c471d9bc23ddc38e528b8bb6107a6f0cdef1bc2109c6f144f18d6213c27a8c37325153afe75f82d31ea154262c685850be9541e33482b6aa0b54144db89cd0cfe251aa82d423136a19ec49f54238cf2508a333c66b0cce1d02356c6ad0e8219ac279550385ea441a86ed0dd06d15406330865f0e8153fe17b94fd8dbe1a52a7dc1c50762024c0bc54f98b821a62a7bc6f90a861c42a7ac1cb074e1d92a79c1cb2451487e3a3854b0d021bec6a0d21f0ad934fe6a08d3f038153c63a9947f839e51faa77c6a70d4a1682a76c605221553ae3ac835b29c953a63118644a41f072c90754e786ae216a907d20f01c553961dc8da6a9c71d4496154e1a1de03d2a6fc01d08c1537627380610841536e35484f084070bec10154d9876e4a8a097c625017a4782095c5830b0e04bc09584ab002a107aa6bc60308c5535620d945727eb175c3a05047a2e6120a27ed3f5208d136627e84d8a1af12cc26590d6a9a7178c56e54d183ca0a1aa67c00f002e01c2a66d17f050d532e2c190eca90b017420e482783961d923a5c74b29091366311874b0bc6191c413882d0fee13629f8c1250281353e01b8d4f03ed3c1e78390b1099a420a26cc7ed09b14c9e2dc93270c2d4f862cb85890c2d3cae79590a4891b164c24653c18d3e13f49e0522fa45e03929bbcb3f26ee2d2a9efc05900e14f5e58f85e316394a760e283b101262faa22dc60b08b5499e3008616a4270ee41ac8da68f7b04c493f910f0f5a4f7a3d1c74f039e44c4281926684eb0e3412087530c4a1e8c13a8199033a4a723d1c7a30f421ef43e38369032a484a062c0c51b2d04662d784bb01fa4c1a089c1190002044a6cfc5b10ca6367c2f9534fa7c2)))) (q (q (q (ReplayFast.packedGroup 6 0x25942cf89790a9e1d1c48c88f507360682107c641041e21ec29b859f123218943a38177112e230c2ae8987130219148f6903f105a20940ca87e1104249d243dc64102ee225c83389870a7a21ec1fc83fd2a5e083a43dc59f12321894798887a91870ff41ff86fb132d05de4c98177131a1d0c461859f12320f3c1fe83ff0392154c7218571100e203c40a92df132d264e2cf891907f60ff4310862b092625f20bbc55303921d1c2cf801907f216441fe83ff130242c49218965029e0e7437d81771276264c4c184f70ae2494c40388090f761df49648cfd053a12f426891c506ba40e4113894f06163b42858c98107fe261c2a287ffa4de260a2a2c55303921d1c27b85450ffe15c284bc3fb07fa55e22cfd3e1051a167a450c8a1212e22a276bced720150c7e18f82249e6307348f64e639e6208e4731509d834a0fba432c54d0a722194833887e8b3f42742cf50a38e9a1d444e4509d85164f8284bc53f138d421631191f89143154c29e88a0a107154c2a5889c8b3f167c785c5890b2e18724c9c3ff24dd230e1fd83ff0d421a7c4a780c11305167e2cf887b039a0fe41ff88f513221d1c46188091042264c44b9067130e14f437c8711211e42fc25c89809327154c78548c3a4c24b1c4c9459f8a8225f443d81cd017e14dc47a89910e8e15cc404880d1042187c78588970aba3c1c4c38981131a479ca7b838907360eb43388965127647242cf835105560bfa2cfc87b118647242cf80e300ce0d746fe4f0b839a1d1c2b988090efa0ff41ff83b129f64a7495a814d130e1bdc29a4f078aba261c4c08ef98cf253da721c4ff130105de087868102ed26861ce92da9333157483345418c7a15024cbc9650df2490c4c34993930e419c44b47eb8822490427c87ea8a830fec1fe80d9093510fe417854109fe264c2cd8589134210fc34885071df110fe4cb843f07f20ffc721899907f23c1c847499987f20fec4cc443fa0ce006400883fb00e2449c0c880ab087d3be61fc83ff1df1265e1fc89970dba423c1fd83ff1e4e109c85884bb1e153c9e86984bb1e4d26861ff926f13413c1e1ff84b9217d26864c989a09df3433c84e84b921b126862cd85890d220fec1ff80c100460fe40e8819116c60634a828159057a44d41824999a16a10a4851499787f20ffc867909d09763c824c9d0670a9614e44e34541905e264c1fc8541211d264e2a588a88a830ffc78984bb217d10fe1fc83ff1326100c4cb843f134626842a0849f212d10fe20183f907fa104421f89b8932f0fe41fd83ff210a420c25b8ef893270fe41fd83ff1332264c4cb849f08223c1a833c15b23f915562aa8541138d417e21790849c430fe41fd905f20ce10a4710482f913a20bc502815b135e492c43e83f907fa120c47d89950a76025c753524b91f620bc502815b135e05644b683f907fa55c44c0828f249555c61fc83fd241a2484146924b8906083a417ca0502b626bc0ac896d036220bc4c0924b10fa02ac4ca88fb0a760e34836524b8eaa0244ab888fb071a4b72417c091140a05644b683fb07fa55dc43e882f051623ec49082412496267cabcc6310925492e5f3924b1a3520be50281b12aee21f4ab881cd01220fec1fe89b30ea212544cf8623105d55de2c48597051e02ac30c557187f60ff405e80bf2ae143ee06c90faa6fb0e141bf872726fa5392abac2ab03e555ce4aa80c1135555c64cf90fb124104b63558329239e04b2ab7c66b094955b6928818aaad707541dc818c97af0d5c5eb53e7a7ce0c1aa2ac1d125490e561d48394a6270e54a2a9312a85b0744a16556982a648827acc50309fe2c7a75cc3912775361e09385051b0d0b3616682e320150b367ac8ec9059a3ae27acc2cb05ca3d62ab3c7410a4a407aab2c47721ed558e776903d0976414aaa6c12506a6551e19694e78bae1ad49a354e186a60c9a6d2c6a11b49534684690c709a23c42a25cf170976430aa23c39125b51f7e28185e90fbd30760378c1ca84f175c3549346a837146c384516596162c545699165146537862a78549164120ae6f0882aa82717fc3008740a7db152c58a53e39e12273a9cfd453284d4da61d289dca6af3dfc085910ea6ab1cdc39586f296fb1d645be531f8bae1aa421153178d5213ba8a2c47b22894c5676382cb1ead44ce89982fca5a7033ca96526f824e1aa428284eea45f072429f8572a3d752bc7b64bc1867a2f028eec1cd2835474609293e29eff1ad4a09482b90563dfa8b1c705070d415e36685068c1f0234307825aa03f199c255501b86c60f0276bc2d105c60b9c76b500ba0160b3c170901aa0173bdc1648ee09c5f1aaca734dd183960e94049922e9b430aac8e24d83829e0e740bc4beb8a8e2faa6b9c631082e12626b8c7592a8d29862c285950d310e565309455072a29e25e6cbcd17aa0e345a54d2589963492109c7a903ba196c07d85810ebe084c64c477b80721dea6b3c29f2015352e06295009a6715a49374d15869a0892681c66905792f7632c80fd262d0db6274842283330db415e40e58b5a2f7206fc0df03320392220c74902a2151c2204cf58e8a4b6a66dc221043e16349cf4cb1a3d6456a645c3970e25319612b80852895303e1a2913096fb0d5435586f296bb1d448b194e2969b146c2524b359ba238ba599d28501810a9e08082a683eb16a40fa4ac5a3ba) (ReplayFast.packedGroup 6 0x924109801f087e0f2c0b5871313521d342b6880710261e1c3e8862b1266167c60788da849314dc833855482f305e407c88a90426007c21f89b707960fec1fe874d0ae2271c29c8249100e1e1c3108725092626a2392c62b1266167c1c6890a8ae303e4454816b07f60ff41ff82a50e6252644bc417992c203e44548213003e10fc1e5816b02f2419c29b874d0e2626a42b6880710261e1c3e8862b0ae224ca389c0f911520ff41ff82a50e660fec2494179938e258407c88a90426007c21f89b707961d3429c8249100e204c3c381790fa215c62cf83bf86764e620bcc179126509263a688a484270ff41ff86f70dfa0a944e340f98b361624348801907f216441ff80f9136e084c2cf8933049225841138fd5040e236a124c0f9136e05ac1fd83ff0182166c2c486910a0e1ffa109c01f01f207240b5874d136e15342b888130fa20e3c9cc834511b505e631586251352425c4e540f982d2420c1ce801f0e861bec1b1816b0b36008c1df869b01f2541415d893f0e2a1c4c4278955107a1b141a08cfd025903e615f81c901f20efc4cf869b073a007c3a181791242167c3b2801f0e86214c4d041798df60f2c31588171042268207cc3bf0d360e7400f87430df6053c1e583f10a8205dc84b892110fa26cc0e280bd0c4a22dc39294350f021e9c3e1867702f242248b08277259201d401880f90492084c3fc48b782d644321dfc59b0b121a4437d801f0e860e7433c871510921eec964884f107a05a41b183f907fe418c48783bf07b2167c49783f907fe2cd414e91c7064e3f5445b830b068622ea497c3d90b3e05ac3ff858907f200441ff8331027e1b1436392af1b9643a48e386a10bbe3b94792490f8e860e7437d86790e2a214c3e8890f06620d649f5812c921f0e7433c87430df61c5442487bb25920a748e48302916f243c49b8207116d1a6e00f83fb07fe1a6a495ce9723763a8a483d05520c1230e0e691dd012e450a440c49f281d1a6e34f86a12ae51456311862b1255007e0b5801f13361a6c4e489b50a92500c40688291186145234dc69b136a007c4cd854902d60ff41ff88811386490c4b989cd0e8e50ac4048821288e427a440c01f13360fec34d9127134e26d42a4816b051e04b48e188070fce46bc8d8469b9102241c00f899b136a15240b581cd0ade203430f809724c624bc2a08be7134d14568518644803f145400f90a31392230c34d49078b3616242cb8591286114564da8515138614e400f90a3114b05ac2b645158a2a26644524515939a0ffc1fe924312e6007c851816b0a29007e0b583fd07fe007c9218973139a1d1c4de855d120d26f600f89cd0e8e0ffc1fe924312e605ac8338907914a14560e4839d17a5007e84b89b502d6007c1fc89c30a7214544e687470df226f42cf812d11d24a6c4838cfb10a2203c8d192c3114a02ac4404cfb8e8e26d438b871107120ec41cd9423114a25cc0ea815926f926f64e689b5138614e40b58cfb120d14564da89c30b36162434889cd0ac6476c28a89bd093e208e41191faa3b727344da853902d6241c84f8cfb8e8e0e9c8e191db23cd208e1fc83ff21161344861451587fe1be44da853902d6220467d88070ffa47f428a814d02a625cc3ff90c307a626d42cb83fb07fe508c1db949903a243c43988822a3fb26d41fc91fd097a12ec84951fd936a0fe478b84b91df547ee1ff8f0ea37712e47554e339c5a38cc2138e48a3630a344974eb18bd20cf47584489900e1f9c40587f7278210440cf84889a171894685443f87f60ffc34f843ea1a70ed44c050b587ca527a5cec62b173942c61a28f08a13f0a3c0965095876e47ea785c4651e1542261ce91ba99f31d340b583fb07fe1b1467c843f8d4210fa7e7c3fb07fe244c06089229e4b0fec1ff88cd018222ea783d46510113b4619a92c088830ea42204e4383a206246b7c1af0289191e3a9864693571d443118d6e82d713e427a816b135535be40a880f245d26ae27f89aa934b18944d24cfd86a60f642cf91c7064d265e3a483dc932716bc6b7416b87f60ffc0b54991851a01c24c6c1b50e81262e2d793ee930f1aac19449838b3e24824c0c15906fd25e61fc83fb12f247da4bec0fd1a9d25e62c485912ac1259614691c6929f0b8c1708f24872b0e54989493b8e8e422248cc3f907f6516a47ac59b0b121a62461c6250c46269c2a0892e912f1cc439386ee904b0f6414d47ff87f20ffc7e7909f1e4a12ec86844af88523a6a21fc961018226fa107c13f298505de1fd83fd28bd04b6096899081c30734070412d930205dc44b812d20ce261c29e89930e8e230c2cf8919079e083c40a8787101e1f8442485730ada1c440ca84af0a29083e0bb8897025a419c4c3853d041e262c3a388c30d3a23d42b6880910421c5c1c4843e825b20944c9820f13161d1c0bb88971186167c48c83cf07fe14dc2ae8987130225e47838711131a19c4340893b12fa201c3fe87870ffe1d5c2cf86a32362253c4b28351055604b24bec53711861d1c4bc871113020fe41ff90950ad925e64c0853713261d1c461859f12320f3c4288849101e1e1c2b6869d11eb13d427b9433130520964bc820f131605dc44b882520ce261c1fe9097258a25f2412c8250a12157a43dc1cd252215ca412c9870b3e24640bb889707fa0ffc152873307f6124c4be862b2486)) (q (ReplayFast.packedGroup 6 0x110c21f816b00ce246400f858907f200441ff835d0dc21ba48748ee4888701a443e41e183c205ac209443f83c205ac034844310fa081c437859f256614dc43243fd80d221ca1e4c16b003e0ffc93780190046164411283fb087e449c146828f025a0ff4243895712a6244c3aa83c887fb007c147812d02d6019c48c858907f200441ff835d0dc21ba48748ee507f9121e00c8591044a0a341fd912703c2110c11582071246246c20891c91ebd10fe033801900461644112858907f20fec2f9843f0456472438e444383c20fe41fd8fb308523ec221fd4211fae10bc7e544138eaa51fa1f8c1e11c290f260e78b9c8047007c0b58019002238bc1f883c9004624644b280708047007c71791c7003200444c8801f1c5e471c31987570d560d5c8e2812507e20f540f0859b00460fe41fd83ff232246743a084130576445447a836f0ac6228459a84fd1dd63884172893e8827007c0f083f907f60ffcaba8413166a1b74a0f441383c205ac44e896d071e4ef21fec1e102d623eca03893e87e3167c8e343c9803e0d5c1fd83ff018207840b5858907f216441e483f10be640ea1f8c1e1003e0fe41fd83ff136626ec59a904320721b74213905287930ff41ff924312e20f241c889ca879307840b593bc84931a8c44041e183c2073c198801f02d609241e488db067e0ce4a3c894712c20e34092957512ed0f260f081cf02d60e9ca3c424983c20cc400f816b115e23ec485833f0672152c47288eb231e0494aba839111e107862c481e10b2e185a0f0c12d0b3e0064008828f00e2471c124886923920782124c011003e04b4147801900e2167c8e383ff24de38bc8e481e1119a22ec109c7eb212e23120f0c3310ca637520cdc7e3088d04763da878a81ff1d643ab829681f30ed46d3401f87f60ffc00f80c102d6141c4bc402f8a964aca00fc16b003e00bc0cd854b077e202c41e80f901fe252c35084eb067a22fa07fc16b003e00bc0cd854b077e202c41e880f0e9a03fc1fe83ff248604741e686a109d60cec19e859f03c2205437c88d083c318ac459411d87fe0ff4921895b023a007c3a6819b005e05ac2a583c9077d066e08e801f02d600bc1ff83fd01f225dc92189c70a720efc405883d19f2166c2c4869107f6066c4b080c1283a26fa0cdc33d11b5047600f874d01fe00bc07c816b07f20fec1fe83ff0cf219fc33e86752a0a25dc21f9243138e14e41df880b101e1fdc1248443023a25841e6819b0972144484084871029066e017859b0b121a44411411d87fe0ff44bb9243138e05ac1f883fb01820aac4df849f214e135c8108413023a07820bbc4d70336477a07fc02f0b36162434880f9003e05ac1fc83fd07fe03fc84990c3096605dc3a1821312d2490c1df89a30793202441094f6842705ac1fd83fd07fe425c24a84932a6606c431087330a6a40fc4dd417787f60ff41ff89771352490ca9989c7093e26fa07fc02f01f2007c1fd83fd07fe19e44bb89a9248605dc84b8493138e22144e586210a723cc2017c0f9003e0ff41ff869b12da26dc9218743135e1be41e4802f133e150484b8921136618942f190f4805f00bc0b5801f136e0ffc1fe80f912da490c4d7853d077e201c3fe92210df2144c07f87430d360f243c386290c4e21841f882130cee19cc3b487f109121282109c59b0b121a44109402f82d6007c4db83ff07fa03e44b69243135e14f41df8743100e1be434d83c90f0e18ac49086290c4e166c2c4869107f6121c28a90af0b3e073c00f87431e1621841f886770ce616043ea8405005e1f7c464451587f20fec84043c987920f3c4c143bf8e9a15b2124c3f907fa0ffc84384b9216d084e1fe90bc82f31a8419d86c481f33c2c10980f9003e05e444e867921061d0c37d824911160e6c9dd8715054b065486e424981f2007c0bc889d0e26167c44782411115084e109906702f203e400f816b054a20bc4d7853d049225546458555127e0ee409642a5803e05e42cd85890d220fe41ff86790a962d8a109c3fd07fe084c2af82a50e4e007c0bc89950e2604b401183bf024a484c1a99286877f0ff41ff82130abe0a94393801f02f22654389812d12a2322c909893c842714dc00f81790e861bec1e5816b0aba09241df85370aba084c00f817907f60ffc28a869d24f5145629b85150cf21d0c37d83cb0f0e212438845158e26167c1fd83fd07fe15c4a998515134a246a2b8c7130a6e1bec2b88725072e0e6c47247258cf21d0c0b58d408e271bec0e78eb88ae304b43ad92128aab0e4419d93be842705e400f82490aaa19e437d859b0b121a441fc83ff042623fc4ab839b19164eec4a081cf025a0ee48314555803e05e43a186fb079605ac1dfc69b12aa15544cf85710f9e205431589210b3e0e441df4249803e05e43a186fb079605ac124869b0aaa267c2b888150c5624842cf8391231d15c6407856c8aab05ac2a08177212e248443e89b329c618948c1424982f2007c33c83fb07fe030418487430df6084c4dc815311fe0e6c9dd8715039e21242cf87bb24aa3f3a109c179003e1fd4109839b1205084e3fa869f0cf21d0c37d93bb0e2a07340e7884910fe167c96f8177124e18ac4d1417981f2007c1fd83ff136e22a40bc80c1137e084c4ce87f51332271a109c3fb07fe05e406089bf003e26dc10987f5138d084e4db80f91152) (ReplayFast.packedGroup 6 0x1e9c4ba82411e8608b4aaf8ffa90c3236443088830fe2078c2cc81e503ce3ccc7d082631cd603bcaaf949e90c3043c2f88d5a87170e2c43048638e92209c916886290c30ccc6b3485f83d2078c95e871a909f17c43ffc10f04de0a423f8c7f10be2043c13781e511e6242445588ed0e920e4494b87c70ffe0a444278fc090a3005c2c98420909f1e8408781e9002e07942c9820711ce3dfc4278d1b11ee1084893484f83d20794087820711ce09c496f869d102f0494197481592ea14f44b747ff821e09bc14947f1921207a40f3837f02b222242f887f1075223ca3f8c1e903ce0dfc0ac82130be223cc48088890f6b151c349c1c7192117c62c585990be21a4a3d3c1e903ca079c1c0837f0e62502a3c0c1a707dd1a4e087826f052a1d6c34987ff11551a4e3ad810f0b3a07a40f1858b003a16640f281e7001e1e043f887b503b235c43d3882f07de1a4c09f8815102e434c0578ff72abe189c7df8f331e9e3dcc75e820721f920be0f481e529c1205608781e303ca079c1208fa11e8608a410381ed1ae21e9c7f6835312691fc60f481e510ce23640e68747102a22f43f894e11171205643381e903ce084c86988cf110e024c5f547f1821e07a40f382411fd60a7c6b887a711691e063f888150f011fc608781e903c600740f281e7001e434c1c0837f015e1cc40d78907065e1fc446c820712bd1fc608787f10762081c4484823848222f23dac6530f69205e08781e303ca24e44a481ed040e3cca40acd710f4d1ffe087859d03d2078c2c581e5121207646b887a707de241434988e106a619ec47382071f5a3f241648f3e8ff3224c04988748fe307a40f388ab07620e6c45e90d3110d1f0e19388b88f6b078c0f290b51ba91e9e0f481e306b2238a3c0c78111c224e41cd89448f031e041cb83ad11d91e06484839312e91d961a781e903ca0c9a3a1c12729b51c961c492dc8e3b152c47c47198e9253d2389c71103c60794a6381e303ca3ee2388c1e303ca177ca638705846208dc79a46c58b16166430b469b8d36227c29c889a8d3714fc2a689ac821f043c105c58b0b32082c30b467d8396520a33bc8f3131e0e6c4b1420b8416162c2cc800f051a533c24690ed2abe389a2abc1e303ca150e7318f931b6d09161c888268417036431e820a821f23bc1228557021e2494121c55d2859043e498810f0a862472087c931021e245c1218676848b24c4122810f111a0f04109810f122e090c49285470cef19f464845578cfa091408785570cee084c1e045578156155a33ec10f039e245a33bc931124a043c48b82430a7a324233ac53d24ad189e0f286731cd608b474942458aae090c0f181e50c4e3db47e080ef048a387a339c1e503ce098c7d0822d1ff5189e12188dd03c6079c8f582431d19155e087829085ff52bc7464245845622c2121c8dd021e245c1d3893083e307a40f1907d1ee20b4480b410f83d2079408794e11221043e17f8627021e24540f8835f0486243410a8931111a237437d814f0c6e21b4122877f10a2155c38c46378b1616642f8c28f0c2d091604992be848707c41af810f0ce624520f8c1d90cea07c4458421583d2078c1dc82fc83e324b43138599067a07c449485f10bca4aa482d41f1821e245442f81e903c600740f281e7001e1d6c14783ef11ba21b431b890d0772223405780931cd239dc7418e5b048a090c15182a103e207bc10a4637853e18da33ac2ff021e24540f481e306b22434458829f11ba07b4a3942ff821e245417f867512190bfe1ac8389021e24540f481e30cee243417f8931073a2234a7595408cef043c48a867587262372339c29f11ba22c431bc1e903c60cd40f68f4c8c530a7ca3946279262189c33881e903c60d7c48e8681060624322cdc5050b35189e49686791239043e0f481e7021e0ecc1bf81a507021c9c1ac83ee821f07a40f390d3111a16742c5890d021e0dfc1c08931034a1c9c1d783ef0c4e1a640f481e320163dd2313c90d0cf60d7c496410f926224340f481e721a622342ce858b123a1a64087868107ca07a477081e51daa0c9c488830b1ddd084e0b282128aaf155c48e46158c6e0a1a2cfc35f06b21a522cdc12703b20d7c0a2459782b20ef40c845918e621ca41d9909d070516261da8c948b031d349db4571802203bc5ff445f8c7a117a2aac4db191d15061c1837f0a2b18349ba4513846608e479c45118d9a1b643a044fda9ce216a275c7370e561baa250c6a70bb90fe6020807087e3516c1fc83f1084a38c2244c755241d121e1d18a968887154c425443f84663f521ffc0110e021c1476c43fb9c7a10b485543f99c520fc6216843321010f26746906d02e23bc2109c1e903ce1c1c1c341e18aa61c5a0b5c0d906be033c148412d8aca14ba063ca3715fe3c2459040238b62185200fcc7f031100462c485971996004200cc1cd24c900469f083c9018e084c01181e1025a167c00c8591044a007c0b583f900220fec147887300e221bc48c83f1040e1ba46fd8e03084e37e21e4c2130022006406e83c8818f084c00c80230022235445d80c7079301c400f81e1025a0d7c1f840c7851a22cc1fd9127118a18ac00f816b07fe49bc06388cc8427008c00f816b07f60ffc93783c911aa22ec4668213224e0a3446288b307fb18ac0634213842621a21e4c0190046164411283c907fa))) (q (q (ReplayFast.packedGroup 6 0x68e13880b7021e09bc14883e503de08540f2833d1f69053e010827110d61b1405b810f04de0a441dc8889038a0ecc476814f12121bec05e83e703de08541c483cf1b0e23f408f8763034621243d2883f0e3e0782138c63700421b14138810f04de0c441494271816e0e241db82130766222448489010f6a23ca0f7c02103d2079447381ef04e10c4605b820f051e0f0210ac215062107be01081ee8aaf1a042a587148623043c103802103d207944738271864e008447080b70712043c137833107ca0d5c149829111e62414107874f077622241ee82130f9e24043bf831111f10856010810f040e07be3b288e6804302dc38883e5004209c434d4021821e1c44362834f06ba079c1388021040e20bc4ae8885027e17a428190068043043c13780b70e220f9414986c504e2085410782f7004204fc3fc81ef20361fe40f481e503ce21c41318f9d1d963ea42ab8fa490e307a40f28e511cce39cc2ab8e6e8ff3043c0f481e303ca079c7968f2f1d6e395c79f8f39048200c42abc4c919010086087859d03d200840f181e5110a155c014824104c6220c7978eb71e7e084c64084bd09563cda388c10f03c607943fc820710e209c43888f3c90e308540f181e510e203bc1388dd490e309c443b47f983d2079419386c503c6079c3fc882f1e8209c4440482f816e0e2408782411292257c1db8213076622444ac87b512991fe60f481e5064e1b1405b810f0ff20904131894912be0edc10983b311151fe60f281e70ff23e7c11b82711f4d1fe60f3822d045209c47f842158d8a043c13780b703c600740f3800f05220ecc1f28215105e02bc3fc820710e225244488241012639641148e768ff3007400786c5021e09bc1488215015e02dc1f283b303c607940f3827110ee3cb472b82410ff11b16087826f016e1b141f282930522083c1e246c5821e09bc36282950ca6003c00b81e503c601c46ea46c5816e1b14107951891172534448844112b122160f281e703c6524c6f98dd88d37043c137829101de0a4c107869a91070f0405b488183c607940f388808d3702dc0f181e50782084c2b1869b1dd1220679682311e9521fe6348ce90462334a43bc1e503ce21dc43ec237045239c41318fa690ef07940f3887504c63e7c1168ff090eb39a41168e8890e7193432a886f8366263213ac1e903ca0d8413a87f090db11f471348698b16003c8768e268c4f07243134865839224ea122c7490489218e3508eb0872b0f641ca4861819e5592166c3890599217e6348d4a90a7073c89c484f8b524db240ac0bf29e517c613e85f087fb13e41fe47f1a72e02da10ac35904291f861a895748f7f1d54a33436d8bae0db23d3c66b16991c7606b8d728333041c0cc40e58066039238bc5ab1a491c4e2d4950e8e17048c8c4469388e644fa33bc0811ea119ce008826f021e472a04dc0310135189e3a38bd28be31824890459989f22e7228bc74725710da626490d48623071c8b342a58e9e3e5a13ac731065d09c62cc955e841f083c05588ee841f0a3c13881d303c616640f2955f0e2611e413a897f09fe083a13ac0b70712481c94b85370f8e1eec13a83bd02b2062a13ac537016e0e2408781e7076e0bdc0c5814d02b62054120920d20060da438589c484e302dc1c48909051e23cc38e920683e3033c87b40198ea200620a8d517021d02de087826f0be20a440f88151016e21843f885f1021e09d4152824104e21b12152c553112509d62a9889484e321840f8815104e223bc05b86770fe2043c94b87c70f421eec68d920312ce497c44c41f182a214dc33b88610fe217c408781e30b32079c0f882410df63d0c477884f031e02ac0a68e7906d2557c33987bb11821f1c1f041f1816e21840a8854b12d5054647785f1016e07c44b181510cee2184836855d12de073c64841f18cee1fc408781e704823fd20a8c0b70cee21843f885f1021e054444a889304821bec3a49447054a495a0a8c151016e19dc43087f10be2043c0f889630482053c92f87c10f7e1eec3bf87a5109253ec67a8877131209d431341f18fe2043c430922d0f8e1f243dd925f104219dc38d83110cee218438d8671016e07c442f8938862302dc33b81e30b320794477847d12d6557c8c784c51ed622f213ac0cf21be23ba0a8c5f10fe2218433b80b702a2043c44a889f11261be4120929f02a609d43e087bf0f76228c3f087a50f8e145c68d8863087a4b4c44c4151816e19dc43087f10be2043c0a8898512de1d24120927682a302dc33b88610fe217c408786f902a20c444b1824124be1f043df87bb0efe1f843d2884929f6145c67a8877087a262496986279a3625ea188c6770d26218205bc67710c207a40f3821306fe1e9c0ac80b7062225643da889084e3154c1384311816e21843a481e903ce0dfc1c086f702b2084c33b831124ae1c5c0e38853110e1f4419c899686231d2494b87c910420784138c53d113d02de2f887a7129a189c0f481e706fe056405b80910be222544308213130a151c3d3894d029a0e0437b8677021e0f3c0f28481202e3fe47e2831104e21d1c9a146278cee1fc42f8810f03c616640f2955f1182081c3138f328cef21843f885f103d2079c1d383b10cee260444a48618fe217c40f481e7131e21841c683a512ea260445348618fe2043c0f1859903ce2364430820712be) (ReplayFast.packedGroup 6 0x352466a88cd1b2e168c69f80c5057e461c62f85c1085a34da2e0c2bf0b82239c00490e8919b03141698d49059e33542e082bf2416031415f8c5f086a45c469a48c5997a0b3c14e88f31b2e32fc4628247119a10ac999843718ad23cea81829d29fe2312478c2bf29f923b62b48b22818b23b406284ad857e441a062c8ed057e365c65e82df11e203142569171084e35d2478c8ed197a0b7c6cb82bf11e245c46ba9111086a31f2478c8ed197a0b1415f85c11b2e081419888f121d245c401f8d17086a3172478c5c10e7206ec196866525ea0ae2476c8ed057e32f416d82c525e23342476c8ed19d60b7c65048ed85b60b7466648eb8fc61fbc62948e78ad215ac2e7842291cb17442f948e3a6c215a42b58d6d1aba10dc64e8c6691bb14f451c48578ace15a44628cc7119233023ebc9dd0a7a276a3e0c41d09411dee2f185e7147910162d3803908091dde3bd91168cb735fc6bd4645931616bc92793f68a1f0d1460244c1886a365a027c04f098214e42b3850d8a9a152c55244c19a72013c2b38553192d080e3118751240a02e4322404f8a6e06d40d6818b0406013c23d8d848407130467182030a6e06d40d68d2a898313042a584c10a72080c471856717d207b42b38b288983196c260865b197a080c0278537036a06b40c580ab0122238c46e83890ad6143428787770fae0ed45f28c3b1446306416783670f821dc45f347d797a207b457f477787121d543bb8bdb1a4228023bbc38905b64e643e7877118762f9c511465b8406238c2b3853d17be07b458d44c18ace310a101c4c111ba06ec0d695570a6e06d40d6818b11ba13041788cc905ee080c15f81690b46365c65e80c50cb61ddc2d4822d1a9d1dde0dd87390656159c6688ce519aa12dc1858c070a7a30022d1c6dd2355130665e88570982168c15f8537036a06b40c58169009e11940dd872d0ad21ce42b385070d720d7408981410dda1ddc87792eb0fae0c0c4739117198e19646b448578982168c027846503761cb42b481ad0e72215c3bb87d711ca141c1ae81410dda43bc97588ed19d5239601c802b006e35d463e85c319d5215e2d182bf2a3d168e29b81b5035a062c02785a3099e133447545a3999a12d42658cc1243232ca260c5a318b233342608cc48b470afc47288dd05ea0ba42d18567197a215c6d68503188123ae23f8d7490af05a415f81130eee1f5c0278537036a06b40c584650cae445c473850308fe35b22d1ccbd0e5a1ce437586b902d2013c23285a30986196c42b8ceb006e045c3bb87d711d623b66ba85af080923ae0278537036a06b423f818a90af196c2618537036a06b40c581690cae239c08b8857007200dc62b92eb19b9239e02784650eee45b43eb8835222e1a1c2d6847f19b9196e2b4856701ee129c64f46578cae196432d91951a45168e6d68ce71a4e133c2d6803701f6196c2d148e5835a06ec0a248e391c614e42a585671729238e2b38b8b0a7a2e12470c54b0a722e5246ec1b50a6e06b40c648db901a187c07048d581de00f46378070809f013c2b388d1a2ba152c29c8c36919b349c1678ce69193368c1738ce4918f142c25b8c30918b22fc6668ca105a232a245fca9d1a5e0b3c67548bd917a1534a4748bd952214e454648bb8b2a161c30c404f994e36142338d65194e36142358daf19250136026804f095922de0048c6e916b14048d148b386ae1aac71786f30ba248ec0a3487f9a8a21fa458cc691aae08b466b48af920e3e8473582631e6522b617b95548f031a8ca07434d869a16449c8832b0e4e1e02455c6552a45219e308861303dd208e044813929811ffe347868d03dd1f0e16f8bdc8b3b0af415c82f1192911060b28707192a0e0c30781932485005e0a7801682a3024c9404017802e22d4087826f016e110400b88b50eca22e446c88ab10ce02dc08781e9003a07940f3800f02d2024c057815107660d6445e82411cea39941858e768883221c1dc829082a305a405b88c10782110410988ce802f05443ff814f057e208c198859d0f860cdc46b8653002e162c2c9800f1d7e43b4a6788a98842389a453c54f240d1ffe454814f02a2167415f80b7021e1ffc411c75b11591ffe3ff83e501f222ac41188a6915b1c9c3f848a9803a003c057814f0b3a043c13780b703d2078c43388ab110e0a4404983e51cb63a2c1688e828f8707a40f287c2914f07a40f181e71fd23d041688ff290ef02f443b459d857e167468648a5829e231a3bec77d29f5228e0a788aa914308540a1488f8aba056c447489f8b661a6244ecd0d0dd61d8c44dc5b10c2d22660308f54912b151c94e489382ca1c1c96884a9070522463d2818a911f074c8cc488d83a2467c0c4488b9eea0b4c7a7488981ae0092442c1d1035e0624441c0a1014e0852440c7ad092e3dda43bc1cd236911d623a85bb049521c60a788c090d71cdc39586ec9093174c9fa4847875a45f2008c011183920be00888ac8ff30044a8a47b58022537a37fc0110dfd057e008815e835700440d547a5802249e23bfc01129dd1d8e0088ed88e230044722408f8022023a362c01122b11a6e00888468c770044965463780224b322d0c011259d0f3e00892b68623004431d42718022469a094c0110251085600890e4804b004401241ef802216820f0c3972505068e23b8ca4829f00840d1814f1209)) (q (ReplayFast.packedGroup 6 0x1cc439386ec92b7060c0be81c092af255c1d383a5154525661d3936892af30a41d88a8492ab27541d88a1a92a724a47604951a74a0e941d38a3e929b0b6c983494b83a243c24a4d03505ce3b8a490c92120e1251e10a86ac8167011423f80b289c7138c20e4945827204cc2e04941827224fe09981c0927b04d409d81c090370b7c7ba419b8336206a49dc5c1016524e664186f10b721dfa49bc7a5038103c607880e9038124d60d881b7021924ce9e18b3d16820cec134493193e627c419d89f892132424992448b891628aa497c03122da1dac9d1492d8a5e45a2494c2db05be3e3a493c5ad006e32aa492c50304d1248e7c490c705a2408a490c2e71de124761739078923712c415c49198a56182c23149178a5221ba47ac8f513dd24561be825c922714ac384491197222e0c59d83fd16b1243e56c8ad5159a1fac4f0490d8dfe14ca475c3d307fe077a08bc0fd02e200c44758775022d242e7f08909a42a331a483cb4b14862d048588aac920b03ac0e0448b95822b542458ae09207115429749019cda08a474348ff82c223f60ae802489d313a45a448fb8116118247cd0ad23ed20be0ad882e8917122c93048f795ae50fc56648f590c62cf2479c38d28f523c60e98143110a061ca3b48ed83524922473c3d5024a0702471cc9525091f7e3a681cd00d21f7a445c1d7019a070224dced711163af222bc4570e0654c424d48c9869e46421a6c2ab07660d32462c409028522fe339828680bf017c02d81c08eef03ec1698776917b00c40b8911291572fcc25444b3915612cc78f84cb1df912ce25984b51e0922ae7808f28913302240e048598d56500242bc6fb073a5562424c0bf0c464782411c1d502b20ed40c447bd8b723434530865f0cc21da430b41318d6a04c43de9357004a16840b081c08fb71cdc2eb81f1083d1f568088acd04d20cec5684007800e22623cfc00710911e6600388228ed3001c4554511800e14423afc0072a0d1d06003939e8e73001ca09472d800e559a372c007203d1ab600394548cd3001c8814667800e1e7a32dc00718c9195e0038d028bfb001ca4345e1800e1ab22e6c00726f5170600394528b47001c3334577800e54022b5c00729a915a60038db48acf001c8f84551800e4a2a26ac0072705130600385cc8963001c33444ad800e4a92214c00725590fde003913c862f001c8c942cb800e2162123c0070dc90806003912a83bf001c3a041c1800e07020dfc1d1271605120ddc497174506d60038899083d01ee2a888bc809b173c9a440398c1e4852003c007265e01ea003c07b197a06d4026813f0b46366c26885ab007234f400381bb0e7246ac35c8bdd1b1a34a468f832b0cae1de48f2830b19ed06d66c89303084a01ea0d6c13f060d03162c785870be5013e27c8c3c809b0314026804f036a3372027c0c5009a315c0278d972aa610a466f404f88020802026c04d233a013c03d91ab0dd2130203dc1b51ac9013e02781b518cd013e62a81df18a2467400381bf035a091c02787db0f22262c03d826304ce316c631860507ca557c6cb937904f203d4148404f809e364c4c98d0f18d9077e0ef8c70848f134425d8c7d199231d20efc04f1b262f8c0ef8d97086a3592100c43519b9077e0278d9317c63594aa984291aed06d60278d6b1b2503168ce8cbf234203120d1c2f503f503160d6804f1b2606d42b38798800f001c15f91ee800f338c06280070b82068c6cb813f085e077a0d1c5690dd2141a062c2470346554c6bf8d9703be080421a80c4840315a42b58200848f15a42b58cdf2aa635fc6cb8c57086a3374100cc6b0b0633ba0d1c1a3196e0b9c6c041df834631f41738c54818b068c6ba82e71965001e003804d837606b40a14007997a01340d1856b119208040ef8bfb000e13546c082e719bd001e0d1804d119212c42b4800707121704062804f0a0644ec61e835f1845077e10081a30e5a1ce437581df11d908060d18dad05ce339a0efc72d03461ce437588bf000e170415f81df244633da0efcd97045a339c21593328347001c2e0824703be365c0d1820111c610c421a8c768403068c00385c1048e0b2c15f85bf0d3219949798d268347001c2e0824703be365c0d192fb11c5068e0ef8d97000e1704123840126c210c432d40078346001c15f8cbd25e24bb20efc8f10b81068e00381a319d635641708ccc8347001c0d18cd905ce32ba0d1c00705c60b94650404d893a332442b4007800e0afc2568d97178a0afc026911118f9013615f9171086a35d2003ccbd05ca001c64482bf03f5001e2b385690bc2331c2568cbd05ca355407e865907ee365c2d28577057e00c41008d0103be01d40d18769000e013418b41a3809e364c2b3856b0bfa068c6a84201997a0b9415f820122e23532100c5670ad2178466384ad197a0b946968d5100ee00c46aa8d970b4a0afc6518201062f44446314201895a365c02687d50ace15a42e085e1198e32f41728d5501fa0fdc15f875f03ba33dc18b8279040117861658d1305ca32a22e0c0c5057e23142e081fd19a9170606285c10bc23522466c01b04b923162de80c50b82352466a85e185ce32b22e0c0c50596344415f92f0859717041658cbc8b830a7406282bf037606b465e82d30b8234c49768d590bc24d6c0a145c1997a0b3c16980c5037e06ec0d681b5118a) (q (ReplayFast.packedGroup 6 0x6840678327024a0f549b281d70e620a34438832f18b6216a193c0cf03ae068419385a102f630f22d0c1a1019e0c9c09283d501e10c9e09283d503ae31fc1468769184632b48c888c906364e52067cd8926ca075c0d085a1012236bc19380cf25a6449c31891850caa012c39a852b21e227c239ac1d703be331c35b84e102850c9e2d08ae70e6a33240bd832699934d940eb81b50342194c6d78e2695cf16848a28daf0342194c664817b10e651045734cc98b4236bc048804b0b4236249b280f1198f049c35b87688b434d940eb81a1229631fc0a581b52462331a086c1d701ea31fca3b9191139a01241b082e90b424a9ca0d810c998f0684662c6531c4d30f687c83c497833ffc1318f8a9693002413a800695cf1f6c71348b986de45a444783c090e3088c004827500bd18ae2bb8690864f0dd41e04275a78e31fa0d0c28f01e603ac03781a1024a239c65181e503d21d9413a832683430a3c1c481a110e2008445c88d706764fe20d0c06f22e62b9c147806f00da03bc07986550c9a0a343298389034218ac573828f00de328c03680eb01e6194c0e0893d042a114420e88f888a31144969462b95ce0a3c0378ca300da03ac07780f30caa19341468653071243c40d0c3d30782224429b886100d61cd41e98cc11b1e04fc43f8b4915de1d1c8c78afd15e22b1c31581a095cf23bc20486550c9a0a3c3298ae70c064d9430e85870b722f049a386b7224e29bc652801b22520af41de8cc506052f062048ae7051e01bc651806d01d603bc0798653024e43c41e9806b0782224461e84f5027e21fc1e98bc108062ba458f8aff067634ea61ec73b267613ba573d2d3051a01b410f806f01d603bc07986550c9a0a3c3298c3d011e4d9465193a9038201ac0258a2f15ce331609f88f895cf070439d8ae6998310c46ca44f18bc213c40f74c3da632181455081df26ca18742c38c3c997f1ac42ee4cbd9f623d74116903c958b2b1472e487590ea396a65bcca311cd32ce651893c995f1dfc47548e98ac623a2656cbe7235928c61e981c08fab40443ea41a38086078c0d181410e22108c04192d2945b28f4516833b1461108e0308127084532ae63f80f5036a16348e94ca984b602248784ca7826612b2542d2fb0dd90bbe1778a84994701b431b8ca191fe0f0264fd4cb2475325e1de83c502661ab2573c85b15cd324e12d808912791f0e01587c299130f141e082e91705319e2918562951308540a24a8198ce2a0453c839b1511321630681de99032b645668ac107fa2b5263ece631f2531de7568f9104c6401263ad47b1611138e00384e3038131c620d841d0b064daa637c221043e160c9a94529835e13cc29484aa97832bcc4798afa8fab1f54134834517812bbe5778b0906762cba636c1210cae0c0a635caa103be30f661e82590cb6165409386b698130df44374a81871a0e9c54048df91be30241cd8c1e98cf0e941d88399181931961cf83ab075a2a22631c6010c39254e4258c1a9253254c4948c6185ba3c5a62fc4b10ec53176357923898b70d3c1de4c59809219ca62bc089278915a68cf93f10ad12f9e1e28be707813156044825c98a7235c44388d9119e1d340e48bea98a302a40518710989315dc34b4c41936a0e1a2b4c5d10ad130f61b890f10d6d30de174810c98631cdc39586ee9853173c27849b387a6077c10089b297e341145f892fc93271c041c340ed81ce03b401e86370142264a4bfc97f0cb5308e94c8983263203240e04c1da06e1af48494c058efe1baa5ffc603011d2f9e174838697b727341e04bd38b722e7639c8616972b473c37686ab044d2a863068aa0970b040c48d4b838e0e4f625a6c7390e112d26a0f8d3b13291e6694c8605284a1e6259dc57722d52a9688e8c8e95430dcc12c4a9d8b464632548c13d03152a161c383c09473114487b4a1389d2123c0e048598eb221624fcc759239d27c6003842093bb017c10f49db9a32107a4e6c1d303150cbe398836f065d20ce3508832939716a46a749c98d5e077a195c73106de0caa4e3c3510ffe1bb24ddc9bb294210d4a3e49c58b1e46324e1c63304de043c1eb87570efe077a4dfc34f247126f618b822493773a5474c842f1b7922b687088ad239926e626684b2936f12cc2688b62936b18044d9c70103dd26be69986b103dd26b63508337190926a64ec8a131e12288a4d3ce9d1b85269602193b29347152c8fa49a189021592159c2b3070e1c1c252499f8b462676214918c93370dc40bd83c0933331242a98aa0932f152c55449958f3e107a359ce15209e10bc82046af8d661abc0f74993842a07024c7c25d0b2a0af24c6c60b03bd262e36786db03bd10ae21b842b1b7d262630281ee90bf217c8b5498583be0e1c25886b693070dc4044932092ff0dc40e0497b8daa1b9c0ef4979a3520d448de497789c2077a4bac3d7042a222a274c06109d11aee35d897520fe1afc83b49758d7a1b0483c497383a206224b8c06b18c210d46ab496fa0ba41bc213906492c736bc23d81f112c525a670f896920dd25b63ab87ff12d71dfc3764969885e41924b3d40d1d0d259687b89639eee389a35dd03520661aec818496194160e6c50d45418102150412b495980fe02ba18fc5d9063d25564ac89548647081463484b106461ce40f74129844a1e9409481c092bf06c40d4818c92bb) (ReplayFast.packedGroup 6 0x33e00888a31196314c478812703ae0cc400888a3051e4f7407780eb00da01bc5948c9711221cec17b84ef0a6e075c14788c50abe01ac0258519145e033a629c01111462e3c6c78b2911e3075c0a188f111064e2a594c1d701d618dc49f48cb851e0d741de88611652232a1fecb6d07fa2d3a594c1d70fe5232e147835d077a21840eb83d302b248c49b289f107e121b63cf89f090c3075c0758ca68a4718c443044d588f2528a1fecb3707fa2da20fec7570c9e1b4c47541a1a5662d3c5b98b7516d65124524418f81560076a3b886c8023004465a91a128ee31fc8c5800b051a4a6414785bd03fa00741c493ab031d00763298011196a392c00e9442831f2a041bf82eb235900760088cb5234251dc2de81fd05ea46b2008c01d051a194c0d0801108fe4a6c07788d8802306843098653051a0074147801109aa31fc4658e2708fa063c2918b28987b099c611cea904723702594ce2708fa2ca25a4c42f1bcd232e26a8c7f002206843098653051a007414787ad119611f40c789510a460c9a465c28d0f5a13548a580110ca6007414788d922a632ac0e988cb12a113560d086130816068407980eb0c22194c14684d522a64c646498ca9115f327447c44d58022194c26a8f230fb7099c1308e7a89ab00440d086110c9a194c146801d051e01643d694b912a2064423b88610fb62d2443993aa80230684309828d003a004426a8523a2324a6226ac2ff1ed9004600e86530022510a22acfaf045a40ca008c01d0ca600444b7421391fe24f2008c28d0f5a0684329801d0a46120c30794bf115e084c0c8801114da08b47b64011803a068424180eb09aa02dc22a80108a4700740d0861101e603ac326886100b2135432a8995275202dc611806f0a45308e8788c9c96934ea42c7855d0e1205649d54b299502255c64a850d165239841328f489653099c1308e7e8a1b14e42864117896e045a536ca6d14f74aec51b4a6d8a72152c59447f186f2496a291c58f0fe2148c012815d22d1298e6328a63074e29b226ad31909a90e661cc8a62938f0e341d28a7a92a74ff47134327a93e3eeca4982651cc50686918828d0342194c00e832725362366a2188d927f50c9e0eb93650342194c19348d984c25052465d3fb04ce31f2460d4770285147e1bd81070579122e1c2815d12360e02109cff91d22098c7b841a1a6ca084c96993a9051a48ec00e828f01de068428f840901d6194c4608605192623e2109c28d26ca48ec00e828f01de068428f8d8900de01b407580f30ca602dc30182132a4a07048788133268e0c1c893848a8fe3058c0b087088917362421e860f14de1fc4457801b15020aec7b68ed71196122a467cff7119e39f41308e5e919f09941338f46919708b4a5e48c19e4625bc74089508fe3183c64a8ca48ceb16e4315451f87a64c6454084d599ae321c1318cfe8427057c47d420f8a3e1c220d0c0ef01e60074065c0b700da01bc0d540218d561ce44e3401d851e00843298389019606840f284d506ba00746ea88d91182073c2d083c1110e084c2a98c91119d007626a81d71b0e00742c9800f07124d1c893820f0782084ca6b856301de411a107c20f1182232c27c947a89ab0e241e283bd0fe2083c10986f711b2230446781cf0ce9068606580210ca613540d0890598a22276a3b91ac8b4302aca3b91908343008432980cb0c22135449c87570c26254c3bf81d700de2a1409a8ca30342241226ac6130c221dfc0eb8757051a0d741ab83c5077a02ac1e9815913ba22746d894770c9a168426a89b3180a1774573c505083922761ae877f03ae04fc099889d180a308c8bb4a3f9c2e416411c8f64939b02ac63f89cc834306840254953851a184c30881e726322a843bf876891df1ef44b548e9a4d21bd22d0c2f70f79032e01081d701964d943ab865301de16840a38daf11d221c471345a1804223bc065835d26220f140bd888301e101ce2dc80730b4123a604885b90d9a318c025876890e31bb475f873b16921082065c021019616ec99188ef1b1209c4631914b28ee46b44bd886c8197075c9b2865301960c9a436c1d70285032e3298021051a075c6c4936511de01bc651808f026a1414611934701d624f4065804a811f01bc0eb875701d621b437889390de65494302873b011e0702436c35d02664c440e0486985724e523b2cc630a211cd680082631d511686631898a865f3a5c1318ffc834334141318ce0819f254c6cc84d11975032e79182631a09008614780cf0c26184401080cb01560f141ba87650d5d032e06781a1051a31fc01081250ca6032c398837511920ef419787ad10da27321bac3c50782043615589be80cb15342a58a3e8043033c309861103420e24086809108f602ac05180a909024b4c1e083d3242a168439a81b106ea21cc0ae828d0c9a195401089af004a15ac03285d904411cd605583c107a603c22d0c21500430084629410d819e075c0d086530712452ca3b8c7f01ea0a344ee810d08fa27344768143066213d423c80c7277a52945728b0927aa2c1a086c6530342033c065873103ae03d406486550296193430885a10b1e164c08683c1225223a22d0c1d7064f052c63f914b036a389a065c61103ae03d406586550296452c3268613132a21a48a581df051a075c07a942518fe51dc4d78cad139a141c47840cf851e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe240178b8b16964acca1493b50a6e2b7c470402f874600bc5a247c9871213d43e488608197075c07780ca90c321841d184ff1715218627f8b448f9315c4a9c47b58eaa44c495987cf101e01aa3a7d12716d11c6e52883a9172119ae3a787491735144e6f585131fc608ac7ca41a3836621bc0ac8b4c826316ec239861c81e70e8c1d08a5880d714dc1c48c4d11262d7c8d187e914b10086010801110c2004414784510043194c0eb813101e601ac008828f00424fc41fe4021804201ac09883dd1c96384c8198435205504c6329806f01e601ac0108011051e0a3433583fd024a068c4b78e4b193e04c2335c06b004240b231dc583081503ce32980f288ab1b7418340f388aa008403580f307b911563ab806b00420a3465a81310f5a48ec3538a8512dd0f761ee84551ee608d47114455846e08ec6ef43dda0663d6c11c8e12848f091c711822f1f8d091e11d82311bed04c60988f5b1e6608c47b9413188aa08dc1148fc680d7194c0358021051a0f740358021293e03ce7259442811f241c134406b8ca604fc047806b0042004414680f31c9625ba079c0f324fe2e3c83540f3a5c252da047c13f00b20a343d680f300d6008400888a3051e023c1b0911100de0f547e18131171d023e65a828d0f5a03ac079806b0042004445188b11f862e3c09990f10d36023c9d4858f0bae45e40bcc4290955023e9698415011618ec0838109060a45e432f952480d70084146835d00d61ba4282813f12d21eb4a4f81fb22a231c2035c35d00420044451817904ea19ac327808f0bda075c03587f3083501ae6a991512a224b4c2f685ef03ae091c03580a9114119ae010828d293e0f763d6896884eb075c0fd88c082f30d5c1ae91110ca60a349708021296d05760ae863a811f387c835842d20c901ae37f860b0f6a11848a0866b002651dc98b842080731ce4a9f40218072023c0088275157a140c0108aad03ae05e4557812500d605020bcc011051e2acc1a0874f07ba1f2c41e81790cfe2ae213ac011011e0a3c5598039252e1f24410871b0ca609d2430c4ff15711c6e27a845084eb228c3788c830ce2197c3538867157e2ad42a7871a811f194c01080390022228c047890510c2075c14693f104e921860eb81fb1c8d023e0478021007201ac14692e1051e0044499911110fe01bc03680eb03ae228c1de83c7042643c45c78f62811f194c3ab802100720a348f7887f03ae023c6ea88710d5647143768665279e017c441408f8022228c430806f01d603bc00888a3051e36246519365127a023a438d1ef0022228c146887091074bdc11148719baa21fc110936510c31d5c3ffc6110c2623ba291c8e7011618ea1fece2b16e60ce45ab421387a6084a010c653004200e403581d727e1068e3d6954680d70044451828f01e603ac0378cb6804300e400888a3004252d4482803900d60084a5a8e4b09ea0a3c146801118de37541fe4021807200444518021120a008403584f500720a3c146801107fa075c13a81a31c4d09d66ea887f043e2774004827488a3525c55c854b157d068e0eb91ad28ee44d42c181a287fb2ad4a4b854f157d0086035802100720a3c00887ff196a21fc6ff8d3a878f1e94650406b804200e403581471c960044451828f051a03cc07592e10082328c1e38b8f209653246ff406b804200e4035814701d603cc00888a3051e01bc65183c71512114445743c7a1e2049caab8cb507f901ae01c806b0c620f1c0eb870b21e6518c47c43c78c6218bc9d488f880d700e40a3806b00420f1a035c28d01d603cc01080390022228c14786551b124d9465a83fd00d60f040378ca318d643c4181836f13090ff643f8d47157901ae65a865501e601aa010c653004106860a0888328ed01ae1db8c6d0289008600888a300721d5c18b828f00d60f542a8802126ca22e48e2406b80720ff428280390022228c18b83fd00d61844309877f12da075c0d08c511c8d068600888a3051e0a3407780eb25c201bc65185dd127a32741e9852317b501ae01c801111460c5c1fe8d8926ca21849b9840703425494025806b10fe28bc55a486180721d5c9b283fd10c2075c43888c490c31d5c376873b0fff0044451828f01d601bc65943fd8eae004445186f10de624e435386a90c22180c20392d3083623e218bc62d0c5e1ffc43541a18d1e1d920c7c205044204ae6348316819f140c5c44039825613d414780cf078a0d3c1ae83c106620a3400881a10a6e313401c8c888257075c067828f0022228c1e083d302560f141ae87f3051a0d3c5c7833109a904ae0eb80eb00de328c49f40cf86620044147828d019e0ff409584f5027e273429b818f277e2dcc5a0940916e9063e198834f09a904ae008828d051e033c1fe80ab03ae228c0c78c5300da01bc5948891111e1cec6c792730a4604ac5fd840b198201aa1fec0ab06620d5c1ae83bd02b221840c78db109ea14145488537277e0ff2462d2311c4d13562098b4f16e62acc6d28b36819f2314067813703ae0a3c46584d5077a0d841e981590d6a03c40c5855f0e0e1da226ac0cf026e04fc27a833105ea0d3c26a914b0122494402544d583ae135491288f182f603c226ac1d7051e0a34008817f13ba194c26a48cb918a141c06748c5819e04fc27a81d706620a3c14680110dd20d5c1ae83bd07a605644ee91ef09a9) (ReplayFast.packedGroup 6 0x94c47e429387ae0a461498290966f45fc24b4ae382b24c82481c59512052a26544842088d711ac7ea8ae3166d2486171946e88db24847b6446b9c163dea234c46908da11aa59bcecd1fa92ca68648fdb045a3e2a578c58d232e1852571cec32989126e7678f15045a3b02243c487179e29941d48bd88527004414942cd859a126a243c487183e0ebc54144878742121a56fc08f03112a9e4ab8b8b16d60ea45274a9191823dca544d1690f3d26de52f849688db11b4a58462b8caa184c31546c98c221c243b441a7835e069a0c2c18502fe07020c0c18102f6070233fc1030cfd18be28f84b38c5e1772214c4290966133c364472f8e761cbc37648e191c226da167ceed1ece0b3c8074a8588262b421ffc91707fd29c61d4947a946351843328a2f820e040c51882b6939b09a42f494d2935f263423048cba79a26bc465498d8c0e26324e4d2b317a1182e303860b12f511ae74b846b210d26fe2a889bc93730ec41d28bd487ab0f543558738925324a430748e18bd2238461549b791c22c124d7d3cd2702133486d40239266008a4c2c3d5139125be8368ea702de3c4a49fceaf02de3c823bbc4d10eed24ce2c685850be524a6950910089ab18347a884d504b9241e90a83c08dd71cc439386ea920b3c44752816f20d5240e2c3861691df23ac513477b8ef62a9c2f48a3a91d72afc13a8ab08a4b149428d848291c3179c2f18b069197429426790a091932a4c2f28a94918b45a409548c191820b841648ede918340641678ef4834f069c0c448b98eae23aa3e1c4bd0f85155e3a38556916b06a491b41ab816e06aa067cc65019d04c63018130916706e45c2459d8cca1672158c7010561082633682088c6b072487f44578c6a115a458c66519e1058e0b1890291170f5c4454867824a232228fc8b110cd0db6336851e80c301841b648b18022005a095c2050255224e2ec81de911f00441484885897a2f721cbc397243d0f3ea1b83ce9107125c3d6487f84e217723fdc2e105c63bba3e5c87116e51f268e8912306e9143e2878bf7067a309a3dac00d0acd1ec649492d88e9f41c482e84d11de11c6e5908865146d06661818199060d1c2e3a68747185911a685c8ea708d2423a364c4b71372426a363c58d0026088a325c75703d2192c62f46c3963e529c57f467f820e0702158c2b1070119ee3ab86ec8cd72a1c19e8a7089e3049c939873b09e1189e5788ae306762be22b8cedd1de63dbc167901489ab0de418243a38a9e0e8a22acbad040e2fe2214cb63136e46e425943e3a5560f8a027c4ff0a06013a1ffc4290dc90f8e61a854b0a9a2a5a1d1c74722be50aa1cec7471e0e15ca1c7ce3d211e10d486442a587462afa147c9af03bd0a365a58883168103ce9da9376819f03cc0674275873a189a104c36f056d068e22a81448197198c182408f82b6068a017c51b0abd0086598820716790046008828f005e2acc0108abf03ae0e2445183a307520e445568a2715620f4c0ac8885111d00be008828d051e008401780cb011e0822124c74d0cfe469445a42099682075c1c48b75276a0ebc1e98a4902b2082409280f1275508265b98b4116ea19ec1a18b37169e0d844ee82070d2a3ef2047c011005e0a3c5ba828f002200bc065808f00420a34104824904ea04941a788c91492141c1ce941716b509d61fe84d484930e2445180eb00da01bc2b88213266a2922104c28f002200bc0658b730e9a023c010838911460a343da8a49039243fc405883d0bd209245b68275069e082213acb7307fa4edc5a7424996e617a4361867916d5032e008828f005e023c1528b410eae00841c488a3051a4ed45b580cb0c9e0ffc47585510d5209245b640cb851e004401780210712023c1528b4116ea0ebc5248b6b276a075c14680cb04ea14145b6824906ae4fc2124cb41166e2d3c2208ed116de1ec43fd824884eb00841c48011005e0a3c04782a516822dd41d78a490eae032c9da815907a60a340eb88b313ba09d428942a580220a3c5ba8011051e228c01083890e3629240e4835d0eae0a3459b8747073a2d6c1e9838f0c9e17b41ff88eb0cd21aa438582a4871f0044147802111460e2438d8a49073a2d6c3a381c916d60a3459b838f0a0a2db42cc854516d22dbc8a98c94871f004414788a300420e2438d8a4903920d743ab828d166e1c2c37986a90d4e0a965b684210b321d3a047c28f002200bc04740cf94920ebc5ba408f89fe2daa035c4ff019d00be0358021051e004433587c9005e03cc43881cf011e0d141f192b30f9620f42f482a50d8e1b24387869d14b22d644df838f10fd00be0358021051e0a340088893005e0cfc1a28268912701ac0eb802107120044451828f0ae243e41fe8412911f03c495347c980d6008400887c90a0621c652b83a9173521861c793668f9313d401083890022228c3dac1d70ae222140a1406b8ca601aa38dc57110e101ae3ab80210022228c147828d0f921c6c079806b0a0a1ed419c88611696220e1d48a4290c3218452c8b59071e471443fc2ab16c921861d48391148e368452247b5839e1ed2035c06b06620ce437986ab27fd01ae0e78755005e4acc898835d0f9e1bcc40786a900d51c6e00880210eae13d427c871b0d521bcc1ae88608f93075c1c480cb0f9221c40178331067e0ce49f88b3c90e30d744429190805f)) (q (ReplayFast.packedGroup 6 0x1a9c2de87c10a3e31fc57941c391da467c03081d907a20bbc32981470d9a1a3464f86c91c4e437c271403980c235c417786530022005c18b87571c5e4cc463e80390dda0c1c18086a70b7a195c28f81211b16464463f88df288500e632980610022005c18b93310eae31f4476919f1ae20bbc0a385051c5e19c4366851100721ce437b851f0d92128486f938d083a138c8c8801303860974659944315022d7c488854b07390bbe17e80610d8e194c0088017062e1d5c19486ed12ba1a94353851f076e467c1bc85bd175e0bba1bcd3e7196d0ca60088017062e1b1c1e981470a220dcc659888e85fb194c03087570022005c8cf82fd0dda257418386a7070a16f4302896c85fb018432981470022005c18b83d30a221d5c3669129233e1b1c17e82f306fe0ca4475888c8653194c1178a6d2886254419442fd85fa0a441bc8cb28d8f0ecc6b842fb81122452123c60d06f2233432b422f8ca637540308011002e0c5c550918b0016255411781d1254e4c8465b422f92aa018432981470a0a0a4c0088017062e1d5c6ea918b001a2a7455086c70b7a1e74717822f12d632943088c6d16d508be4aa80610ca6051c28282930022005c18b87571baa462c0068a9d11da16f43ce8e2f0d9a0bec39c82470c3a25b42508c7121be158c4ab850d045e3c9c118823b1c01255e4ab8b6a92ab194c6ea80610eae35c4936937312631bb42748e2691d7005c4d28cc12875230e37f85348f8316f400880b50c221f023cec6532929193e32788b88d870a94a2146b791862b4a030c14700c24cc40e8919f11da43c4283466ba7a2389a31ad3ed161515663358a2c8a1f143c361436b836206f4436426b938e522454140618ca60184326826b00220dac0a3829109ea1adc6ea86350ab211444ea93888d6f16f430e86051965156631a89510ab10dae03093650ca6389c0ec814727a205021a6ca5f25a245fa030c6530c2618447138061069a0f141e083d30022005c35786550c9a0a44659837306d61da414786b70f3e197c2108ccf06050d360308653292a004400b86130c221abca218931069a0ff43ce80930cd719ac1a2833914ed0d3600880610ca6525400b86130c221abca21826b069a1e764a883fc80c3194c71394950022005c30986110d5e09ac1e88c65028e018427a941527121e746ea93fb04c6289c19b83b311d51e760a38c6503b20f4432a918b23de467c4768009076643c427190df15111a165448013002a1a1231acafb162a29c4519422f9c5a08bc7e84559944e2afc2ac83288c57277c5138abf12aa2aaa194ca27157e2acc1d4920682a307340a8426b802202d423d8613198e195432686531542024400b814709ea18ac0d481d92a5a223c507828712a208fc194826b0f3a203ca4a8aef0c6a28b2315c293002202d423d8b3d0122467c47690f12a5a195432680110c562a7421489e7146e2c8494a8b1690cb06744324cc7802221322f0c1270bc1255605e92929263255449846af8d5e216a580d23f160133066569190997708548c84899810a226265bc291196723b41434b3d801a4ee21a1cef11eda417408c9068866f0cdc1a18269067a2cf2656c0ad014a0852655cb830c1e490a64fc293193d1f06008801703f6549c22e896d2a221f02654c6bd0b4a1f0a1efc1cb07bd329e26e872c994b2cd46e5822f1fa932861e887bc993f1d5c3668038992f15dca7c42a5930a2ab41528ab2992743dc5a680d708413246aa5855e8ef3197418584bb0ef1321e2098ab2985730ac519809313c90ca694d832929d927b64f193e313d932169868c852215230e13489e111862b0263fc4650c3a1194301856508d12bce58a8a3304ea2bca550d1a11ba925fe04381c080c30f9c145864d22a6474c550806112fd31f62588577060126164c28b09073e2b82507c9df156e289c94a8abe93ab025c04c947b13a9116e9518c9508b525864b083a7141d26ce2ee89b2941f286c1c68a0e91bf237c9d84985875a0e9c568432984aa2614357837906510e8e37d83a291bb154c46e45619c360b9c6e4412d8ac22a7409643fd87fa37fa637c5e7172d04761a5811d03ed31b66368099012e2762636ca8d012628724ddcc2b1375314e7bb8c5298d70a4c33a4c69a2e623e247bcae111ee2782168c2d120190e2e5598aaf155a0e2c558433395d22bfc1998ad698cb07643ad83ee961b2c3427b8b0a866f2af4557833715592a861f48aa103bd2dae5a9833916d52d5e329829a86870d0c19a8b5698bf18f487d80d929992db65b68aba98b70ffc0e04c5397e6106c9c685d7065930d694c88ce9857026404b89ce983f119430d4bd58c7a036414346c797aa0d366dc823b045e39c212cc27917f20a441a682590d8e095a5fcc27919b51ade0ef879f0d6d2f76148829b019a0a1a5edc3b905352f66455932497ab3a246dd82331cd12f3e0d882868d1719fc15e468582ce001a2bcc68b0af21a1205cd4e90172455244ac74511292e6e14587ac9723413c70a82391ec12e3e12a8290970b240c6864b6f84fa5132168d05105a23d825b6cab9144e542c55b489f8dae227a5b4c6a91905227e2bb889e85270f441494b658c4a47e25b1c75916c5226e499889a820f041c1c24b638eae0a6a4a4c9491eb52d6e3ad8da696b319fc15d4b4d8d8a124a47ece5702de3ada1c0c3810706) (ReplayFast.packedGroup 6 0xfc2164d44327f60b0417082c911623b6a274cc510c35020e8d68123028e467c47681d707d2020c62885930cd5020e71383d109d24e3443689d5010626bc38383c2851b26e414642cf8bee1f545a182cf28d20e543654b438bee27341cc9032962f275404683168d971b2c58b4a9184523f4a365c6cb18dd0cde8278f8d1d524004131833687770eec148820b02b92306460931515212aa6647828717aa515a458c1b3036222c2491c7310e4e2f4a458c67f11610e561ca839890e31bc443887b1124921c63788923139a43120b0c16113810e9643883a7074a2aa255fc3e505210ade35682b7031a06cc0aa8b59069e0af215bc2e902f6239c15b470380c6106ca2b858d04ba24d2315d2d122fe0974381852c85c708b4171862a874323841d0877a8e431c8455f496d81ea0334148468d92da1a3259fc619173e2ffa58bc6cb157905867cc82291fc905760b0815c863744a418d954a94c71d1c2ba4a17942e14f450d4183816a060c49d49b99372298a475c3bd11d5265e72e8eab05ce394a48dc99712352bee1498b9c95df16e41ae869914c2198448189c3111e0d746504ab3a5662d02557c359053519d614986550ce9224e149828e865f0cbc7bc446b968a11ac55648339696290c13a8b3e8d6f2acc5578a27157e20cc55e45d58d6e2ab221fcdcb087e08ba110c2210baa45a44494acf9f5638441199024956b1dfc33d4aa1a2660c1a53dc2311f1929e63878cb0846b2e4411a8e3f046e379a11ac23b046a3e32030c0611c9208dc6f64935850e24d445f47ff8ca624e23d5c0fd096e1eaa3e0c7c10ffd29de29d854f18851e662f787988ad348f42b447458e8a49f222dd10108b50ace25482b292df25bc9da4a13814a4872304c3b523010a1630482849233022c48c498983ce26224a1c0170022250a4d8c017002226c2469c0170022234a094c1e50251068e1ae81a28f331d5c65745298e6214a2291c1d70a4515a699885688e774c643cc432383d20c8a124c5010491143639d8a128567042415944338a1a326a1d5ca6717a20e94219439587560e541c98a7894732d2c2a98a42936f2dbc0ef496f873e0e4c1d68c0c820f0ae408382b687930f244b7426b84d62d9a429ca4914aa214c4e8497f812a27d23edc0951569091e12381de85ff26dc5ea42d985b21f6c17f4399872a2f1c1cc8b409293024c5a1481b812e274a142c28528491fee141829685cb0de44bf953485b339747a282651ed90b5e1728a3905ae206c75e42d785b20b5c76442e592921fec7b482e51d750e2e394838a94e351aca3686bf0d824332536c9b5070928e616d82d505ba3bda517cc1d2121253e1f1918e923b19fc15a473f923a253c7c18ec4837b06f439f90f6945b10bc855491d9de624747b74a0f88f22a124ead0f7092a18e421049bb9376133c25a8f0e87f3015c1fc403193aa00c401b8e5c93ab3b040198e528793255c1e444bd937642fc25e8f12938f42e47c58fff219635f478949bb9e2e430c25b90ca8f6b3c8486c84bd219d0846a2887b5056905b60b6858f0421137e26f84dd18b526961e989b512f5266618d836f03bd265e1e982b482bf057c4614889804a222451c45d38ba64d1a4b8cefb1e2a10d46e7496d856a19b41c2495782e605d4729406580ca29ea4aac1c90ae924c65978553147924864cc854d132d236e46d856c922b26742254433a77a2f421bdc1b103520622043c08714dd0c66a2c8319086210dc7144319a12210cc71f423986320c6c1bd886f038108b6116823885c70b94763423985c639341158fe6845b0b8c11c822d1c0924462d888e49113034c444405b80b6126247dd0cd212610d472048178cfe195a3d3c81706c114761c584ee86d71e9c1b5886d0a3a17f21bdc1c106f62d62475c2b70599238e0b78eb2918b231411148df8472387a466d0d7213212d485247ff97ca14f45ef47c18a72152c5f4479da4de443c1b046c9824e13bc39486c88e831794321463fa6b218fa397c41315fd1b263988737051d1b0e3d6822113ba17542ec81af03620ffc279468d857204840a1463f844227741b6812a8a4f0424293462b9be23e6c1198f3e8917025406f446d856e18fc3af4035806a39721c5c7310e6e1cec14743798c0623ea194ca2f05710c5e95090e117a90bf65ea90e121f50bbe471932481974a1406584aa858311b44908f8f05ca3b02121c1252321070e0c1817d0e81018611a823b1f3100e632680610ca6051c28281c300721d5c121872f12ba0b041de919f03b221b471342c180c2194c3ab8e2f0072070c0a382430e5e1d7c27a8d7123de0b02121cd0d048615dc6ea83d1054a0ef44b842c19baa0b041c58acf11e62b42121d331192d070e1e981c3048607440ac80610ca6051c28280390eae389c3de895d10d9090e0308653028e141401c875700220f140ec828b0f7a47bc376895d1baa1a94353851f0aca02d48cf916510da26ec315422f9e5646dc78e84b91e05070e0308d710ca60f4c01c87571c5e070c6c48d0d10d6257424586050c3a16f46ea86c28387018432983d3007206e63ab8011002e1ffa01cc2ef00c21d5c329803903860f048c88931232206e40a38011002e1b343468c9f0d9232b412141c380c253ac1e882ef0ca6051c28284f5045e004400b83170eae38bc93681210cae070c37683030d4a))) (q (q (ReplayFast.packedGroup 6 0x720d6c04b0631068e1f2896c83331e7c210414f811614ac43740a998e60cfc19a8bf68097012c65a804b01d602a20a6c4a9060502a60548011052611b40eb804b052602a42828135029a228c34d85fd00de01b4109813f00220b240a78289135e1d6403681d710d621645ca8337102e097c235414f809601bc036814d1146084c149893d015200440a789af027e13d40d682d70731053e0378ca2829b012c075804b196a012c149893d015204fc037806d09ea00440a7821303460a246b8814d0dba031491e8e2f0331053605481a303ae012c149813505121d6428284f5029e1a6c2fe814d00de01b4109813f002245cc4d7822f10d621643768817066e1a747a98ba117c2299c5e48bdf0ea2189498241a383ae012c14980a9026a13d40a7806f00da084c49e813f00220d0c97586dd078e03140d182d7072a2d648e2874f03d10d0e27a804b01de053c0a6813505261a6c037806d042624f42b183c7150241ec74985e51de9053e087814f11a6221c0e48b64829b177c0258293015204d409f806f00da075c00882130d3605341448d710eb20f0c4628e2f135e0cde4358817060505360eb804b052602a428281350d3617f4037806d042624f409f80110592158c1e3814d135e0c1a0a6c13f09ea26bc16b8429029a179c5f042c9866e012a124ced31fbe12ec7e9419983320f0a0a5d49d27ad02a60258011027e04d4283814b04921b2c35b85f701d60a4c164869b06860a24054836119e6392c2b188ca86c30044025813f026a141c0a582490d961adc16480eb06860a24054836105261a6c2fb8c4d0ac605821b0ca2715762aac2a68d0a86871b2c2fb83fd209d052e07592e303ca01b434d814b044a43842c785d902f213ca0a5d2e303ca075c88e814b0cfe148c440424980960b2465a82488593043c0a788d3110e189446b81c91a0d09260258249027e1adc164433780de45ca164c04b052604d40eb80ef051201bc03680eb0426196c49e8011027e4c9c00887b10592240c0cc42c98bee273419b424980960a4c075813f0d6e04d4037806d09ea0044148826f021e084c34d8249059e0b2428385f70686126ca5684cd0ac62ca21a1c5f709ea0d84a0f84db06850d8657585590c4e47041e58ae516062bf458386a10dfa26aa1a1cee7206e12ec82442c98bee143c16442cf966e0c5a164d4c702990926025806f00da03ac148826f021e084c149893d027e075c00892fb21da161c0cc83bb06520b3a0bcc1d70d3605e20f4c19918e60eaa0a6caff11e62bd20a5cb332239032655e8aad1572092451340a991be2ae2041c54d0a962962040d3750a821654194404b8192012c0408b6f261a079c07481d7010602a40a08c510e22048409181270086052c713891f13721b743718669153a19dc26a87b11bfa0d0c1f780ce8297049c09181210102323c9c693d103d206ec17f858f22fe46342b292d08153020c064804b01022dbc98680e909ea004419893e90cce389ca94814d015207ec9a8913505d60afc1ac88fb0b0a161c885836327e6141c269814b045e0a3620988e082971cbca4e8acf17e24302054c0c9009602045b780e9261a199c0a6808300224fa4713814b09c20a343ae80a910dd0a360408b6f05120fb428a886e83d302049ba8ba30b1a107a0a5c0c9009602045b780e9261a199c0a6808300224fa471381d702960a241f68515174615aa0a5d30d1336510c06790f902964c9c182414da61a1b54373897b01530df464240838192012c0408b6f261a079c07491ff1c9601149b78ab321ee08542c185850b7e199c88593750fa6315c1be837707020a244bd830528ba0d843d386b50835012e02580c90022008c9f481d70022028c0548c511b3a164c2f9404b81924684041804b0192075c008948d135e0c0c0f484e88107012c0648daf01d2075c0a0948d024e05340418d70829b0a445548e26809703246d7814d00960d741a7835905220c5c466404b829a03246d7801100960d4c1ab93270519012e0a680c91b5e0244025813701e213d40eb801105920d7c53642c9829a03246d78091009604dc07881d70022141c1b0828907da1b0c5c282c8829b03246d78091009604dc078814d09ea00441c483e5157e47a417b89a10c36240c1e093f308521c6c23c828112c52d068179035097240aa598c1e500c60092559d25126de162c62848cd8022389c46c8f770d9611e45b642c99c4e0b2446c84db08d50a36198850709ea389c9fd88d92886136c14686cb168a23345594a6d86620b2446c8b4129e22d1a51fc46d0bed227605b8a6c88db16c436886e317390326064889c87330e6423649b9802217da4d7c5b9131f0a4c36c86cd173901860308a3e8a5714ac23048df96722d4c6d28b888d6f2fcc71785068bcb05c4219446d9472463c5a040c983ae03241ac896c8297022433f8377131d031e35b80c681930044335835f25f2032433583e505120d4c149813703ae052c46f865a8297032433583ed07ca0a241af83530526075c008814b11be11b48f782cd0bc9237e22085628bcb14dc16c826914862d1c5988aad0bca342a064c66b06be1a54335828903ae237c07a80c92531237e8f7866b07ca22c616c83c90582290a335c1d712d90e861c584f28417082c31b42e1a0de237c7b6428d85c20e8478a40cf819e0a321f8c31925fe) (ReplayFast.packedGroup 6 0xfac0e042d392fe2dda066c8cf019905864e08f3b02c105d60ba804a8593073487140a38362056405142b7819e1aea11cc239065103360c880cd00950a3601f93de848b064c9689288843318cca1c404b8096293a109c01d0535012e27f801d13a2073452c8a63101a187c025801d04322742025c21314aa012c1458a488097012c522801d13a2073452c8a6310261f444088a26809700744e881cd14b2298c40987d1051a0adc52b86ab048a012a15bc28d149200744e881cd14b2298c40987d1181e289a146c01d13a2073452c8a63101a187c1098a55051608665138a41017a48a2109c21314ae00744e881cd280a20344148741144d084e00e89d1039a501440987d1101a187c40387bb0c820a34522821314924c6c4294213803a27440e69405100e1eec406861f10261f441468a451012208440587f714b208643548a510f0212741098a470df60ada109c01d0426292c6b883890fce27443638a4305921be45299243087a11349028a4c843329646b883890eb20f4400e89d1039a501440387bb101a187c40987d1051a2914404882110161fdc10c81df0dee0adc3638a430593155c52742b7803a29641098a4b1ae207641e687fd0ea2291c1e18d8714a21a8c91f8787081e18943118a41149a43ec21e844d14a63134ab4428d8ea200744e881cd043204941ab91c50d560a7414681d91ae21d641c485510dee0cac5238367033a2fba146c01d13a229244138245949200744e88a59019e09140868a46844f1bb435286a70a3d086610c8a570a06089c52a8631149a00444e8821914ae1d34146926a844f086452b86210e6e1d2c416880f0fda00744e8822709b24554528840f24e613d4a71428d80d2289a10cc2190106293a10cc01d13a218841468a5504323422146ca59003a27443188a4d017e18cc52081cd0c421d1c99b8599081e1d0c5284227949a18c452a8621039a341a10cc5e7144d084e10989d10a9e1d1c0e68573101a20a451387411ae2295a109c54f003a27440e6838923ea1c8c798420b8ea240a20f4d299064d075e7a889b68357278403381d7158202f40d541d783ae27840e6806715ba1d44a02926b15aa4a8440587f70fba2b34033840f087248fc2ef89cd15b2509c282829b0eb20d7c37941d785162b44556898528f5074e07180bb093106b63b780de83570734071861f101a298c57041a384ba096c33986ac8343509487b418591560bba0aec2d3274d03d630285bd2316002c99080f523a619547258cb507ae194c319800902ba0df4333831882bb392c1eb80b7051e066471340f5a3de03c600e8aae80b736a402d822681db003400a807080a7014c06d40eb89b632fa074cb0115c9039e7089025086a4072066c0cd1caa24fa066cef31d1e05c483a40cba886236407940c9923a0ca40ac870101020e12055d22722de227200fc1d3003d029e1d28c2d07622a1a050ce41219a10bc857406f937612f2036c42f1d35012ea3d8a48808b4cd45ba40218b92086200ec2930042012c07780a1009601bc036801d03ae06ac02292a7077203ac148826f021e18dc4ba893d11ce43c400d8b17014e4bec45740a7915e102c7259470808b012c0eb801d01420044022840b1c964bec2c3858b0c6e03ac49e88e7065221c2022c7bd009603ac03681d7003a01bc0d580a10022029c0a281270089029e025806f00da007409a893d030a18dc417842911490286025801d0266028407380ed030202da050c04b026600740eb80a106b203ac148820b03810286025806d03ae007403781ab026604fc07583e5038218dc41785930b161e74205934711f1012e00e80a12322012c2d0949128ed028600e80c910ce075c008833106ba0d6433580a70156028492880f5019a438427a813702ba03a4078829112b605540ad82ff229a068417c80cb08f20a3439790c12176424478a90c90806231a0d0c011019200741ac866b014e02ac05081d701ea03340ae813701d2256c8d0830511760ada07ac0c906b200740d0866a819303d4064804b803a46440a3804b0b264f42064c0f5003a075c06480a7014203349ad815d016e075c00e80c9014e03d405080cd026e03a407886ad12b605540ad87a5034614141af8357094e0a4448e82cf0e05068e00e80a70142055459881fb0156494400882c1139a232c23c8ad682bb075c00e80c9014e03d4050815d019903d600e80f5034302aca48415d826e23c207ac1d701ea032447640cd91421fcc42840c9803a075c07a81a306f5012e00e81d703410076149801d0043004444d401d803a01bc8b98020808b23e491384208043008402581d7028a049c090801d00de01b400888f901de108464e85d30b06164c4448b3e8043007402581d7026600841a78359019209bc066888b021e0574167804511f2392c20585830b0a161c2df919718aa0a1c39e83c1060903260bc8020814731541434021803a0084037804b051231a4137810f0266222c0ae80cd0096011424b917f0a4e1e74554402181460074077801d222204cc198804b03ae004407581c105222afc1a980b725c2057432d891d05b21b2c03580c90ae200847f1417986b20a42051c35f052101169d48583193a4ea4246858d0b1e05e4364401d8096051c0eb801d06b225b46d781ac803b012c0eb91e9016e06b400e804524a2028c450401d8096)) (q (ReplayFast.packedGroup 6 0x3e6a0dcd11d06462fca0c3c38912ae064402541218b72018c2ed842109c2107c6d581e50db21ce40f786611a6618f43d640f3991e2f54a428aa881b7184c43f851e818b10d471c408785360a443198286810b25bc5e680f307360e9c5e3405d9ae20a6a017c1d1003a0f4c0ac802f00ba02140a186ad028a0fdc1af86d30426005c45c86310c66446c06d408580ba00bc00e8017010a051c0fe802f010a016c0a34085805e031402e81b7010a07445eb8159003a04cc8f288971862021c1c3828701fe22ca043c02f010a04cc44b8087076a30c402e801d002e0a6c5c78798810f04cc00e80171c86021c95140c5810a017401783b72a720d748778306810b0174017815907a6074400e86df028e021409092a6810b01740e8802f0dbe05140a38bd7036e16cc0ac83d3003a005c5188a6125ee1a64620889f018a446c319825a80bb00bc0e88bd707a601740a2814726aa1bc48bd81b7010a061c0dc92a70eae15dc68641c3845208dc12441b983a200bc5eb805d0de245ec0a281b7010a051c0c388230425061e00e8017010f00f465693b2810b0564a6c818680bb00bc0ac805d02661ab404380850dd60e1c1c1827b157d0216043805d02661ab40ac83d30d9e1b6c0dc8973010a264c1ae8d0c810b021419341b980ba00740e8815907a6048601e8566810f0074017835f002e021c2ca85870cca30143ab8212810f074402e801d005e2f5c1ae80ed05710176043835d00b9021e1af801d053600bc27586eb2a9e04841af835d03a22f5c0ac875712360e1c1488255138616ec18c405d87a61ef202dc35f0425014e00e8296805f0174282815907a6074400e81c300a600bc02d80871922157c1da8707248632ac22c845f254214444bd850d0cf60a6a043c01d00a6021c95080ff00ba016c0e88053010e157c383801d0a0a00bc92184572542070c0ac83d3042a06e41ab812527e22b0c2a84215803a005c2c38665096225ac248866683730f4c02e805b03a2014c043855f0e0e4a8400e8505005e490c49494d90b120ca424881df003a145414b408780b601742af80530a0a05640e883d313e218e42c78c8f1c5e007402e802f002e1c1c92195370a2225ec22c84ad065208541db92a700860c1a02dc01d03a2141402e8053005e05641e9818b212a0634ab6836125a20ed4043805b191e27c47178d5e80b7007445b81d106c2141400b92a1050a45043fc858d0c16181c9f8805b03710a1645b89d5092655e43fd4087a5a20a1414c8a5f010d0a669ca91630e664504249428587a64d944f8402f82b20f4c254802f06c2129c8c68707170648ac2c789f1125100be25483d3005e157c28c8387092e021c4f880070b1a50944ea408789260a1424a405380ba14140e8801d010e12a414c805319210a66254815903160d8445b84a7083a1c1c5c189292455014e0438299036e1414254805d003a05641e981d1005e0e1c44c85f112f6464413d80528533141402e83d303a236244ce408780ba070c0ac83d303a2021c256893d11ce048414c83d302b2138c1da83b70566157c38392432202362443442b382b255b4713408780ba00740e1850502b20f4c0e881b7010e062cab688b71276107401e8e26810f01742af808724850a660c6845b2486157a0e1c01d0dc6143c0e141b9803a0a6202ec1d1003a005c02e84ad195a208c0dc81c3802e0acc14d41b9803a005c0e8805d095a32b4411815907a6199c95381b90535061e518838680bb007402e80d901fe00740c3805d01b2143c14b418780ba1d5c28780d9111d01760ac83d303a201740c5818d015a02941da818703860f4c00e84a511da0fdc4c88052894b1d5c282801d002e1b5414880d50c6609fc20e86131365070e00e86e9066623b20c3c01d03a2056402e818d076a0a6a02ec01d00ba0ed414d85050aba01740c393090386007400b86110c261dfc3ab83b7076a06dc1e987bd0ca61da4376836f027e32e49ce8c5905210ace368864e838755bc25284a7056616542c38527138645ba02ec1d102b2062402e850501aa10745f181c3003a07440ac8189015a0f4c29141c3827e14aa02ec1d102b206240528be3036e0f4c00e81c300a60174476852b8dd2389a293c4a505661654a1245158d4a1a9c39883d30a0a147c2b287830abe07444f88515192a141435386d5003a1a9428f855f07a61cc42b281d10f0627c428a8b830eae143c35583b710d20ca400685238ace23b228ac6051252474c48a450f86be03e2274d02d20de1af483844d991fa3cca11cc4b1047113562db88e489a7007425584a501da1fca25ecad715a600744f092e9039a12f42b788090fca2ab404b8648897b152456b44bb98ca0a5224dc65919d9123605e846b8e9a140c034924c880745ec9aa89be87fb12041ebd53f1b1217fc9ae83d18b721d921e5c1b7127600f45e543bb91f24ea418c405b991e4a8402d43aba23600f49468071011e07441fb42538036002c12988be874b16fc9b74399898605cc08943958b72499ca1c898b25f10e1600e829480e3007403843819c9600e207ac00b01ea4a621bed10902250cce01e93c9223620142b3428f851e066214cc039053102a6054833286cf2cd44e44361802e003400a8d8b11210d0e270886c867f43ec5ea863d12ee323a19bcc5301810c9e7a8828503bd0bb637082ec85df) (q (ReplayFast.packedGroup 6 0x17c614989448bcb0a4c44c43cb85260f2a147c293051d0d0e149834287fb0a4c1fe43d785260f5a1e8c29307a1100e149840283af0a4c0eb41998526066211cc2930471032614980c88bc30a4c48e45d9852626620c1c29303050b9614982e4848f0a4c12342218526088226fc29309bd174e14986c887070a4c1c145cd852617822e5c2930d091706149895a8b4f0a4c49d436b85260daa2d1c293151116861498a9c8b330a4c33f45938526248a0c0c2930301162e149898c8b130a4c4df458585262f4a2bbc2930c95138e14984e28ad70a4c59d4569852624f22b3c2931329156614989bc8a9b0a4c4bd4549852627722a0c2931295017e149805e82530a4c094452b85261ef20dac2930369001e14980068a4f0a4c3cf452385261da2288c2930a211466149875e8a2b0a4c39c450f85261cb2277c2930dc913b6149866889d70a4c33344d58526195a266c2930bf9132e14985cc898f0a4c2e044c18526168a25dc2930aed12c6149856a894b0a4c2b34495852643c2248c2930981121614984b087ef0a4c1fb41df8526077a0e0c2930381119e14094b288bf0a4c4cf41b3852649bc35481b312950846149821122223d3222dc0590b8d11663b3953c886710cc29f914e880b154c0e492612292360a1eac4cd080909c61ea91c504e24bc21eac3571ae211621bacd0d12b90d5e13886ab06ae0a4c3ac83d504e2557c3de885886af0dd401783bc84e30a4c71791c506ae09c40ec8d7127360bc442c8569051628fa138c2930d560abc8e28357003a005c109875704e20bcc22f42719c5e09c410d829084e3116c8e282131c5e38643ab801d002e0abc34782710645117e37687390ec50116540804488b7471417884598d560d5c00e829b0ca619ea022c04b10c2011221fc671003d0e5614981d1126d0cce1498332860b0a4c1ca4301898a131c78b401f860a007c180440589963c5a063c293018d0ffe140923284b70a4c12d4369803e47ba169cc6d05a6012a19fc78d1032126a17cc5b90ffe09c428842f589b64dc2175c01f22210ac600f9106852f0a5c0b981711d250a5e471907a82cf43841488087062e4ff20a5c1d5031103d63a888da81e30a5c1b484cf096e4342075ce9702de4172063c9452249008e9ef88f8803f007c20282f505d60be465a80f51c96008c72582f905ea101400f91a1196a0074078835b01d60ffc6e980c71c4a3874268814a81d70bd4202801f234232d472580ea81e30a6c075c6532886031e0b78dc0804738447148e411c3e38241b2880122ae057200fc2f50b7a008c00f91a12316092c004837b1c96019c30d93652a5a107c662401fa3420bd4011801f0b7a03d48c5800903a20a64063864d0caa0d64043831f064e2b7a063d2270c2e0a5414d8d150c29007e8d0802300ce0bd400f402385ea03d40638e4b00ce16f401186530632389c1ac8293052203cc2708c630ed1008e00e85bd018e1864301860100464d7c8c5800905ea03d472580670632389c14a829b05260fb419f841e818f0bd472580f5018e0ac42c780f10c22462c006800b0012019c2de81e30ca6193432a82930632389c147841f0dfe059c0bc80d90ccd031e0788e4b05ea03d4033851f018e194c71385db17aa05e2063c0f10c22557c22c80f10a3e078c2de82710022392c8c5800905ea019c17582f928860c64713841d1efe03ac21f84f506620d641ae8951018d10fe27a8067066201a421f83591351116672580f10b7a25e4033851f08af176c7134405880a32d48c5804712e110169a082f506b603d432985cb09aa2f721ffc5f706b6441a18ec31d13b90f4e1e988d0864f163c1578224836706cc19340d3899a034a1e9c54914ed0eae30291d287471b146494383994e2a721b5c5bf18910c9e0d283fe85df0e6c1d1425b9132096a139cc2b00961f6c4ef41f19f1a2d247c040f581ea462a0e1d4ed297506f63d08272834313bc27685d7083d020e02580830aa62e2a044c29323a609e45a88bf90522022418e82ee8337370470482631bcd04b65e08ea681970ef406540d388ce1012058c583081616342c1861703420c9c058863921ee034c0d481b1092610542e785db03e206f424b85c50b26163c2c68583090a190432a915302d624e455a84f526ca4a34241869906d60afc94686b90ace0a4401384bb0d8e0bc409688ef03860dfc474819a83871cd40cd412da98e1c1409681c3197a2a447be41c38706350c0e1956287073d847ab83831f2104b60968f6118ee3d5c7be83839d8e1de479e412d90fa21d41318fee816318e487b80d30362124c20a81f1037a160c2329323016211a49af865501da04b2193c639092607c40d085d7037a125c2c782950caa0eac193419b86fe066c232912515890dfe1bf8f8d0b4e3de21bfc5a90b5e42420cdcf8d1e8a3e140cd85ea864f18e424984150832195431d81bd0b1a160c30e84830aba00bc54441a18c7243dc0698493082a10642ed81f1092e163c0d083270362171c076813f05220f941ac954d12e60ae41bf804f186a15c441943278c7243dc0db81a9092610541934361a5ce0382193c50702890ace1b783068533257c240837a834318e42c6860f03410a5e1b487b4850b00f4077951c82eb099c0ba425580ae01c2124c653003a4d3a10ac03d2a3501b66e0806d1d5107f68048eb504c6) (ReplayFast.packedGroup 6 0xd0662b856886770afc2954277a64e09ae326867484b707541ed420186b61592097cd8922d504a609482f90ac104a66ee938f1b8d04362ed806302510236535878480b704bc00889d7039a023402d810d151e1a7c54b8c8d151904be0868a8f00b600744eb8a9709f609ac025408d825e0234541412f8b12016a086c08d1506043402d808d0f462a0a046c08d0402016a03dc60504b5016e03d827700b62a52046c01d13ad01ee03d8a951ae207643ac8a33003a275c0e6827715261d44097884914b62a2c950808d0a0a116213bca950022275c0e6807b14660cec6b8828b06ae296c53980bd040e166c54790e309f21db430f87a1101a09dc38f85748677004403489d680f701ec541804b152e0e9c4a7407b95060cec54a84f900f62a3a19dca83066244c43e7880f0aa109ae54994e3101a204c41487d10c861c64541826b1ae20e249388a8c84d72324519420184d60804549426b839a0a2c519848d14b508063a6801d13ae140c961880d10524b52086c33107b201ec54a833b068229cc53285030d6a0434135947a80f70f6400e8017024e1aa4282926f090e1d5c3778c830cc61d8c61485ef0c5a08040ef826b0dfe01ec9034589868a28ca243ca93003a275c2a888130fa219f400e89d7024e0f643a9882704d6121c3f08a73067228ca2a8c7bf09fe2a320d2c1a51add153687781468a8f28ec51a89cf0a1b0734842437190d616e410c41d794562ab44f08add15c2225456d408d892e03cc04681d722fe0dc4286453f83b2049463c44ef896a4cf222cc127028910b60d691dc831f1bb44ae86ab031d0d863a68360885710ac74f842d1b89115e008801711110e8e22e841e87071734283435ba1be158a1aac303076e135217fc03705fd0c6e18d87d686a30e0c2d084ef121a137448b431b8aa614fc51243119236176426542ff924e1e3c8b687890fde0b9c344955d0a8e444a17cc2db18c1087636e845883a7074c265801b043a166213dc12b0071095e33282f10d2d04ae0958222843b09ec12b420984de043c18841d384fa50f20d1c0fd1395060e07e81d280bf017c112416da7e2049401e8182818f25742c440558ca6031c03f85b90022005c02a8c830ffe1a9435386a90c0636bc1d183ba80ab1d5c03f86cd0a2a05b42dc861d00aa0a2c104803d034609c497041a38022005c9ef80da80ab031c00880170eae01fc366851502da0be42dc861d0a3e223c104803d0b8e446c0768055043a068c22e420980fe16e43ab86cd0a2a18740b680c70a3e36bc22b803882db01fc36680cb8cc2148a063caef00ff36bc32987570022005c03f847b0c22089c309877f180a148c06380cb136a53b410480110eae089c09f8291010e125c4a940cb818e004400b807f0c22184c3bf864d0eae194c602847b0bba032c148849702da1174573416d8bba163c04781d10a0a072a065c7570ca601fc1048226818f00443ab865300fe089c30880170c26301409f847b1102389a03fc65300fe031c0b682ff01960d6c1a89365003e004433b864a8197194c03f80c700220c6c05a802f234253b4065431b8ca6082403f42ff8ca601fc0638011116e1934291854d0d520fc2104c3e51ae101fe00888b70c9a1d5c03f416d8c9a194c3ab8011041222dc0b6807f92ba1bc42c4807f007105b600882091b1622dc3268757090a194c063864f02da246c15d855106aa0dbc18d829105fe4d9420f8e268c9f19343ab801106a20d6c9b2864f0d5222a2327c2470c97059c71342098eae194c113835d002219343ab8209167a09c448d42098022005c30886130efe148c3ab864d090a1204047827104122812324c2390599191e9c393a911f516ce2d984bb03dd12de16d80fd096e4c1a31dc1d90fe518e649992a88c6f164c313d4390a224c9a2fac51126b9122e24885f4880b1084247849487b705641da818c873f1af4934884e85cb0b9423441d3806e35e20bec03d02fa12920e5c007083905ae0e9801d13fa1014198835f06ba2eac5d081cb02d60f6c1cf8b3882d700744fe81d3080a2b24034835f17560cc43e7880f0ee220545d986270c6e2ee43ab816b08261d5427c8bb503662974245922f1762437c5db46378f9a20a47db4627803a27f40e9840506be2eac56487cf0ee220545d987cd105218843188bb90bce191a202c1d31592189c27a84051756104c19c8271174d101600e89fd03a6189c2828bb509ea35c43ac81d9167209c414a8ba70fd62ecc3188639175218dca728a5d080a2ef231cc38903a61d6400e89fd01f229745de809310ca054231bcba715922e8419a8b3903da00744fe80691752146414f82111c19189e0e982910eb200740a382950ca61bc437992fb284e23e230ac12722451016049840483a700744fe81d3176602fc5dd801d13fa07342358ac883a72eec2818bbb003a27f43a692c3101a20a40e98bb91f6e2b220e9c631003a27f45dd874d2586203430f81cd159201a43ef840f03a5110e51b8aff08862c82078c61501e23c6c78b461984c6093230ac0f10f6a3c5c25a8f188c17259c30586150d7a2efca4546159f1e098c5df90028c173e341318bbf20010c7609f8cb50453531c18e8229046e3f7218eca7b1e6901fe892807d80fa01fc2b4429385260c7217cc29305f1181e14989408bff0a4c345446d852611b22fec293147d))))) (q (q (q (ReplayFast.packedGroup 6 0x89c2d086a5063a085418782e4825707e4329828b041202c427a812b25c20c74326801d01da32d410c412b841207e428394b5003a0ccc00b813502561ada10cc3e9043213541d9891a84330c0c12f81aa83fb47743b782c882570a2c1f480570256087c91d8b9b0c020cac2c1936522d214941d041f9841217f4197801d016213d40fe8295066603b41f482c503f221641b8895d12360b2c5e7838683f30b5c0fc8218865f18148e9834085af32d43d842c5852a446c1ec8cb526420b1419787b103f332d413489cd0062259c7c682d72002098c2d681f90d2627bc5a3878f145e32c43ec8716865f21644ae82cb04521ec40d542c58f62086401890cd20a23e3c35c82370b52047210ecf17204e0b141684219939a43320fec01d052a082488d80ed07d20f6465a80b1057e0c0c1ad83b90766240c30d9227057a21649908219043a07f423b84970c8d086607685bb00820fe410c88be83fb07f4365801d01da240c15e83090c36119488d9321066632d4058948b0c160cbc04b8347046e1ee453f8ec083fb186c232801d196a02c427a81fd11de3e348668f1504524f941fc909083fb007488d93210c360a541998cb5016207f416b869308ee087216bc26f1d523e3478a9001295642ea10ec01d01da240c15e861b052a0ccc24186030a0e1adc35a846704fe077c48985688413007465a80b105ae0c1c2478d7118ca17dc30d89cd08ca446c18382d709d23e348668f15041208a41fc92e516a228bc16c93e484132b744f08a7915c1036e3298ab4819716e40a440b18b7218dc1eb864d0022005c308813f0b7208243578135027633cc10e80b101da446c33a86d90d9a1414288850f0976036c1ba8c9d00b2032c22686c70b45032e00880170caa074c23d8477111e032ca6b862b285a4b442ce944e81970c5c95085d70a2902c61048cf3043a0f44065851f26ba02c41ce40cb8cbe032a1e8c13b043a082402c83f707a2197c330887287a3004400b851f01b632fc82b439d95ce1282104c0570b7204fc2208209073a1c9c2fa439d80ae4b942dc813f0882082497d839d07a21b34288827102424b84950827f0ad224640478c6709050e7602b85b9027e1104104839c888307942c782250b2a199462e43d18d2a0c9c348439d8b7218741e8934a85cb004409a813b01da1024033850500aa157c25383b10ce20b941ce43b18022121c2148ab916162c844f3874721cd0eb61c4860b08a10d5628d84dd0a45092e3ab8ebf12ba0d5c187421580220c7488d840909ea180c53784610496160c2dc8215067e1d5c138867b06aa50b4139856086ab18c4008911b08c203b429085650f6225cc1aa81aa867f004410a8603223611845378135027613d419f815b285a15a41fb84052726141c06c84f30f621ca414892130ba90cfe008809704e6259a144c4e7138a53720e9c4bb2a49052e9a38c8f007102664a489fe812b154404a809913dd025e55e809712622cbc51e814b165600444f5815182a249840ce877d1011052e5978097147a072455e4097812e2c1c1d68b2e812f2cbc0a58b130a9e1d1c0e9801d16562af44f5809721ce456c65888090fca10d4238414b82962cac0e9c1d316b60e243ad80f915f200444f581cd165e1bec4d18b1e82972cbc0ea83b115960a244f581cd0bda110458f854b067e0e240a54441957a056422045ed839a2af446b8091015a02946568745163203644a381c108832be40ad839b25622c9a1d8cabd23e62be41d8862500323cc404885370c110eb6325865687271d1ca3a41d383a60cc45838f590825074e0e983e5051600444f5835906a62c7c2208b270a720eb20e9c1d505160f943ad835906a62be41348aed053e2af41c98acb2026074c2f643ad957a0f941458b2f039a2c7c1ac835304d2508c22083ad164e1be47ac92528caf2c7c327c54b240d192e59783a715790ec600e89ea83930ec40e4855323da1c8c95a46498ca611e41b48038841308246fa4635828e4bac378462d8792064416c804a87a70f94644439d93ca2c541e98b0f039a1be41ce45f3832222c22f6c26f04822afc7fa42ed8b7e0bb2247c2d7060e35c413441bd837a1db217ccaa5130d02a641582d105f2382c0544035806a00ec0198e9688431a9c2f684b2806b00d47bc40d781ae123c05884208bdf1d5c1134311857e0c4412f45c78c6618c4a0c43f1815a012219fd1ed0e46268a0a4caa10d29048e2278b4c80430cfc49340038f521e4c18582311932000c010403f8a06029a011c1d90046048c0a24023828e171c0ec8c651ae2008c2f7814703b200742f9402398ca35c400e803f029217dc011414983b205248a381231c960fc2011c5c3004517ce0d284a4807f00fc0a345ef9c8617bc0a388b5034a17dc0208495164623e464782288bdf35c46328147003a446c94685f7120a1dec86245dd85e234722ecc5b723c51626370935c824b04949d745158a2a474c2f2932104fa30240e045619d2e3aa49c48427284e3a6a04ac095012e012a2a8c05b1036012a276c653293512462f991690921122e276848a8a9338f451690c882130424a1744fb9e26413485f8e3d219232a4865448d857e192416b44879bc218d2053c0a70f950ade16b8307056e09a21edc95127410c6e034831a841f0dbc107435b8ca617f2110c54902b608821abc5052319) (ReplayFast.packedGroup 6 0x23946fe41098582283a071c41b083a163ca8940dd8b9e46ca04cc01d053603745c68b8701c6012c27b809907720ed45a38b61072e2e6204cc0dd171a2e1c071804b09ee00744fb8d71172e1a7c8ee880b100e1fdc3fe809916f204242ae8b931732127c27b854b02ed04266b88b97170e03745c6825b140a2d840ad87f51725026606e8b8d1ae22e5c34f801d13ee07345c3846517320264646919b140a0644198919102ae4eb2071c61b173200744fb81c501ba2e34930880b101a204c3fb861f0fa248b45b8816d172e04240cf811f01c62d540338507225d05b693088130fa248b45b880dd171a2e1c27b8d7102fa05b2084c0dd171a2e1c2a28b9309ee1a7c33c84d710ae12745b09243089a4f045c040dd973203742a58b8681bb2e1c5cc80dd02120cc406e804b0e8e00744fb81cd09fe15d440388130f761f449168b71037a2d1c0b681ad1ae22d540ce8b96837b07341d78681282104260258b99037a2dc45c3810906be0d645cb9445168d04263a3801d13ee073427f85752096201c28287bb172e51149ea8b47035a2d5206ec01d13ee073406e833102122dc41af8353172e2d549ea8b8681bb074400e89f7039a049c0a29191170e13d428280670fd22e5c216880d0122187c07180bb0d5a2d8455d839710c603745aa41bd8aa604220d6d11d053a0aac9648b6082db2d1c13a83b316c1042695984ff170d037606e8b4717b62d1c5c381a706f62aec0e882af04e2239c3568b9702b604245b08b930fea2e34060840f0fbd02665cc85650f06073429b87470ae620244108099172e35c4a75802f07122d1c5b086fb0aad02660e680dd03aa02645a38359077225cc0b68b5527aa067619e8aba813314040ea89ad072e2d545b0835302da208a04ac551012a02620cbc2d1043a0b749e54195892e0e120bec6810a2d05e60c581bf0152467a08dc1b1003a0a6c04386550c9a0c7c193808e81d30d3c1ae8359066200740bc80e9190e104c4f98b4f10c62dca074c179069e0d741ac833103a2007408d90950a6e05f407489e3140e28642f485811082203c1df40e982fa074408d90950a6e4a9c048801d02b205e41a7835d06b20cc40ca874d23ba0d84216880b017601a43fb883d092a2b949db842f01d1065604b8069039e06b42b7417d83a2046c84a853702f20cc4959411b823605e40be411b833a05e41a783590662007408d819515ca01a45034195803a1a840ca89e30bd21d349ed93b7032e210441c883b101e1ebc3cd856d062a14dc1158961142e50b4048826c832b01a40e68aff27aa2c2208dc19d02f20d3c1ac8331003a1d340de89e31416281c43c85e90d4236949db93db13f6210441c8843032e065440787c50f5e1eec3ca8313062a0efc21d8439023608f41518205041a14dc2d7803b081e0fcc62f8a110822285409381fd010e00744af838924ba286a0fec40102f20d7415f81d102d2179412e8c7b2a121dd408882c51dfd06f63a681fd24d606f44318ba5059e2fd20decac7059e2bf20cec179069e0d741ac801d012e05f450c8069037a025c50c8c0b033a073c88f82cf184106f600e8a190c3e203414492c2833b2eb422a82c9017a09040de417d8662104a0bcc35d03a2007403582c702fa013c27f8503182e0d641ae84f5184e0d3c0e8885d003a0d74510833122621f1c3dd87cf0ee2212c29b838d06ba007403383590912037c048942d02f202ec14d80870c6608fc0ce8fa3189d046e150811b0625067605d819d20e60a1a163c4f503a21fcc02742c5880204fc4b84293895a17820bed09502fa4a9a0e7c1cf039a2862144c7550e15000e1638002849712d417f42278c62115a10cc6530c7108560d78292811318140444135803a04d2095c7310255053e2c5814e820b04141444209856215320fcc0110b8d061e00e8016827714dc0c3413583520f2a095c729068503b621589a681b703bc19940b1878a07e41e040a9825602a400e8b568153086418e812b05220824008864d027608640d580db0caa02a4076813f0162019c27a81350a0a089ca5a85a1076106ae88d80ed007a4a342528ae3117d04d604b8011196a446c3d881ab060e0eb418140db843204fc35b40a9903a0864104801101da1954326812b052209bc087813f196a02c427a82c5026a16542c3848501b61abc18187d501522cd45f2826915ae2f445e18a01168a0e9c2f483de826b082400880ed058a207410c813502761954095813f196a02c410a824b0596141c113855e84971954008829109ea1cc4300895d0e12216c28a80870a6e158c2af8299076e0dbc3ea80a906cd0856104801101da0b1440e853704321954326812b027e32d405884f5042a14145f982cb0e0e135418187d511d602141de8b411391085610c8209002203b432a813f196a02c42838227042a092a165c2090a46004407682c5043204fc65a80b10a0a1ac428f844b063a0cfa162c6550c9a130425583550b410866104801102560a4413f85690c9a04fc02b86550162031c88d8b51027603b410c8507058a125c95083172a76180ca7381b90c26053a162cf77066e0e0c29485588433137c28342098256084a0fcc36f060504ae09f812a81f30fa4a7280f909960aec32685872871063e76082371e2904ae0fc864d0ca60a2c00e80ed04120fa465a80b102561414376818f12ba)) (q (ReplayFast.packedGroup 6 0x7400b84630ca646143188049093202541e28983078e0d3c20c8166812b04c48c2804906f2022c3018463012a0114a214095836218c424c861311fe1c7420c89a50a0d023e0409175011e195432684bb0b11023e040917509ea0da4003801b0662194c04789830c0a31541bb801f059a033c1708a84811f02040d8952d0036007432680871eee2594040917509ea0da4003801b066200746d781312612023c0f8809507120f141e0898305ee05940518c8718ea237409640a3852209bc051812d0636066a051cc4d138d02564b480a707b630f42f4804b052e3c52047c00700360d741e280cf12d1021607981be810300fc9b2865306d2001c00d8331010a13d409e808104e20d74370805f078a0422042c03f0ca648c418c4081807e001c00d8331003a13d427580bb010209cc04b836113d9020600d8653007e4d9409e83690522021423c4073892e0a4201fc0730ca60da400d803f09d60a4413f8478807f0c6423e81311b5e2f2c309861106d2001c00d86550c9a020423c8089110203344b480cf06ba00fa040c31908fa04c41b4801d002e47a41e0835d242a020444080870a263ba41b988931895020600e801709e242a462583fa80e7184c3088653000e006c00e801707b61954326807317960c64098952d01022204043808f07820dcc44984b0811f387c837843720d5020600e801712d213c485491e906ba2c8a03dc47d037d01ce00d8331000e0a44275827f075613d41ed86130ca60da400e801708a201cc8f483c107a60bdc1748be718821cc425980f309b6110c2b1806e80e70b64a869442800f194c00d81d1000e01ec040936501d20da414886550c9a021423c81bf054a12f42dd840d12d200340398310810b09fc473805e810301ec0ad815902aa0da400d80e91b120ef404282bb010201542af819081034d948d9812f059a0b8425e407b800e020410681590c22315400d81d100f6046c0049172810300740e880170ca602040e084eb195a4e2c23e83188103193432a801b05220da40e883ab04fe020424284c1015e24d2040c00700360a4413f80811796035495086530c9a147c1ce85068103194c32686550c26184400e801707161734317400786d2074400d801d002e02043088613052219543268095000e0a3c04781b717960eacaad829901a203cc26d80a3015f0fc4056847d0315028e0128935186e0dbc1de408f83a2125404781ca812b06c40ab80a31102043409883f0811f54b40e0847708f64e2a040c01b0522195432681d11b124d940408423083606d4aa784e1011d02060e884970c06393c003840480f736bc23e85970315006e2cf807b015e07641f283590eb60d4c04090eb003a0d7c10582cd037a4754025828b0c7e006c09f84f50662194c0fe8721012d01ee00d8137015e0d6404090eb07ca0a2c0ec807b05b1006e1ac808121d60a2c1f2875b06a60d7c0ec801d002e025405988a102862f2c3f98013003608543268653044e123464089250a2502ce0ec835f06a60d641f2808121d601ac057828b0eb6007488d84a5186a06c4326848d124901ae00e806a812b0d6404090eb07ca0d4c1af801d00d602cc0578359010243ac14583e50eb60d7c0ec801d0c9a194c064814317960854246892504d2025428981ac81930f940f440b3815e0d6404090eb07ca0d4c1af81d9003a069c1bd954f05260b340f4820a815f0d6404090eb05160f941a9835f03b2007405780b311aa02d445b8135043e0324166892503f212f2059c0af06b20204875828b07ca0d4c1af81d9003a02cc0cf8b3d08ba256488287f3044e087c34682cd124a38ec64040b3803a005c65680a52a9e4f7c059820d8ca606fa057c35901020a2c1f2875b06a60d7c0ec801d09ea04fc09b84c70b4e02bc14c801d098e02bc04890eb002e251c06482cd04d206b405982210c9107f6a4f854305c608b40b784d90466371a040c3e506b20d4c1af801d01020bac01e813f03d207f4035c20b00d61cfa105c26911ea2ab20fec35f06b207f20f4c28b03d107f63ad864d0ad507a6175873b05b102061b48081001a0f943ad835906a60d7c198801d009207a4326891b06d60b320f4c28b04d20124004821f0016194c984819111ee07a40418ee881030a2c1a98009043e00341f2875b06b20d7c00e80912342020431d84f50c9a194c48d859f059a09a423c81ac81034684048828b06a6002410f800d07ca0d641af81d9003a141c027917517960204346857104d206b40fcc6530a2506b64f081ad158101ce17b8073025d06f60de851883132cb40fe8213165a2c740c48b250a7200744f481cd1ae2025c42a88091042082c77c4189803a27a40fc8a3b039a074458e815b165a152c3a3820d140a06242ae809116220e4c40487e5043a2c146b880970132140446d846f05de02ec21e8af70a82552210ec01d13d207e451d81cd165a056c1068a050aba2c441c988130fa21c6455d420d965a07f61c4820d03fa2c12106c389163a07e451d854b003a27a40e683b507722bdc56e86fb0d0213fc92941fd963a193c59641f9965a00744f48abb02a3154c0a841cf96160d1461940db91f204fc713405d81b601720dfc8f90152389a0dec2b503f217820d6c0bd06c1067e2f8928c833b183417d414da6e205320bec7591d7d05de118809682db08dc04b411f846a) (ReplayFast.packedGroup 6 0x1f682586f114e243140bb8fd880ef01f494640518b2616e4313400f8b76102c720923108fa003c6e784cf1c79003e91880070252003c047847d08e6014403b8dcf1c7a045c71c40779c6e37341258e3480a348c423f8029000e04a400785ad03ee1e3c047847d08e6119427a80511c6e37340b89385125e383c13192851c0e4854302884517b101460038e3d1b9e01dc01481290b5a07dc3c788030ed645b43c487e302e2026c9c28e11250a1424222855b0e1a49aa007d23108fe00a40038129011e11f423985bb1bca371c6f88ded00ee05c408b84cf1bd202546f791d90012003400793011bc601442e891b30dc60ffc1a840519bca0fd46eb81dd00a24b5c07d8ddb250a48545ec409588fa37b46e384cf000e177c0f8917309b600340a68ad6811f48c423f8dc081170c1c18183b3264902263788a71032e09a202ec6050ffe45ba024ca610ffe2e1201fd4d1007e424c2648efa805f22d41944019853602041388089005e1d4400c89f5039a0a5455c8849059e2dfa00cc089005e35c41c481d9002e020402e8c19141a0734908853d0a6e153c609942d0092056c0488cad0e8a00640e0809518210176044808104e235c41c4805d180e28240e692110a7a14dc600942d01221dcc574405d86be02240408d710712005c0458b2113ce484429e8537090e2c6ca1680ad014a017465d408b811253ac0408d710712022c5f28a01242207343b985370f820244a16408b86be00bca7582711ae207640f68335053e084447685e12019022604080891ae207643ac89d9052a1d441388a75079a0e2455192110a6e0f8c219808b078629f46c386fb15361a8c2fc86210c462a6406c844d08be0bf40b18f510a59022e90a9217087a080c54c4089852a02240b48d71071202045c58a232412024c1f1843324364a3c61d4089811202040e48ab8811302042a981c913ea179c658408181022a7c00e8a1f188e05445c340818112311c3a3801d143e07340458c4529d62f84040861b005e14dc138855d182a15cc6018c3f100e1eec0f0408b988e1d1c00e8a1f0a064b0c40388090f76208462380810c3614dc04c855d011630fc41186f9182a211c1cd912d17c21c5414e83b9087d02260448c248117311c3a380810a6e007450f89b1012232b42e080bb10f5020600e8a1f039a26c40458c250c36096c04c8c15188e0e6c0518091195a023c6b88a05188a056c61f92c70a7a2034040861f17c2037c1ac80672321028e0458c25188e096c60a80990736007450f81cd285a4ac461f408f811630941dc8be1013206240f6861b188e1d1c12d8c150736007450f81cd03a226c4048817b195a07ec0e080bb01c2187c4068575258e13d461f853f028a300c12286288117007450f81cd0eaa023c02480a3187e14ec2b988130fa2022c62340a3811e01240e8815b031a311c1c488a6811f1d540e8801d143e023c0518c3f1872056ca1680bf031a024439240a3988e1d540e8801d143e26c40478c3f242e056ca168c15031a02446568181072248d404ac0d902d5023e623801d143e073496388130fa2022e1f08b86811300744124081988e1bec00e8a1f039a4cfc6459253180613d429f406b88f602d2034c4db01c5016e3c9801a807f0c04a68401ba1223f3410b8e28800f0074003829b07ca0fb400d808906d200fc05492e500ae0d7c1ac835305b201ac2c98558807f00fc00d8007003a0a6c1f2808906d2092446c801b000e007414a828104fe0a6c1f283eb07da0da4124835f06a60d64365820b0472230201fc007003a0a6c1f6801b0b7636bc349861b15f611f418f8009208d006e003801d003600fc14a829b07ca0fac054836904920d641af835300d60b044e68f8d20de098413390011d5209f40d5403f803a001c14d83590609006e00d80070c35006e003801d053600fc0038369049211e40c4801d07d60f940348daf08f60a5406d8497081e006c02d860523a6442c2718159244e0e8a034c3e5000e0da4124847903120074034847d08ee0a5406d93fb2712510c24b840f04ce006a034c3e5007e0da412484790322001c1b48249003a01a41c793fb271205d4a21406989ea062423983c90a8e273c24b81cd16ca28a201fc369007e01a423e847f000e0da4124801d05360f942a4896903e203b4133813a80d3092418c403f803a001c12484790312103c01f801b04920c642398007032900fe1248319000e007414d83e506d216ec23f916f05b1006e4ef8ab70ea202e2003c65500d2184c3088007027204cc00e813f002e193400d889309e21474a5a845b0a4a1304269401b80360a440348613000e0da4124803f081606fa01fc007193a035c0798081033a00fa040c059033101a60038409027e09240349365077501a631880070812007488d801b04920a4432a81bf092e0364a9a860702ca053ca7382ce807f181c01f405b91b211fc16c40499616186c0088a1d00d2012460d828b02d60b2430f880d0eda1e840e680bd08d630cc2cd8271185e2ff427c820725861c7c41f40498092016c3d18c3280b701241ec8291003a0a6c3198b0b143a01a45bb8b630eaa104c2448dd109f202ec02d81b3185d012658581cf067209c45fe40458b661b5c9004007811e0204003801b026201240b283c1008a194ca2140498102022c098860322ea06c41b480070036))) (q (q (ReplayFast.packedGroup 6 0x246a046c5b50dc6491c24540798f6201e203fc53125a219b42ff40799e26432c7c590bf004316b40104061803214142548e4b26120d6c17692590b7e19941d292fb0bba05049f8800d2716049415e82bf25a210cc0308f1321923e2c85f83c90345006600c85bf0cca554400c92fb028d006631a8bd726120d740c980f1003a006203ac8ed21ed017e26884b91e1d017626e85a080b70f54009405789365484251404b8b6a17dc37184908087178c2f380968067086c3198b6303e6031c2dc8322804b004c7258013003e001c012402d831e3b9a012c04125d60954114401f8026001c6fe82350b6a194c472401b8a22051a009c0332122001c81b801f0d8242340548043006600947fe804b0f121e4c009826f04f2006a009c01d000e4a64148829500261d6c13d401f805a00cc848801f1ef2001c0b69036809700cc848801f1ef2001c81b823706fe4c3c77d4043805a00cc848801f1ef2001c81b823700861ccc3938c6b005b00cc848801f1ef2001c81b8237004a3ff41bf86b9009600b44ae85930cc216e43208055131200d42e285eb103e1e4419d81f68097001c326954510d500b601980251ffa0eac00e802d01fe4a6430781df002643dc98f81be805b00947fe800703ce00b484985b90a220172016c0251ffa09e41378007206e0eac30280332122007c7bc86710de200b4a768c55006a213c3c487930ad2006a016c007006619c43789037003e3de416e9091004a3ff413c8fcd0b9209bc35c823706fe094c025908f005a00d4427839f0f121e340df86410f262064913801b09de4d24845402d800e40dc00f8f79004a3ff413c826f006642441d58055244e186c23d81bb005a213c3c481bf0f264ea400d402d803e00cc7bc802d1c524ea40df404b803e3de402580371df5012e0039037003e3de40199091004a3ff413c8fcd0b9209bc11b83ab06fe213c1cf8789037e19043c992270c36006c23b81bb275100ce0128cc31ff900966cf8007206e007c7bc9091046e012c35c802521260b7477d87130f1a1edc02d8057000e40dc848801f1ef23bec389878d10321e243d4823700961ae41bf802521260b74010908b006641740c9901d000605749778fcd06c6133c1e183bd211e07544fc817f00bd016e184834880af0094003801f060640dc7bc9091046e012c35c837f21260b7477d80212116042c378866f06ad0096019905d0b7200942ee901c804b001c81b9091003e3de477d87130f1a1edc16d804b0d7208dc1a48efb01f6001c81b9091003e3de4389878b0ec21e243f1879705b600dc01985b900961ae411b837f03b63584185830d1f9a015c95485932872186c91385fb0c0614442328025210e423413783f500f2111c9a2894d04a218640618153023a353c26181c70119015e0f286410c9a19542f584bb037e1714a9288808097001c81b801f1ef200cc82e804b0b72095c80e82c3212208dc1bf932d211619740808efb0e261e243d482a705520d8c4be816907824d8c993828b0049012e0039037003e3de48488237008728bc04b4033803e3de4021826100663a5c02586530c36489c240908f2366424c387865308da423425f8b8a809700cc74b8043000e40dc00f8f7905aa0e24517804b08ca186c03f830704d1012e00f8f79000e40dc16a9091046e09840fa878d10321e243f18797008628bc0198e972126012c23d8481210e423c6d993452a564074284808e8097186c03f8b7a8067012c00f8f790086424c072878f0ed61e243f1803304c2186c04c8465269a02748478477210e3cc431184468097007c7bc8043212603943c587610f1a20643c487970b5a001c81b82d504c219043298655212228bc11b81bf0bd615ec2e2857d0b92093c0a586831f9a3afc1c88b9b16e5010e0218e97003e3de41308075000e40dc16a8219212208dc0fa878f0ed63bec04f8465071203ac02583d71c85010e00f8f7904c2001c81b82d50432010c848823703ea38a402d908f0f1e45b4217908100ae3bea02dc21921220ff421b908c80af007c7bc802d0432424411b837f05aa12dc0b983992116044484680f705e9010e00f8f79000e40dc16a8219212208dc13081f50f121f8c3cb838901de00f414290871b66407477d80570086423c4af919b00b611949a285090a16023e942908a80b70e2405b88b70729010e00f8f7904c203bc003903705aa0864848823703ea1e243cb8285210e36cc80e8efb00ae05a4126826f06fe0e2411f848100864d94845923b0309015e025884d02e6423a021cefb003e3de416d8182804b0c241858fcd1b5248ec840842f1c51007e00e8efb003e0d6c104401f800e40dc00f937321260b7c047829504de0a6c1ec9091145e32d4714823b012e10bc1a5885921021ecc870805a803f3bec04a8e97226e42440218007206e023c0f1809b1c5244440778cf3003e0a6c5178d71012e08c47e691bf00ae0c84156802503b2131a04dc007206e025474b9137212208ec0338043028e07fc98e81fb0b0e424c517801f1952025c845810b06ad025677d8007196a024482e80eb012a3ff4132888d009502562de916f011f001c8d08e97206e023c10c8cf326e62f148488e29007241741798efb047609640b7901d1ffa0d941328ab11302012a047d0370ca6193432a918b196a424451780091c5200e411d80c7012d) (ReplayFast.packedGroup 6 0x5c40048002803b00740354065830e048a031c01d03ad018600e808680bf061c0af4059830e230a02ac01d08b9013e00e951c809b061ca924049803a2802023c01d13c1011600e89d880830074511403b803a288201ac01d140500ce00e89d28057089435a83ce804b0074008829a803700441c2401781ce25c43bb88fa801303bc03b400580be512a001c011070a000c75280050012109474d40098006001c0a380031d4a001400484311d5100260038e8700063a94137810f0012397400285cf17f6186c24b863d08ca113c0228eab098a0b7432289010bee09c48f24003802e006c35c8003000a10041ad93888007002472e800500b201c4729813f001a3a1c16d800300560bd408c8ea28007002472e82db000a16bc20080351d56000c4428ea9009a3a8a00dc35b1d363aa421780a91b81005e00b80091cba00142fb8ea9003601640388e53001a04fc743823705b6025c08c896705ea3a8a00dc5f7001239746118097000e09dc4b340178bee001420081be80130074004800508024e2414681be80130ac48778dc104323aac00b8ea3000a16dc0ff820900124c0425740179d0e394c00285ab0f861ae42ec84ae8007001475585ab00760b7442784270f121e3474d8819002e155426d8e6d000612a474240179d5600142008ea312564cf2002ce5300363a940198eab004a010472e89270f1e45b44cb84c926560014089878d10321e243f185ad1d2e005c00380111d0e1afc08e85790d0e071c3a483a90afe1a4c5f58ea1183e1122020ce4b1d2d00ce74b8e4b0432397475485a91d2e394c00b801b1d4a00940038011003a3a1c36082db104a047200dce9700363a5c0198e4b1cb900ce7298eab1d2e00cc7548025124e1e2400b878f22da0b9c9bf8ea30fc607ac99484650b6a00440078473250a3a84284934522de39ea019c0251ca6249c74b80170f1e45b4173937f1d46177c019804109b652d4036404189524c2c74240339ca63a5c26793091d4d00ae1ad8ea9184608dc09f8e868053004430d4017806200ac2e18dc08023005c0548653002223e42dd840b002d007e71990b3086a417a00bc0110c82001c0a386550c9a005c2008daf1c9648c4984800f003e00a4242851f0ca617142a486b300da07c401980a10b5a0e7c78a803985b605c4267837d124d00ce2dd801118d6177428880470841005e10680118caa1934024800700223ddc02780392462184423f847d08e601a46298381001e121428f85d70a4e091c1b6852f0e120dbc3164011809202a43188041191e176c003865521c206e42de8613223a121402484e10a46004400b888103a604c43018063044601949e88033173601cc1078e1900c20152039cb9b0aaa00442148073016a02c455382d31d1901ce12190e0808318c432a80490022005c0038039070216ec984923108e6003c308952d00e612140d881a9036e07bc020812b07de0cb420a836f121224b2032c049000e16c4328848b01ba18042bb82f921c200e41c0800e80c3001c301861d0b7a0f7412180ce80ab180c30e85bd21c22e6c00380971c320a94274404f815201260248653000e051c65a845b18ca390c0278b6901960ada027c049000e051c22d8e4318ca32d40279347000e004400b858d0ffe194c0a482b6809f001c2c185bb02950126329800700921bc402a8061009e01f2030c007002201940a381a5116a015427e860300b2005c03081270c2a12542e981a1040207642c18613069a059a032c0550caa001c0a38059116a54b42b38c9d0e6201848bc4055800e2e6c0a385db232e539c03240498caa1934003814700b2194c0088017009208142ed87ad0806217c0e98497115901260038147296a016465a86530022005c135805519061ffc5b4931f0c22180c0398049000e0bc42c883b90aca0f8c2348161161a2bca032c1470bb61f248cb4061800e051c32984e500c2163c0038c83196a11640ec81d126ba001c058852280c3001c0088017028e32d422c93a9035207640e8952d07820f14aa193e7010d011e725800f0c5a09e43f84041808207ba007c0650ca6019403a92310c22001c0308303008e19044a180110b7610042f7807f004a003c0338c5d13c22b84487820b02a2467c4768541145501fe91884730b7654b4205800711d901d600380610606194c0444065803a186c23f847d0b7645bc933800700c20c0c032807503aa05e203ac61b08fa1a4c2dd9267000e0184181847f22de011c2f993d3080200940eb4065a72a18b2030c04b0037006c326865518d64c2497d9259001212ec918851f00c204846d784010ca6001c012854900ca4e2c8c840618262194c326800700ea0e72025c01b0caa193425d8011002e001c20386110ffe4d7200dc5bb000e102c2c9943900364c9a023c007032e0afc5c282bf0c9a195412f84bb1a1901062938b4c804f220c249401980324c242009173004e011c020814711da05048cf806100fe0c0c0cb80250096100401280a112ba141498486b90a9207c42d681f70f1a206427794a9099a1a4c299404b820a012a03fc07f028e164c288407f8e6e1cac43585bf15f501868b9804106b6051a025c06f15ad006600394b52612007400b8141233e00640c58cad2ad9006698480190a0a12a4476919f27e201fc2cc80611c9610cc27d85b50dc6012c923808d0566)) (q (ReplayFast.packedGroup 5 0x4401184f50066026451c803080670044019803517da054453440338e9a008c27a85e30c8620b440792c312aa00ca017c2df12e100b62dc898f0d29009e00381d10002523200bc0270b7616c42c38583002e001c0df8c5313b5009e00b92f123de001c3d88011005e005c481802507d20f9ca1c8023000e00b401b84cb0572009c01cc0a9028100de01b8011005211f49138023002a02a41ad88a8806f00440179267002e240c9e786170c06008ca1c91ef004a0fa457d80370a6a001c27080c10a320ed4054811f00c500de085805c805b00440178017004a0fa457d86170c06008c01684dd121500b600b802f0022185c30192f1004a499c9e9803700de00b45a2403787ce004448193cf25e2008c27a800701f2062c0858599012201bc05d87c1010203d4024402f805e16ec2d880111206489c00b80370572005420f81be806f00bc2dd85b1000e00da017c011005e47bc8b78039261236bc2f940398022240c00b926722de041c003802318a617f40df402fa5e2005e295802908ca0004017910722e2005c009402f80720044000802309ea001c0cb8dfd005d00e60088f7723de003c48881be805f062456a850d008d009e008916f244e06bc192889d07d22bea011c007028e00060008011244e13b448180a9196a001c01181d1028a0494295808880470004008922709da240c01180a9196a001c1e283c307ce009c97c8039005e022201cc0a90079009e1f38011000e1bc45be9339255200bc8b181b115e20e12000c011244e13b4054800700021ae49938a70800300449138903004600a400085b926724aa402694390072009c5ea806500a60fa42c29427264d00e600080a90096004491384ed07750006008922709da001c05486f100ce00a4027803d0072000429b847d08ee00fc24b8081007621dc0b5404f8022489c27680a900524ea4027803d0071013e003807b000100f6008853f042500e60088cb5000e022c109403798a606fa011c0110426001c05480228063178ca40402d97ca0204533924500910086a4a93fb11f60e3c16e805b0c8900260088050800301bc65a87b1000200247c58f8f1f0e3e342d2849b01fa20d402b916d0a12142c45e8f85230a000a004ccb500021ec401b8009218243342d68884801332d400080370f6216a400482372092221482840098b5232d400080370f6201e437a878f22da00848618009022a431a010c0370dea1e3c3ec8021209200b401c8002805b00f46d7804f0026034c85b400180de1ec47738f171e263c547878ec1005a16942778831106e1fbc3c886f51ac600040188013094611d42858f0c8013430c86587ab02d2) (q (ReplayFast.packedGroup 4 0xa400a8481004a0ee40008007111900560148017002a09fc14080010022489c00d800d000e006400f85b10b7a0fc40138499082e284c01540279eee06fa00fc0010022185c472860312c9006623f81910772009200bc01122de16ec0e140158036001c00a872b0506539403040158022006c14381b12ad6084a006c01b000200940068011000e008c283875929d61b1c0ec8563086611b42e58019003d00360088385005200540088213002e0ecc1f39227070a003401480070002526c0a380090a0e257400c91d72642021200bc0110426001c0008017028d00863018453120d005e6b88506802b486c00b400d804200348c58001004200542548007004e00240a34027800e0c0c00d402180520044481918d244e11dc0038023001202a48cf80590b7a006c00a802908ee490c00889030aba001c1818307057a0f041f380070a7e02a49f84015805211dc9218011244e1574003800d002a017c2dc85bd00360c1c1e083e70606040c01c81448037008c008802d000e004401185fd004e21ac0148465002e00048f7801b01b255940178bd51baa45bc2dd8021002500be0088007004e008c2fe801700364a84647817d0425009e0138011004617f40038031005e1ec42de920b22e223ea017c0070f62001c2de920b22e200bca4a403184d2) (ReplayFast.packedGroup 3 0x6cf80170046005400d800d005200440038009000211fc2dd847d1c9643b48b78617001e0c1c005812d0c1610cc490817d004100060118009000213d400a800d00520044713840f09b600140408751000601145ae80b902d62a6490d856308660e3a001c0110002008c00b8009001a389c26d80050102000c0e48040800b004c47d822f09720312001c013004600340008e2709b6005c0048011244e005404981c50006007402a841f000a125c040875124ca05aa00bc023001a14140118015010613d400880990086520200ac01b0022001c00a83b702b202ac2dc85bd060d005600883850036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31033 : (runProg 6 (evenMask 217) (s31033,get4 s31033 0) p31033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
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
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h48 h74 h76 h84 h86 h88 h104 h106 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31033 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R (R Z7471 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R Z914 u84 84),(R Z4819 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1712,(R Z5633 u106 106),Z1712,Z1712⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6775,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z4044,(R (R Z7734 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R Z5137 u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u118 Z1970 118),Z6042,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2984,Z6943,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z426 1),(R Z4294 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1337 u74 74),(R Z5262 u84 84),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u48 Z2254 48),Z6308,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3163 127),(R Z7133 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z711,(R Z4528 u106 106),Z711,Z711⟩,⟨Z1495,(R Z5394 u86 86),Z1495,Z1495⟩,⟨(R u49 Z2524 49),Z6600,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R (R Z7258 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R (R Z7612 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R Z965 u84 84),(R Z4887 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1815 u100 100),Z5730,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,Z6835,Z2806,Z2806⟩⟩,⟨⟨Z275,Z4172,Z7763,Z275⟩,⟨Z1247,(R Z5176 u106 106),Z1247,Z1247⟩,⟨Z2107,(R Z6104 u74 74),Z2107,Z2107⟩,⟨(R u63 Z3025 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4344 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1381,(R (R (R Z5297 u84 84) u106 106) u126 126),Z1381,Z1381⟩,⟨Z2330,Z6426,Z2330,Z2330⟩,⟨(R u63 Z3237 63),(R Z7163 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4628,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1512,(R Z5424 u106 106),Z1512,Z1512⟩,⟨(R u113 Z2540 113),Z6670,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,Z7296,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R (R Z7653 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z1025,(R Z5073 u86 86),Z1025,Z1025⟩,⟨Z1881,(R Z5845 u106 106),Z1881,Z1881⟩,⟨Z2859,(R (R Z6868 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z314 15),(R Z4210 u84 84),(R (R Z7820 u40 40) u104 104),(R u15 Z314 15)⟩,⟨Z1289,(R Z5208 u84 84),Z1289,Z1289⟩,⟨Z2148,(R Z6148 u74 74),Z2148,Z2148⟩,⟨Z3091,(R (R (R Z7046 u40 40) u74 74) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4400,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1407,(R Z5329 u86 86),Z1407,Z1407⟩,⟨Z2353,Z6476,Z2353,Z2353⟩,⟨(R u127 Z3263 127),Z7190,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4700,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1550 u86 86) u126 126),Z5510,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2576 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3595,(R (R Z7346 u40 40) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3946 u106 106),Z7694,(R u65 Z129 65)⟩,⟨Z1081,Z5103,Z1081,Z1081⟩,⟨Z1922,Z5986,Z1922,Z1922⟩,⟨(R u113 Z2943 113),Z6913,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4258 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1305,(R (R Z5234 u84 84) u126 126),Z1305,Z1305⟩,⟨Z2223,(R (R Z6206 u40 40) u104 104),Z2223,Z2223⟩,⟨Z3113,(R Z7106 u74 74),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z658 79),(R Z4468 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1442 u84 84),(R Z5360 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6541 u40 40) u104 104),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3320,(R (R Z7231 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4770 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1630 u24 24),(R Z5569 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u36 Z2657 36),Z6754,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3658,Z7387,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7487,(R u65 Z19 65)⟩,⟨Z923,(R Z4831 u106 106),Z923,Z923⟩,⟨(R (R Z1760 u100 100) u106 106),Z5654,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2739 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4126 u86 86),Z7744,(R u65 Z237 65)⟩,⟨(R u88 Z1216 88),(R Z5147 u126 126),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6060,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2990,Z6979,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4310 u86 86) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,(R (R Z5267 u84 84) u126 126),Z1341,Z1341⟩,⟨Z2295,Z6330,Z2295,Z2295⟩,⟨(R Z3175 u126 126),(R Z7140 u74 74),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R Z718 u74 74),Z4542,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1500,(R (R Z5401 u86 86) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2528 113),Z6626,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R (R Z7273 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,Z7631,(R u1 Z36 1)⟩,⟨Z972,(R Z5058 u84 84),Z972,Z972⟩,⟨(R u36 Z1822 36),(R (R Z5737 u106 106) u126 126),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2823 63),(R (R Z6841 u40 40) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z286,(R Z4188 u126 126),(R (R Z7777 u40 40) u104 104),Z286⟩,⟨Z1260,(R Z5192 u126 126),Z1260,Z1260⟩,⟨(R Z2133 u106 106),(R Z6120 u74 74),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z7019 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4358,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1389,(R (R Z5306 u84 84) u126 126),Z1389,Z1389⟩,⟨Z2340,Z6434,Z2340,Z2340⟩,⟨(R u127 Z3249 127),(R Z7169 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4648 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1516,(R Z5447 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2545 49),Z6678,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3553,Z7306,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3873,(R (R Z7667 u40 40) u104 104),(R Z87 u74 74)⟩,⟨Z1038,(R Z5077 u86 86),Z1038,Z1038⟩,⟨Z1896,(R (R Z5852 u106 106) u126 126),Z1896,Z1896⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6878,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4228 u84 84) u106 106),(R (R Z7827 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1293,(R (R Z5215 u84 84) u106 106),Z1293,Z1293⟩,⟨Z2152,(R Z6158 u74 74),Z2152,Z2152⟩,⟨Z3096,(R Z7052 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z616 76),Z4422,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1418 u12 12),(R Z5338 u86 86),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u48 Z2359 48),Z6492,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3268 63),Z7198,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4724,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5525 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6736 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3615,Z7352,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3984 u84 84),(R (R Z7712 u40 40) u104 104),(R u36 Z160 36)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5112,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1931,Z5994,Z1931,Z1931⟩,⟨(R u113 Z2953 113),Z6920,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4263 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1315,(R (R Z5240 u84 84) u106 106),Z1315,Z1315⟩,⟨Z2235,Z6222,Z2235,Z2235⟩,⟨Z3117,(R Z7112 u74 74),Z3117,Z3117⟩⟩,⟨⟨Z671,Z4484,Z671,Z671⟩,⟨Z1471,(R Z5365 u86 86),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3366,Z7237,Z3366,Z3366⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4781 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u88 Z1647 88),(R Z5580 u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u36 Z2667 36),Z6758,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3683,Z7411,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7577,(R u65 Z23 65)⟩,⟨Z935,Z4851,Z935,Z935⟩,⟨(R u36 Z1770 36),(R Z5680 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u118 Z2782 118),(R (R Z6811 u40 40) u104 104),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z247,Z4138,(R (R Z7751 u40 40) u104 104),Z247⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5160,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2019,(R (R Z6074 u40 40) u104 104),Z2019,Z2019⟩,⟨(R (R Z3012 u106 106) u126 126),Z6988,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R Z480 u12 12),Z4318,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1356,(R Z5282 u84 84),Z1356,Z1356⟩,⟨Z2312,Z6404,Z2312,Z2312⟩,⟨(R Z3198 u54 54),(R (R (R Z7153 u40 40) u74 74) u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4552 u126 126),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1504,(R (R Z5407 u86 86) u126 126),Z1504,Z1504⟩,⟨(R u113 Z2532 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,Z7280,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,Z7638,(R u1 Z40 1)⟩,⟨Z979,(R Z5062 u84 84),Z979,Z979⟩,⟨(R u36 Z1832 36),(R Z5797 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u127 Z2840 127),(R (R Z6849 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z295,(R Z4194 u84 84),Z7783,Z295⟩,⟨Z1268,(R (R Z5196 u84 84) u86 86),Z1268,Z1268⟩,⟨Z2140,(R Z6130 u74 74),Z2140,Z2140⟩,⟨(R u127 Z3061 127),Z7028,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4366 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1394,(R Z5313 u86 86),Z1394,Z1394⟩,⟨Z2344,Z6452,Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z7176,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4662 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1520,(R Z5474 u106 106),Z1520,Z1520⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6698,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3578,Z7333,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R (R Z7672 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1049,(R Z5082 u86 86),Z1049,Z1049⟩,⟨Z1901,Z5956,Z1901,Z1901⟩,⟨(R u118 Z2896 118),(R Z6885 u74 74),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4236 u84 84),Z7836,(R u79 Z340 79)⟩,⟨Z1297,(R Z5224 u84 84),Z1297,Z1297⟩,⟨Z2156,Z6184,Z2156,Z2156⟩,⟨Z3105,(R Z7062 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z622 15),Z4436,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1424,(R Z5343 u86 86),Z1424,Z1424⟩,⟨(R u48 Z2363 48),Z6504,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7217,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4752 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5535 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6742 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3619,Z7358,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3998,(R (R Z7717 u40 40) u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z1142,Z5116,Z1142,Z1142⟩,⟨(R (R Z1950 u40 40) u54 54),(R (R Z6004 u40 40) u104 104),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z2965,Z6929,Z2965,Z2965⟩⟩,⟨⟨(R u88 Z393 88),(R Z4268 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1321,(R Z5247 u84 84),Z1321,Z1321⟩,⟨Z2240,Z6256,Z2240,Z2240⟩,⟨Z3121,(R (R (R Z7121 u40 40) u74 74) u104 104),Z3121,Z3121⟩⟩,⟨⟨Z689,Z4504,Z689,Z689⟩,⟨Z1481,(R Z5370 u86 86),Z1481,Z1481⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6558,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3397,Z7244,Z3397,Z3397⟩⟩,⟨⟨Z877,(R Z4786 u86 86),Z877,Z877⟩,⟨Z1659,(R Z5591 u106 106),Z1659,Z1659⟩,⟨(R Z2695 u84 84),Z6763,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3704,Z7431,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,Z7585,(R u65 Z27 65)⟩,⟨Z941,Z4857,Z941,Z941⟩,⟨Z1810,(R (R Z5692 u106 106) u126 126),Z1810,Z1810⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6826,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z267,Z4158,Z7756,Z267⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5165 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2028 u104 104),Z6084,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3016 u106 106) u126 126),Z6998,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R Z485 u12 12),Z4328,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1370,(R Z5290 u84 84),Z1370,Z1370⟩,⟨Z2326,Z6416,Z2326,Z2326⟩,⟨(R Z3202 u54 54),(R Z7158 u74 74),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z728 15),Z4604,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1508,(R (R Z5416 u86 86) u126 126),Z1508,Z1508⟩,⟨(R u113 Z2536 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3524,Z7287,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z7646,(R u1 Z44 1)⟩,⟨Z986,(R Z5068 u84 84),Z986,Z986⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5820 u106 106),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z6863 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4202 u84 84),(R (R Z7799 u40 40) u104 104),(R Z299 u86 86)⟩,⟨Z1285,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1285,Z1285⟩,⟨Z2144,(R Z6138 u74 74),Z2144,Z2144⟩,⟨Z3071,(R Z7040 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z608 76),Z4374,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1399,(R (R Z5320 u86 86) u106 106),Z1399,Z1399⟩,⟨(R u48 Z2349 48),Z6462,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3258 127),Z7183,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4676,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1538,(R Z5491 u106 106),Z1538,Z1538⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6715,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3586,Z7339,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,Z7682,(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),(R (R Z5087 u86 86) u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1912,Z5968,Z1912,Z1912⟩,⟨(R u49 Z2920 49),Z6902,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4250 u84 84) u126 126),Z7845,(R u79 Z346 79)⟩,⟨Z1301,(R Z5229 u84 84),Z1301,Z1301⟩,⟨(R Z2214 u47 47),Z6192,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3109,(R Z7097 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z647 79),Z4450,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u76 Z1432 76),(R (R Z5351 u86 86) u126 126),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2368,Z6532,Z2368,Z2368⟩,⟨(R u127 Z3297 127),Z7226,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4761 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1606,(R Z5558 u126 126),Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6749,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3639,(R (R Z7378 u40 40) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4007,Z7726,(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),Z5127,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1959,Z6016,Z1959,Z1959⟩,⟨Z2977,Z6935,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4286 u86 86) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,(R Z5256 u84 84),Z1329,Z1329⟩,⟨(R u48 (R u36 Z2247 36) 48),Z6272,(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,⟨(R u63 Z3127 63),(R Z7128 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z695,Z4520,Z695,Z695⟩,⟨Z1491,(R Z5387 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2511 49),Z6580,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,(R (R Z7250 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z889,(R Z4797 u86 86),Z889,Z889⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5606,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6769,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3721,Z7440,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R (R Z7473 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R Z915 u86 86),Z4823,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u36 Z1723 36),(R Z5635 u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6776,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4046 u126 126),Z7735,(R u65 Z227 65)⟩,⟨(R u88 Z1165 88),Z5139,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1972 u104 104),Z6050,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2987,Z6959,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z446 65),(R Z4296 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1338 u74 74),(R Z5263 u84 84),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u48 (R u36 Z2259 36) 48),Z6310,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,⟨(R u127 Z3164 127),(R Z7134 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,Z4532,Z712,Z712⟩,⟨Z1496,(R (R Z5396 u86 86) u126 126),Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R (R Z6602 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,Z7262,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R (R Z7613 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z4888 u106 106) u126 126),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1817,(R Z5732 u106 106),Z1817,Z1817⟩,⟨(R u63 Z2814 63),Z6836,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z277,Z4178,Z7765,Z277⟩,⟨Z1248,(R (R Z5177 u106 106) u126 126),Z1248,Z1248⟩,⟨Z2108,(R Z6108 u74 74),Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4348,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1382,(R Z5301 u84 84),Z1382,Z1382⟩,⟨Z2331,Z6428,Z2331,Z2331⟩,⟨(R u63 Z3238 63),(R Z7164 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4632,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1513,Z5429,Z1513,Z1513⟩,⟨Z2541,Z6672,Z2541,Z2541⟩,⟨Z3538,(R (R Z7300 u40 40) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,Z7654,(R u65 Z67 65)⟩,⟨Z1031,(R Z5074 u86 86),Z1031,Z1031⟩,⟨Z1885,(R (R Z5846 u106 106) u126 126),Z1885,Z1885⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6870,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4212 u84 84),(R (R Z7822 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1290,(R Z5209 u84 84),Z1290,Z1290⟩,⟨Z2149,(R Z6150 u74 74),Z2149,Z2149⟩,⟨Z3092,(R Z7047 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4410,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1409,(R Z5331 u86 86),Z1409,Z1409⟩,⟨Z2354,Z6478,Z2354,Z2354⟩,⟨(R u63 Z3265 63),Z7191,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5514 u106 106),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u113 Z2577 113),Z6726,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3596,Z7348,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,Z7696,(R u65 Z130 65)⟩,⟨Z1082,Z5104,Z1082,Z1082⟩,⟨Z1923,Z5988,Z1923,Z1923⟩,⟨(R u113 Z2946 113),Z6914,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4259 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1306,(R Z5235 u84 84),Z1306,Z1306⟩,⟨Z2224,(R (R Z6208 u40 40) u104 104),Z2224,Z2224⟩,⟨Z3114,(R Z7107 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z659 79),Z4470,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1447,(R Z5361 u86 86),Z1447,Z1447⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R Z6542 u40 40) u104 104),(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,⟨Z3325,Z7233,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4773 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1631 u24 24),(R Z5570 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2664 36),Z6755,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3661,Z7389,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7567,(R u65 Z20 65)⟩,⟨Z925,Z4838,Z925,Z925⟩,⟨(R (R Z1762 u100 100) u106 106),Z5661,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2743 113),Z6790,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4128 u86 86),(R (R Z7748 u40 40) u104 104),(R u65 Z238 65)⟩,⟨(R u88 Z1217 88),Z5157,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6062,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2991,Z6981,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4312 u86 86) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,(R (R Z5278 u84 84) u106 106),Z1343,Z1343⟩,⟨Z2300,Z6334,Z2300,Z2300⟩,⟨Z3183,(R Z7141 u74 74),Z3183,Z3183⟩⟩,⟨⟨(R Z719 u74 74),Z4544,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1501,(R (R (R Z5402 u86 86) u106 106) u126 126),Z1501,Z1501⟩,⟨(R u113 Z2529 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R (R Z7274 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7633,(R u1 Z37 1)⟩,⟨Z973,(R Z5059 u84 84),Z973,Z973⟩,⟨(R u36 Z1826 36),Z5750,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u63 Z2826 63),Z6842,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z288,(R (R Z4190 u84 84) u86 86),(R (R Z7778 u40 40) u104 104),Z288⟩,⟨Z1262,(R (R Z5193 u84 84) u86 86),Z1262,Z1262⟩,⟨(R Z2134 u106 106),(R Z6122 u74 74),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4360,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1390,(R Z5310 u84 84),Z1390,Z1390⟩,⟨Z2341,Z6438,Z2341,Z2341⟩,⟨(R u127 Z3250 127),(R Z7171 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4652 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1517,(R Z5457 u106 106),Z1517,Z1517⟩,⟨(R u49 Z2549 49),Z6686,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3560,(R (R Z7325 u40 40) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R (R Z7668 u40 40) u104 104),Z88⟩,⟨Z1045,(R Z5079 u86 86),Z1045,Z1045⟩,⟨Z1897,Z5855,Z1897,Z1897⟩,⟨(R u118 Z2886 118),Z6880,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4230 u84 84),(R (R Z7829 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1294,(R Z5220 u84 84),Z1294,Z1294⟩,⟨Z2153,(R Z6166 u74 74),Z2153,Z2153⟩,⟨Z3097,(R Z7053 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4424,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨(R Z1420 u12 12),(R (R Z5339 u86 86) u126 126),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u48 Z2360 48),Z6494,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3269 63),Z7199,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4728 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5530,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6738 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3616,Z7353,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3986 u86 86),(R (R Z7713 u40 40) u104 104),(R Z162 u12 12)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5113,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1933,Z5996,Z1933,Z1933⟩,⟨(R u113 Z2955 113),Z6921,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4264 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1316,(R Z5244 u84 84),Z1316,Z1316⟩,⟨Z2236,Z6232,Z2236,Z2236⟩,⟨Z3118,(R Z7114 u74 74),Z3118,Z3118⟩⟩,⟨⟨Z677,(R Z4486 u106 106),Z677,Z677⟩,⟨Z1478,(R (R Z5366 u86 86) u106 106),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6550,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z7238,Z3378,Z3378⟩⟩,⟨⟨Z864,(R Z4782 u84 84),Z864,Z864⟩,⟨(R u88 Z1649 88),Z5584,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2669,Z6759,Z2669,Z2669⟩,⟨Z3684,Z7412,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R (R Z7581 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z937,(R Z4852 u106 106),Z937,Z937⟩,⟨Z1782,(R Z5688 u106 106),Z1782,Z1782⟩,⟨(R u118 Z2791 118),Z6818,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z261,Z4142,(R (R Z7753 u40 40) u104 104),Z261⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5162,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2024 u104 104),(R (R Z6076 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3013 u126 126),Z6989,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R Z482 u12 12),Z4320,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1364,(R Z5283 u84 84),Z1364,Z1364⟩,⟨(R Z2316 u47 47),Z6408,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3199 u54 54),(R (R (R Z7154 u40 40) u74 74) u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z723 u74 74),Z4592,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1505,(R Z5409 u86 86),Z1505,Z1505⟩,⟨(R u113 Z2533 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,Z7282,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,Z7640,(R u1 Z41 1)⟩,⟨Z980,(R Z5064 u84 84),Z980,Z980⟩,⟨(R u36 Z1833 36),(R Z5800 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u127 Z2841 127),Z6852,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4196 u84 84),Z7791,(R Z296 u86 86)⟩,⟨Z1280,(R (R Z5197 u84 84) u86 86),Z1280,Z1280⟩,⟨Z2141,(R Z6132 u74 74),Z2141,Z2141⟩,⟨(R u127 Z3062 127),Z7031,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4368 u126 126),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1395,(R Z5314 u86 86),Z1395,Z1395⟩,⟨Z2345,Z6454,Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z7177,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4664 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1527,(R Z5481 u106 106),Z1527,Z1527⟩,⟨(R u113 Z2569 113),Z6706,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3581,Z7334,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,Z7675,(R u65 Z115 65)⟩,⟨Z1063,(R Z5083 u86 86),Z1063,Z1063⟩,⟨Z1905,(R Z5958 u74 74),Z1905,Z1905⟩,⟨(R u118 (R u88 Z2898 88) 118),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4242 u84 84),Z7837,(R u79 Z341 79)⟩,⟨Z1298,(R Z5226 u84 84),Z1298,Z1298⟩,⟨Z2189,Z6186,Z2189,Z2189⟩,⟨Z3106,(R Z7065 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z634 15),Z4440,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u76 Z1426 76),(R (R Z5345 u86 86) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2364 48),(R (R Z6506 u40 40) u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3273 63),(R (R Z7220 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4754,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5540,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6745 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,Z7359,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z4000,Z7722,Z194⟩,⟨(R Z1150 u24 24),Z5118,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u118 Z1956 118),Z6006,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2966,Z6931,Z2966,Z2966⟩⟩,⟨⟨(R u88 Z396 88),(R Z4270 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1323,(R Z5249 u84 84),Z1323,Z1323⟩,⟨Z2241,Z6260,Z2241,Z2241⟩,⟨Z3122,(R Z7123 u74 74),Z3122,Z3122⟩⟩,⟨⟨Z690,Z4508,Z690,Z690⟩,⟨Z1482,(R Z5371 u86 86),Z1482,Z1482⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6566,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3399,Z7245,Z3399,Z3399⟩⟩,⟨⟨Z885,(R Z4788 u86 86),Z885,Z885⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5599,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6764,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3716,Z7433,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,Z7587,(R u65 Z28 65)⟩,⟨Z961,(R Z4858 u126 126),Z961,Z961⟩,⟨(R Z1812 u100 100),(R Z5718 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6828,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨Z269,(R Z4162 u106 106),Z7758,Z269⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5172 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2029,Z6086,Z2029,Z2029⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R Z7002 u40 40) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z524 15),Z4340,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1371,(R (R Z5293 u84 84) u106 106),Z1371,Z1371⟩,⟨Z2327,Z6418,Z2327,Z2327⟩,⟨(R Z3203 u54 54),(R Z7159 u74 74),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z731 15),Z4616,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1509,(R (R Z5417 u86 86) u126 126),Z1509,Z1509⟩,⟨(R u113 Z2537 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3528,Z7291,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,Z7647,(R u1 Z45 1)⟩,⟨Z990,(R Z5070 u84 84),Z990,Z990⟩,⟨(R (R u36 Z1844 36) u40 40),(R (R Z5822 u106 106) u126 126),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u127 Z2850 127),(R (R Z6864 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,(R Z4204 u84 84),(R (R Z7800 u40 40) u104 104),Z300⟩,⟨Z1286,(R (R Z5205 u84 84) u86 86),Z1286,Z1286⟩,⟨Z2145,(R (R (R Z6142 u40 40) u74 74) u104 104),Z2145,Z2145⟩,⟨Z3085,(R Z7041 u74 74),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z609 76),Z4380,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1401,(R (R Z5326 u86 86) u126 126),Z1401,Z1401⟩,⟨(R u48 Z2350 48),(R (R Z6466 u40 40) u104 104),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3259 127),Z7184,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4684,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1547 u86 86),(R Z5492 u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6719,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3589,Z7340,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7686,(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),Z5093,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1918,Z5972,Z1918,Z1918⟩,⟨(R u49 Z2921 49),Z6905,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,(R (R Z4252 u84 84) u126 126),Z7850,Z349⟩,⟨Z1302,(R Z5230 u84 84),Z1302,Z1302⟩,⟨Z2217,Z6194,Z2217,Z2217⟩,⟨Z3110,(R (R (R Z7100 u40 40) u74 74) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z648 79),Z4452,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1433,(R Z5352 u86 86),Z1433,Z1433⟩,⟨Z2373,Z6534,Z2373,Z2373⟩,⟨(R u127 Z3299 127),Z7227,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4763,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1627 u24 24),(R Z5559 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),Z6751,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3641,(R (R Z7379 u40 40) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z218,Z4008,Z7727,Z218⟩,⟨(R u88 Z1158 88),Z5129,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u118 Z1960 118),Z6018,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2978,(R (R Z6939 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4288 u86 86) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1332,(R Z5259 u84 84),Z1332,Z1332⟩,⟨(R u48 Z2248 48),Z6276,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3128 63),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z705,Z4522,Z705,Z705⟩,⟨Z1492,(R Z5388 u86 86),Z1492,Z1492⟩,⟨(R u49 Z2514 49),Z6584,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,Z7251,Z3420,Z3420⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4802,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5607 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6770,Z2700,Z2700⟩,⟨Z3722,Z7441,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7476,(R u1 Z12 1)⟩,⟨Z917,Z4824,Z917,Z917⟩,⟨Z1737,(R Z5636 u106 106),Z1737,Z1737⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6778,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4048 u126 126),Z7737,(R u65 Z232 65)⟩,⟨Z1171,(R Z5141 u106 106),Z1171,Z1171⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨Z2988,(R (R Z6964 u40 40) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z447 65),(R Z4306 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1339 u74 74),(R Z5265 u84 84),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u76 Z2278 76),(R (R Z6322 u40 40) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3165 127),(R Z7136 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,Z4534,Z713,Z713⟩,⟨Z1497,(R (R Z5398 u86 86) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2526 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3462,(R (R Z7265 u40 40) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R (R Z7615 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z4897 u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1820 36),(R Z5735 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2815 63),Z6838,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z282,Z4184,Z7767,Z282⟩,⟨Z1256,(R Z5186 u126 126),Z1256,Z1256⟩,⟨(R Z2130 u106 106),(R Z6110 u74 74),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3045 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4350,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1383,(R Z5304 u84 84),Z1383,Z1383⟩,⟨Z2338,Z6430,Z2338,Z2338⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7166 u74 74),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4640,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1514,Z5432,Z1514,Z1514⟩,⟨(R u49 Z2543 49),Z6674,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3540,Z7302,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7655,(R u65 Z68 65)⟩,⟨Z1032,(R Z5075 u86 86),Z1032,Z1032⟩,⟨Z1893,(R Z5850 u106 106),Z1893,Z1893⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6873,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4224 u84 84),(R (R Z7824 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1291,(R Z5210 u84 84),Z1291,Z1291⟩,⟨Z2150,(R Z6152 u74 74),Z2150,Z2150⟩,⟨Z3094,(R Z7048 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z4418 u126 126),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1412,(R (R Z5333 u86 86) u106 106),Z1412,Z1412⟩,⟨Z2355,Z6482,Z2355,Z2355⟩,⟨(R u63 Z3266 63),(R (R Z7195 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4706 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1552 u86 86) u126 126),Z5519,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2594,Z6728,Z2594,Z2594⟩,⟨Z3613,Z7349,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3980,(R (R Z7698 u40 40) u104 104),Z139⟩,⟨Z1084,Z5106,Z1084,Z1084⟩,⟨Z1924,Z5990,Z1924,Z1924⟩,⟨(R u113 Z2947 113),Z6917,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4260 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1307,(R Z5236 u84 84),Z1307,Z1307⟩,⟨Z2229,Z6212,Z2229,Z2229⟩,⟨Z3115,(R Z7108 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z660 79),Z4472,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1452,(R (R Z5362 u86 86) u126 126),Z1452,Z1452⟩,⟨(R (R (R Z2400 u106 106) u112 112) u126 126),(R (R Z6544 u40 40) u104 104),(R (R (R Z2400 u106 106) u112 112) u126 126),(R (R (R Z2400 u106 106) u112 112) u126 126)⟩,⟨Z3335,Z7234,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4775 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u88 Z1643 88),(R (R Z5571 u106 106) u126 126),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2665,Z6756,Z2665,Z2665⟩,⟨Z3672,Z7392,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R (R Z7571 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z926,(R Z4842 u106 106),Z926,Z926⟩,⟨(R Z1763 u106 106),(R Z5662 u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2744 113),Z6806,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4130,(R (R Z7749 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),(R Z5158 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6066,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2995,(R (R Z6985 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R Z455 u74 74),Z4314,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1344,(R Z5279 u84 84),Z1344,Z1344⟩,⟨Z2303,Z6346,Z2303,Z2303⟩,⟨Z3189,(R (R (R Z7145 u40 40) u74 74) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R Z720 u74 74),Z4548,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1502,(R Z5405 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2530 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R (R Z7275 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R (R Z7636 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z974,(R Z5060 u84 84),Z974,Z974⟩,⟨(R u36 Z1827 36),(R Z5752 u126 126),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 Z2834 127),Z6844,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z291,(R (R Z4191 u84 84) u86 86),(R (R Z7779 u40 40) u104 104),Z291⟩,⟨Z1264,(R (R Z5194 u84 84) u86 86),Z1264,Z1264⟩,⟨Z2135,(R Z6124 u74 74),Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z7024,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4362,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,(R (R Z5311 u84 84) u126 126),Z1392,Z1392⟩,⟨Z2342,Z6446,Z2342,Z2342⟩,⟨(R u127 Z3251 127),Z7173,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4654 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1518,Z5462,Z1518,Z1518⟩,⟨(R u49 Z2550 49),Z6688,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3561,Z7331,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R (R Z7669 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1046,(R Z5080 u86 86),Z1046,Z1046⟩,⟨Z1899,(R Z5862 u126 126),Z1899,Z1899⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6882,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4232 u84 84),(R (R Z7831 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1295,(R Z5222 u84 84),Z1295,Z1295⟩,⟨Z2154,(R Z6168 u74 74),Z2154,Z2154⟩,⟨Z3100,(R Z7058 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z618,Z4426,Z618,Z618⟩,⟨Z1421,(R Z5340 u86 86),Z1421,Z1421⟩,⟨(R u48 Z2361 48),Z6496,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7215,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4732 u126 126),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5531 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6740 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3617,(R (R Z7355 u40 40) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3990,(R (R Z7714 u40 40) u104 104),(R u76 Z172 76)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5114 u126 126),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1942,Z6000,Z1942,Z1942⟩,⟨(R u113 Z2956 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z390,(R Z4266 u86 86),Z390,Z390⟩,⟨Z1318,(R Z5245 u84 84),Z1318,Z1318⟩,⟨Z2237,Z6244,Z2237,Z2237⟩,⟨Z3119,(R Z7115 u74 74),Z3119,Z3119⟩⟩,⟨⟨Z683,(R Z4488 u106 106),Z683,Z683⟩,⟨Z1479,(R Z5367 u86 86),Z1479,Z1479⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6552,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3392,(R (R Z7241 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z875,(R (R Z4783 u84 84) u126 126),Z875,Z875⟩,⟨(R u88 Z1650 88),(R Z5585 u126 126),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2678,Z6760,Z2678,Z2678⟩,⟨Z3686,Z7423,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z7583,(R u65 Z25 65)⟩,⟨Z939,Z4853,Z939,Z939⟩,⟨Z1808,(R Z5690 u106 106),Z1808,Z1808⟩,⟨(R (R u118 Z2800 118) u126 126),(R (R Z6822 u40 40) u104 104),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨Z262,Z4146,Z7754,Z262⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5163,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2025 u104 104),Z6078,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3014 u106 106) u126 126),Z6992,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R Z483 u12 12),Z4322,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1366,(R (R Z5284 u84 84) u126 126),Z1366,Z1366⟩,⟨(R Z2318 u47 47),Z6410,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3200,(R (R (R Z7155 u40 40) u74 74) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),(R Z4596 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1506,(R (R Z5411 u86 86) u126 126),Z1506,Z1506⟩,⟨(R u113 Z2534 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3515,Z7284,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,Z7642,(R u1 Z42 1)⟩,⟨Z984,(R Z5065 u84 84),Z984,Z984⟩,⟨(R u36 Z1834 36),(R (R Z5801 u106 106) u126 126),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2846 127),Z6857,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4198 u84 84),Z7793,(R Z297 u86 86)⟩,⟨Z1282,(R (R Z5199 u84 84) u86 86),Z1282,Z1282⟩,⟨Z2142,(R Z6134 u74 74),Z2142,Z2142⟩,⟨(R u127 Z3063 127),Z7035,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4370,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1396,(R Z5315 u86 86),Z1396,Z1396⟩,⟨Z2347,Z6456,Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R (R Z7181 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4668 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1529,(R Z5488 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2570 113),(R Z6713 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3582,(R (R Z7336 u40 40) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,Z7677,(R u65 Z116 65)⟩,⟨Z1064,(R Z5085 u86 86),Z1064,Z1064⟩,⟨Z1906,(R Z5960 u74 74),Z1906,Z1906⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6896 u74 74),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4244 u84 84),Z7839,(R u79 Z343 79)⟩,⟨Z1299,(R Z5227 u84 84),Z1299,Z1299⟩,⟨Z2191,Z6188,Z2191,Z2191⟩,⟨Z3107,(R Z7067 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z645 79),(R Z4444 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1427,(R Z5349 u86 86),Z1427,Z1427⟩,⟨Z2365,Z6512,Z2365,Z2365⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7222,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4757,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5541 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6747 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,Z7361,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4002,Z7723,(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R Z5120 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,⟨Z2968,Z6933,Z2968,Z2968⟩⟩,⟨⟨(R Z401 u104 104),(R Z4272 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1325,(R (R Z5251 u84 84) u106 106),Z1325,Z1325⟩,⟨Z2242,(R (R Z6266 u40 40) u104 104),Z2242,Z2242⟩,⟨Z3123,(R Z7125 u74 74),Z3123,Z3123⟩⟩,⟨⟨Z691,(R Z4510 u126 126),Z691,Z691⟩,⟨Z1483,(R (R Z5372 u86 86) u126 126),Z1483,Z1483⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6568,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3412,Z7247,Z3412,Z3412⟩⟩,⟨⟨Z886,(R (R Z4792 u86 86) u106 106),Z886,Z886⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5600,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6767,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3718,(R (R Z7437 u40 40) u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R (R Z7590 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z962,(R Z4869 u106 106),Z962,Z962⟩,⟨(R Z1813 u100 100),Z5723,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6829,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨Z270,(R Z4164 u106 106),Z7759,Z270⟩,⟨Z1235,(R Z5173 u106 106),Z1235,Z1235⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨Z3018,Z7004,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z525 15),(R Z4342 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1375,(R (R Z5295 u84 84) u106 106),Z1375,Z1375⟩,⟨Z2328,(R (R Z6422 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u63 Z3233 63),(R Z7160 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4620 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1510,Z5419,Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6656,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3533,Z7294,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,Z7649,(R u65 Z62 65)⟩,⟨(R Z996 u24 24),(R Z5071 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1871,(R Z5841 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R (R Z6865 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4206 u84 84),(R (R Z7802 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z5206 u84 84) u86 86),Z1287,Z1287⟩,⟨Z2146,(R (R (R Z6144 u40 40) u74 74) u104 104),Z2146,Z2146⟩,⟨Z3086,(R Z7042 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z610 76),Z4388,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1403,(R Z5327 u86 86),Z1403,Z1403⟩,⟨(R u48 Z2351 48),(R (R Z6468 u40 40) u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3260 127),Z7185,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4688,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5493 u106 106) u126 126),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6721,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3591,Z7342,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R (R Z7690 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R Z5095 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1919,Z5980,Z1919,Z1919⟩,⟨(R u49 Z2932 49),(R (R Z6910 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,(R Z4254 u86 86),Z353,Z353⟩,⟨Z1303,(R Z5232 u84 84),Z1303,Z1303⟩,⟨Z2218,Z6196,Z2218,Z2218⟩,⟨Z3111,(R Z7102 u74 74),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z656 79),Z4462,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u76 Z1436 76),(R Z5354 u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2383,Z6536,Z2383,Z2383⟩,⟨(R (R Z3316 u112 112) u126 126),Z7228,(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4767 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1628 u24 24),Z5564,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,Z6752,Z2645,Z2645⟩,⟨Z3654,(R (R Z7380 u40 40) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4024 u106 106),Z7729,(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),(R Z5131 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u118 Z1967 118),Z6028,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2979,Z6941,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z415 1),(R Z4290 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1335 u74 74),(R Z5260 u84 84),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u36 Z2250 36),Z6292,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3140 63),(R Z7131 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z706,Z4524,Z706,Z706⟩,⟨Z1493,(R (R Z5389 u86 86) u126 126),Z1493,Z1493⟩,⟨(R u49 Z2515 49),Z6588,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z7254,Z3452,Z3452⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4806 u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5618 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3733,(R (R Z7446 u40 40) u104 104),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7480,(R u1 Z18 1)⟩,⟨Z922,Z4827,Z922,Z922⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5637 u106 106) u126 126),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2738 113),Z6785,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4122 u84 84),(R (R Z7741 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1181,Z5146,Z1181,Z1181⟩,⟨Z1989,Z6058,Z1989,Z1989⟩,⟨Z2989,(R (R Z6975 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z449 65),(R Z4308 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1340 u74 74),(R Z5266 u84 84),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6326,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3166 127),(R Z7139 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z717,Z4536,Z717,Z717⟩,⟨Z1499,(R (R Z5400 u86 86) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2527 113),Z6612,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3464,(R (R Z7272 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R (R Z7617 u40 40) u104 104),Z35⟩,⟨Z969,(R (R Z5057 u84 84) u86 86),Z969,Z969⟩,⟨(R u36 Z1821 36),(R Z5736 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2820 63),Z6839,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z284,(R Z4186 u126 126),(R (R Z7776 u40 40) u104 104),Z284⟩,⟨Z1259,Z5190,Z1259,Z1259⟩,⟨(R Z2131 u106 106),(R Z6118 u74 74),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4352,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1388,(R Z5305 u84 84),Z1388,Z1388⟩,⟨Z2339,Z6432,Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R Z7167 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4644,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1515,(R Z5436 u106 106),Z1515,Z1515⟩,⟨(R u49 Z2544 49),Z6676,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3543,Z7304,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7659,(R u65 Z71 65)⟩,⟨Z1037,(R Z5076 u86 86),Z1037,Z1037⟩,⟨Z1894,(R (R Z5851 u106 106) u126 126),Z1894,Z1894⟩,⟨(R (R Z2884 u24 24) u40 40),Z6875,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4226 u84 84) u106 106),(R (R Z7826 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1292,(R Z5211 u84 84),Z1292,Z1292⟩,⟨Z2151,(R Z6154 u74 74),Z2151,Z2151⟩,⟨Z3095,(R Z7050 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z4420 u126 126),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R Z1417 u12 12),(R Z5337 u86 86),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2358,Z6490,Z2358,Z2358⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7197,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4708 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1553,Z5521,Z1553,Z1553⟩,⟨(R u49 Z2597 49),(R Z6731 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3614,Z7350,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,(R Z3982 u84 84),Z7701,Z141⟩,⟨Z1093,(R Z5108 u106 106),Z1093,Z1093⟩,⟨Z1929,Z5992,Z1929,Z1929⟩,⟨(R u113 Z2952 113),Z6919,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z380,(R Z4262 u86 86),Z380,Z380⟩,⟨Z1308,(R Z5238 u84 84),Z1308,Z1308⟩,⟨Z2230,Z6216,Z2230,Z2230⟩,⟨Z3116,(R (R (R Z7111 u40 40) u74 74) u104 104),Z3116,Z3116⟩⟩,⟨⟨Z669,Z4482,Z669,Z669⟩,⟨Z1470,(R Z5364 u86 86),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6546,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7235,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4777 u84 84) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u88 Z1646 88),Z5579,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u36 Z2666 36),(R (R Z6757 u40 40) u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3680,Z7396,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7575,(R u65 Z22 65)⟩,⟨Z934,(R Z4848 u126 126),Z934,Z934⟩,⟨Z1765,(R Z5679 u126 126),Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z6810,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z4132,(R (R Z7750 u40 40) u104 104),Z244⟩,⟨(R u88 Z1228 88),Z5159,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2016,Z6070,Z2016,Z2016⟩,⟨Z3006,Z6987,Z3006,Z3006⟩⟩,⟨⟨Z478,Z4316,Z478,Z478⟩,⟨Z1355,(R Z5280 u84 84),Z1355,Z1355⟩,⟨Z2304,Z6402,Z2304,Z2304⟩,⟨Z3196,(R (R (R Z7152 u40 40) u74 74) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z721,(R Z4550 u126 126),Z721,Z721⟩,⟨Z1503,(R Z5406 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2531 113),(R (R Z6634 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R (R Z7277 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,Z7637,(R u1 Z39 1)⟩,⟨Z978,(R Z5061 u84 84),Z978,Z978⟩,⟨(R u36 Z1828 36),(R Z5796 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2837 127),Z6847,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4192 u84 84) u86 86),(R (R Z7781 u40 40) u104 104),(R Z294 u86 86)⟩,⟨Z1265,(R (R Z5195 u84 84) u86 86),Z1265,Z1265⟩,⟨Z2139,(R Z6128 u74 74),Z2139,Z2139⟩,⟨(R u127 Z3057 127),Z7027,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4364,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1393,(R (R Z5312 u84 84) u126 126),Z1393,Z1393⟩,⟨Z2343,Z6448,Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z7175,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4656 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1519,(R Z5463 u126 126),Z1519,Z1519⟩,⟨(R u49 Z2551 49),Z6690,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,Z7332,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R (R Z7670 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1048,(R (R Z5081 u86 86) u106 106),Z1048,Z1048⟩,⟨Z1900,(R Z5868 u126 126),Z1900,Z1900⟩,⟨(R u88 Z2892 88),(R Z6884 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4234 u84 84),Z7833,(R u79 Z335 79)⟩,⟨Z1296,(R Z5223 u84 84),Z1296,Z1296⟩,⟨Z2155,Z6172,Z2155,Z2155⟩,⟨Z3101,(R (R (R Z7061 u40 40) u74 74) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z621 15),Z4428,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1423 76),(R Z5341 u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u48 Z2362 48),Z6500,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3271 63),Z7216,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4751 u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5533,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3618,Z7356,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3992,(R (R Z7715 u40 40) u104 104),(R u76 Z178 76)⟩,⟨Z1129,Z5115,Z1129,Z1129⟩,⟨(R (R Z1948 u40 40) u54 54),(R (R Z6002 u40 40) u104 104),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u113 Z2958 113),Z6927,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4267 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1319,(R (R Z5246 u84 84) u126 126),Z1319,Z1319⟩,⟨Z2238,Z6248,Z2238,Z2238⟩,⟨Z3120,(R Z7117 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z688,Z4494,Z688,Z688⟩,⟨Z1480,(R Z5368 u86 86),Z1480,Z1480⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6554,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3395,Z7243,Z3395,Z3395⟩⟩,⟨⟨Z876,(R Z4785 u86 86),Z876,Z876⟩,⟨Z1655,(R Z5586 u126 126),Z1655,Z1655⟩,⟨Z2684,Z6761,Z2684,Z2684⟩,⟨Z3697,(R (R Z7427 u40 40) u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,Z7584,(R u65 Z26 65)⟩,⟨Z940,Z4854,Z940,Z940⟩,⟨Z1809,(R Z5691 u106 106),Z1809,Z1809⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6825,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨Z263,Z4148,Z7755,Z263⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5164 u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2027 u104 104),Z6082,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3015 u106 106),(R (R Z6994 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z484,Z4326,Z484,Z484⟩,⟨Z1369,(R (R Z5285 u84 84) u106 106),Z1369,Z1369⟩,⟨(R Z2319 u47 47),Z6412,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3201 u54 54),(R (R (R Z7157 u40 40) u74 74) u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z727 15),Z4600,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1507,(R Z5415 u86 86),Z1507,Z1507⟩,⟨(R u113 Z2535 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,Z7286,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3849,(R (R Z7645 u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z985,(R (R Z5066 u84 84) u106 106),Z985,Z985⟩,⟨(R u36 Z1838 36),(R Z5810 u126 126),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2847 127),Z6859,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4200 u84 84),(R (R Z7797 u40 40) u104 104),(R Z298 u86 86)⟩,⟨Z1283,(R (R Z5200 u84 84) u86 86),Z1283,Z1283⟩,⟨Z2143,(R Z6136 u74 74),Z2143,Z2143⟩,⟨Z3068,(R Z7037 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z601 76),Z4372,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1398,(R Z5316 u86 86),Z1398,Z1398⟩,⟨Z2348,Z6460,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7182,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4672 u106 106) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1532,(R Z5489 u106 106),Z1532,Z1532⟩,⟨(R u113 Z2571 113),Z6714,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3585,Z7338,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,Z7679,(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),(R Z5086 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1911,Z5964,Z1911,Z1911⟩,⟨Z2912,Z6901,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),(R Z4246 u84 84),Z7841,(R u79 Z344 79)⟩,⟨Z1300,(R (R Z5228 u84 84) u106 106),Z1300,Z1300⟩,⟨(R Z2212 u47 47),Z6190,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3108,(R Z7096 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),Z4448,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u76 Z1430 76),(R Z5350 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2367,Z6522,Z2367,Z2367⟩,⟨(R u127 Z3295 127),Z7224,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4759,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5557,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6748,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3637,Z7367,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4006,Z7724,(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),Z5125,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u118 Z1958 118),Z6012,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2976,Z6934,Z2976,Z2976⟩⟩,⟨⟨Z406,(R Z4282 u86 86),Z406,Z406⟩,⟨Z1327,(R Z5255 u84 84),Z1327,Z1327⟩,⟨(R u48 Z2243 48),(R (R Z6268 u40 40) u104 104),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3124,(R Z7127 u74 74),Z3124,Z3124⟩⟩,⟨⟨Z694,(R Z4512 u126 126),Z694,Z694⟩,⟨Z1490,(R (R Z5383 u86 86) u106 106),Z1490,Z1490⟩,⟨(R u49 Z2509 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,Z7248,Z3417,Z3417⟩⟩,⟨⟨Z888,(R Z4796 u86 86),Z888,Z888⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6768,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3719,Z7439,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3800,Z7596,(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R Z4886 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1814 u100 100),(R Z5724 u126 126),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R Z6832 u40 40) u104 104),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨Z272,Z4170,Z7762,Z272⟩,⟨Z1236,(R Z5175 u106 106),Z1236,Z1236⟩,⟨Z2084,Z6098,Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z7006,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4343 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1376,(R (R Z5296 u84 84) u106 106),Z1376,Z1376⟩,⟨Z2329,(R (R Z6424 u40 40) u104 104),Z2329,Z2329⟩,⟨(R u63 Z3234 63),(R Z7162 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4624 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1511,Z5420,Z1511,Z1511⟩,⟨(R u113 Z2539 113),Z6658,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3534,Z7295,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7651,(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5072 u84 84) u126 126),Z1023,Z1023⟩,⟨Z1873,(R Z5844 u106 106),Z1873,Z1873⟩,⟨Z2855,(R (R Z6866 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),(R Z4208 u84 84),(R (R Z7819 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1288,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1288,Z1288⟩,⟨Z2147,(R Z6146 u74 74),Z2147,Z2147⟩,⟨Z3087,(R Z7043 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z611 76),(R Z4396 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1405,(R Z5328 u86 86),Z1405,Z1405⟩,⟨(R u48 Z2352 48),Z6474,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3261 127),Z7187,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4692 u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1549 u126 126),Z5509,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u113 Z2575 113),Z6722,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3594,Z7343,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3915,Z7693,(R u65 Z128 65)⟩,⟨Z1075,Z5102,Z1075,Z1075⟩,⟨Z1920,Z5984,Z1920,Z1920⟩,⟨(R u113 Z2940 113),Z6912,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4255 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,(R Z5233 u84 84),Z1304,Z1304⟩,⟨Z2219,Z6200,Z2219,Z2219⟩,⟨Z3112,(R Z7104 u74 74),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z657 79),(R Z4466 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u76 Z1439 76),(R (R Z5356 u86 86) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6538,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4768 u84 84) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1629,(R Z5567 u106 106),Z1629,Z1629⟩,⟨Z2647,Z6753,Z2647,Z2647⟩,⟨Z3656,Z7385,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4032,Z7731,(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),Z5136,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u118 Z1969 118),(R Z6030 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2981,Z6942,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z424 1),(R Z4292 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1336,(R (R Z5261 u84 84) u106 106),Z1336,Z1336⟩,⟨(R u48 (R u36 Z2253 36) 48),Z6306,(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,⟨(R u127 Z3162 127),(R Z7132 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z707,(R Z4526 u106 106),Z707,Z707⟩,⟨Z1494,(R (R Z5390 u86 86) u106 106),Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6590,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,Z7256,Z3456,Z3456⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4817,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5623,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6774,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3735,(R (R Z7470 u40 40) u104 104),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31033 ok31033)
