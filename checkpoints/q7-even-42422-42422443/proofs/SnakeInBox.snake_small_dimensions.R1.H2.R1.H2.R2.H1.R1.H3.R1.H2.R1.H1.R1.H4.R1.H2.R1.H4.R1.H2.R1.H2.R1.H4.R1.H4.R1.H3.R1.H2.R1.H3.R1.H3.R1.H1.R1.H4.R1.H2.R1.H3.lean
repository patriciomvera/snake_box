import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s11620 : Store4 := (node (node (node (node (node (lf 155655) (lf 532543) (lf 3391803) (lf 14965735432)) (node (lf 46732801155093) (lf 121509793849485) (lf 13086916632) (lf 105014769844266)) (node (lf 2214797329) (lf 1827035) (lf 138549404860536) (lf 666609716570521612)) (node (lf 64325255864341) (lf 16846315707) (lf 918820091528314908) (lf 108857557303332))) (node (node (lf 1409392645) (lf 1630403) (lf 3490135) (lf 105013292859412)) (node (lf 31337759285257) (lf 1513252360850833424) (lf 102265520603180) (lf 122608700719172)) (node (lf 10847144912192639614982) (lf 6912794663) (lf 98961684070416) (lf 801717703244398604)) (node (lf 93696104730989123407855638) (lf 14093889000144529899582) (lf 113254932742188) (lf 7231970447087142141994))) (node (node (lf 9597722763) (lf 4899528713) (lf 3187075) (lf 12818104356)) (node (lf 85835946946058649289785356) (lf 64327672045589) (lf 1135006073083625524) (lf 134155384815704)) (node (lf 59927477723149) (lf 16577880243) (lf 119854821228560) (lf 1098959680723779604)) (node (lf 67623924949035) (lf 3326217) (lf 8043699249423435006004) (lf 107759387836472))) (node (node (lf 3154239499) (lf 59928551710789) (lf 100066497314832) (lf 134155384815652)) (node (lf 10551816850932691550222) (lf 1810525) (lf 10939433024) (lf 107756703219720)) (node (lf 8929061901273685835922) (lf 16577880247) (lf 113254932742168) (lf 990885382684229668)) (node (lf 68723839311925) (lf 3195173) (lf 8053751880) (lf 68723839311925)))) (node (node (node (lf 1204357) (lf 1564859) (lf 3408193) (lf 12818677768)) (node (lf 83418980840616371454885892) (lf 120960038027404) (lf 89620667007004) (lf 122607492595762)) (node (lf 532513) (lf 1585337443753328672) (lf 4295163920) (lf 882782497342259212)) (node (lf 64324987297813) (lf 68727329366109) (lf 98961684070444) (lf 93462246801446))) (node (node (lf 10000375941) (lf 97926681115941660810297348) (lf 3162467) (lf 1004400583371014164)) (node (lf 84628054252200188107210772) (lf 8929206034056095482002) (lf 112161125400620) (lf 108864469827654)) (node (lf 128654337392778) (lf 15772246187) (lf 100063611633680) (lf 76971719983116)) (node (lf 135252682399894) (lf 137455464071358) (lf 119852807913516) (lf 846770195682263082))) (node (node (lf 1155085) (lf 1663051) (lf 3416479) (lf 14965735460)) (node (lf 85837127663781805736230924) (lf 5973401673) (lf 1135007172595253302) (lf 76968229961736)) (node (lf 61026049810471) (lf 68727597867061) (lf 4295327768) (lf 81369766494228)) (node (lf 7010609527555859234970) (lf 3293453) (lf 981883680853753908) (lf 891820484265033796))) (node (node (lf 1140957193) (lf 6241755205) (lf 112161125400592) (lf 105015977410598)) (node (lf 1269911) (lf 51133398294557) (lf 112161125400648) (lf 134148203511816)) (node (lf 31339638579221) (lf 113643749955258445950812216) (lf 963882476215304216) (lf 1098976173398310948)) (node (lf 33538661785629) (lf 3326245) (lf 1135019264605585484) (lf 33538661785629)))) (node (node (node (lf 1335431) (lf 96718788228421268288241696) (lf 3522881) (lf 105012756152332)) (node (lf 98966516703364) (lf 122059683872910) (lf 89620667236380) (lf 12818513976)) (node (lf 352291) (lf 1990891) (lf 98959536521232) (lf 846753699786440716)) (node (lf 134153036538034) (lf 114852675792886373586534460) (lf 100061195714604) (lf 801734195918815274))) (node (node (lf 4764803079) (lf 56630687948871) (lf 3285391) (lf 1004411578487455764)) (node (lf 3959644179) (lf 51132995624981) (lf 10939727916) (lf 111063493083210)) (node (lf 24741897609229) (lf 7449731119) (lf 5637668880) (lf 846753703007846412)) (node (lf 35737953558553) (lf 8658034753) (lf 1135026961187029036) (lf 846774590507515954))) (node (node (lf 24740957888517) (lf 129206509478091) (lf 10939293712) (lf 122609103093796)) (node (lf 121508719730829) (lf 5973385289) (lf 102265520816186) (lf 81366276538376)) (node (lf 32439284441139) (lf 16913441010) (lf 98960341893144) (lf 81371108933652)) (node (lf 9224227823600260169882) (lf 3277077) (lf 102262635036730) (lf 120953527566424))) (node (node (lf 5570207763) (lf 6241755149) (lf 119857706909712) (lf 12818513958)) (node (lf 1564823) (lf 8389369885) (lf 119857706909768) (lf 103359999082504)) (node (lf 29140480991253) (lf 2056315) (lf 8053751832) (lf 134148203675684)) (node (lf 103916399665309) (lf 3391789) (lf 1135020364117213262) (lf 103916399665309)))) (node (node (node (lf 7158066364012550996100) (lf 581699) (lf 3195211) (lf 122604942458892)) (node (lf 12282159251) (lf 630857) (lf 89620667629596) (lf 1004423675799896124)) (node (lf 10773132750418740527108) (lf 7852630117) (lf 8053424144) (lf 6936741460621285212172)) (node (lf 31339772796951) (lf 1056891) (lf 5637668908) (lf 909820588183715882))) (node (node (lf 9740205138888510980100) (lf 963883583311200390) (lf 3252619) (lf 1004423673115541524)) (node (lf 14698127515) (lf 64327672078421) (lf 98966985769012) (lf 122609640243282)) (node (lf 59926403964941) (lf 16577896691) (lf 112158239719440) (lf 76973062422540)) (node (lf 66524816023605) (lf 3293443) (lf 98964100087860) (lf 9002857882564526833714))) (node (node (lf 112160656171146) (lf 5167996997) (lf 85766403489808) (lf 14965997604)) (node (lf 8117414155484147122316) (lf 5973286937) (lf 1135009371618508858) (lf 1098959680723648520)) (node (lf 92487031319405306755432466) (lf 2023543) (lf 100063611633688) (lf 93462246801444)) (node (lf 68723839311931) (lf 3490077) (lf 8053653568) (lf 68723839311931))) (node (node (lf 14161191059) (lf 59928551661581) (lf 138549404860432) (lf 134153237332006)) (node (lf 8191210140627507527822) (lf 139103053652125) (lf 119857706909780) (lf 108857557303304)) (node (lf 33538930286613) (lf 16980599027) (lf 1134992876326191132) (lf 103361341259812)) (node (lf 103916332548252) (lf 3162419) (lf 122605478772744) (lf 103916332548252))))) (node (node (node (node (lf 77978150488493595035746308) (lf 516155) (lf 3506491) (lf 111063492804616)) (node (lf 46732801187861) (lf 121509793800333) (lf 10939727896) (lf 122607492333618)) (node (lf 4362346521) (lf 1827031) (lf 2952986640) (lf 765688905285795852)) (node (lf 33538661720085) (lf 16846250171) (lf 8043699236229295472668) (lf 7248478244))) (node (node (lf 2483134469) (lf 1663171) (lf 3318163) (lf 122605478903828)) (node (lf 48929945329673) (lf 1089990970954113218) (lf 10939269164) (lf 909835989198389318)) (node (lf 32438747504683) (lf 1925227) (lf 981883680853491728) (lf 6936777489418304241676)) (node (lf 104465887019158) (lf 2056439) (lf 8053653548) (lf 7748479281151949111338))) (node (node (lf 11476770955) (lf 5973286981) (lf 3219847) (lf 105014769303588)) (node (lf 85837127663781805736280084) (lf 1761367) (lf 837769597188259894) (lf 122610311331932)) (node (lf 11068316684945203691532) (lf 16846315699) (lf 1135026961187029008) (lf 6936741465019331723284)) (node (lf 94905178124558541550665754) (lf 3178765) (lf 927840484922605620) (lf 120952453791800))) (node (node (lf 3154239495) (lf 42336231399437) (lf 102265520603152) (lf 105014769303590)) (node (lf 1319067) (lf 6241869909) (lf 119857706909760) (lf 108856349065224)) (node (lf 1482805) (lf 16577650871) (lf 5637734424) (lf 93465736462372)) (node (lf 35738221912093) (lf 3227941) (lf 117655797940296) (lf 35738221912093)))) (node (node (node (lf 1335429) (lf 1564855) (lf 3440961) (lf 860268902083624972)) (node (lf 85771907383428) (lf 120960037978252) (lf 810737553593761820) (lf 1004423675128807474)) (node (lf 1335331) (lf 942181) (lf 4832034832) (lf 76971719819276)) (node (lf 134702322573461) (lf 68726792364093) (lf 981883680853491756) (lf 93465736462374))) (node (node (lf 13221601413) (lf 13691822274) (lf 3260771) (lf 122605479067668)) (node (lf 1269787) (lf 51133264076883) (lf 10939433004) (lf 1004418179181199434)) (node (lf 1053944578863022218) (lf 68726792429613) (lf 102260219002896) (lf 76973062160396)) (node (lf 35737953558581) (lf 8658067577) (lf 138546787287084) (lf 882798992701292586))) (node (node (lf 24740957921293) (lf 58829979639883) (lf 3359103) (lf 122608163455012)) (node (lf 103914386137229) (lf 8120901719) (lf 102265520652346) (lf 765688905285599240)) (node (lf 11142112669538808283150) (lf 66528305913909) (lf 4832198680) (lf 1098959680723943444)) (node (lf 9224227824150620029098) (lf 3375377) (lf 100060390490166) (lf 990899676335767620))) (node (node (lf 10035172900632860393480) (lf 7315497029) (lf 113260637044752) (lf 107764957872166)) (node (lf 1564827) (lf 68725718605853) (lf 113260637044808) (lf 93465736462344)) (node (lf 64325255864371) (lf 13872496543863466033208) (lf 112158239719448) (lf 103358120001572)) (node (lf 68723570810925) (lf 3162407) (lf 963882478497087564) (lf 68723570810925)))) (node (node (node (lf 1204363) (lf 11806492703664705601568) (lf 3547567) (lf 1004410478438940684)) (node (lf 1237015) (lf 122059683840142) (lf 918823944650850332) (lf 14965997624)) (node (lf 417827) (lf 1925283) (lf 4295327760) (lf 76971719835660)) (node (lf 134152566751380) (lf 139104664395965) (lf 100063611633708) (lf 6936777505910978658346))) (node (node (lf 13355835527) (lf 117661570228418) (lf 3482023) (lf 1004413777510744084)) (node (lf 3959644171) (lf 64327135158341) (lf 138549404860460) (lf 122609103372362)) (node (lf 59926403964965) (lf 1990771) (lf 8053587984) (lf 9002857861673805905932)) (node (lf 66524816023607) (lf 1056833) (lf 8053653550) (lf 97862440910898))) (node (node (lf 81000834017446539126980612) (lf 8043708269824413548682) (lf 138549404860483) (lf 115461539381284)) (node (lf 6936696433977169445004) (lf 8120901717) (lf 963872585778118714) (lf 801722100888010760)) (node (lf 32439284424723) (lf 138554908754100) (lf 98964099989528) (lf 93461307244580)) (node (lf 1548349) (lf 3293461) (lf 927843783457488954) (lf 1548349))) (node (node (lf 3422740499) (lf 7315496973) (lf 119859854393360) (lf 120959097602086)) (node (lf 1826967) (lf 139103053766861) (lf 10939727944) (lf 891820483057057800)) (node (lf 64324987412517) (lf 8389615707) (lf 117655797940248) (lf 882808885621522468)) (node (lf 139100906021045) (lf 3457325) (lf 9298140911126400680014) (lf 139100906021045)))) (node (node (node (lf 872488965) (lf 614467) (lf 3211601) (lf 1004423672578670604)) (node (lf 12282159239) (lf 5167980561) (lf 1134996726765027356) (lf 1004418178778546244)) (node (lf 10773348923200854310916) (lf 7315693605) (lf 8053440528) (lf 7231889365801174908940)) (node (lf 31339772698647) (lf 1056887) (lf 119852807749676) (lf 93464394399786))) (node (node (lf 9740205143286557491204) (lf 4899528773) (lf 3424633) (lf 105013293449236)) (node (lf 14698373275) (lf 51133264076821) (lf 98966985834548) (lf 122610311200856)) (node (lf 33538124849165) (lf 16846332147) (lf 113257751363600) (lf 81367618846740)) (node (lf 66524279119897) (lf 3318163) (lf 1135006070465888308) (lf 103359999082552))) (node (node (lf 918820095354028164) (lf 6241755211) (lf 10939105296) (lf 120959097602084)) (node (lf 8117414157133615890572) (lf 8120901657) (lf 10939334720) (lf 93461307228168)) (node (lf 102816619602099) (lf 8121147479) (lf 4832362520) (lf 846770192460890148)) (node (lf 68723570860077) (lf 3408159) (lf 113255335444544) (lf 68723570860077))) (node (node (lf 14161436819) (lf 59929625468941) (lf 10939105304) (lf 105014769418282)) (node (lf 2214830097) (lf 138553297944780) (lf 13087211604) (lf 108858899480584)) (node (lf 64325524332597) (lf 16980599019) (lf 810733699129049116) (lf 1098981670956531748)) (node (lf 138551150198964) (lf 3309875) (lf 12818087944) (lf 138551150198964))))) (node (node (node (node (lf 1106053) (lf 516151) (lf 3350935) (lf 14965997576)) (node (lf 83417800140907063963435012) (lf 120960038027460) (lf 13087211544) (lf 1004406082942500914)) (node (lf 4362346513) (lf 1827023) (lf 98959536357392) (lf 76969572335628)) (node (lf 64325524299813) (lf 16846119099) (lf 819754091852234796) (lf 120953527566372))) (node (node (lf 2483200005) (lf 1728707) (lf 3490145) (lf 105013292875796)) (node (lf 48932092846101) (lf 981902380672499858) (lf 10939334700) (lf 122608834773062)) (node (lf 58827831894059) (lf 7315742795) (lf 98964099989520) (lf 801717705391882252)) (node (lf 135252682399922) (lf 2056415) (lf 112155823800364) (lf 846770194340085802))) (node (node (lf 13624254603) (lf 4899512329) (lf 3375485) (lf 105015306240036)) (node (lf 85837127663781805736280076) (lf 12618104419557713788950) (lf 100066497396790) (lf 1099000919389798492)) (node (lf 11068532865973856059404) (lf 16309182643) (lf 85767544340504) (lf 801722101290909716)) (node (lf 94905178124558541550600218) (lf 3195149) (lf 8043708256622689763380) (lf 7248478264))) (node (node (lf 5301985295) (lf 59929625469003) (lf 10939269136) (lf 105015306240038)) (node (lf 1564833) (lf 8389369947) (lf 10939727936) (lf 5905874952)) (node (lf 33538930286643) (lf 66528305946681) (lf 117653516124184) (lf 97860293378084)) (node (lf 68723839311917) (lf 3260709) (lf 119854821228616) (lf 68723839311917)))) (node (node (node (lf 1138823) (lf 11806208975238779568160) (lf 3473729) (lf 105012755988492)) (node (lf 98966516703378) (lf 5302214727) (lf 837759151358033948) (lf 1099000916571226162)) (node (lf 303139) (lf 942183) (lf 119852807421968) (lf 76973061996556)) (node (lf 134702859460757) (lf 114852675792889672658288700) (lf 1135006070465789996) (lf 103358120001574))) (node (node (lf 13221666949) (lf 13222035588) (lf 3244397) (lf 1004406080929234964)) (node (lf 3959660571) (lf 64327403610195) (lf 117658683621420) (lf 122609103208522)) (node (lf 1053944578863022218) (lf 13429720636300764741676) (lf 102262634922000) (lf 1098955282677432332)) (node (lf 31339772813337) (lf 1056893) (lf 981902372551442476) (lf 93465736839210))) (node (node (lf 42333143965709) (lf 99740291179273090748661770) (lf 3383707) (lf 108864469516324)) (node (lf 121506572181645) (lf 5973401625) (lf 102265520717882) (lf 76971719622664)) (node (lf 11142328850567594852366) (lf 112434528969722038816768052) (lf 8053424152) (lf 846758099712180244)) (node (lf 9224227824150620029082) (lf 3457297) (lf 100063611715638) (lf 107759388000324))) (node (node (lf 1204243) (lf 5167947789) (lf 10939432976) (lf 111063492804646)) (node (lf 1826971) (lf 8389369941) (lf 113262784528456) (lf 1098976173398310920)) (node (lf 33538661834789) (lf 13872528070710259286072) (lf 981897974504865816) (lf 5906038820)) (node (lf 68723570810909) (lf 3309863) (lf 9298140910026889052236) (lf 68723570810909)))) (node (node (node (lf 1335435) (lf 11806492703664705568800) (lf 3293509) (lf 891817738975625228)) (node (lf 3691192343) (lf 647241) (lf 89620667334684) (lf 122610311200824)) (node (lf 1400995) (lf 1990819) (lf 4832198672) (lf 6567806579146423091212)) (node (lf 1098981675319574676) (lf 139105000128732) (lf 102260219002924) (lf 801734199408476202))) (node (node (lf 40133852274697) (lf 113263053914246) (lf 3277173) (lf 1004418175557320724)) (node (lf 6107389979) (lf 46734814781461) (lf 10939334702) (lf 122609640079442)) (node (lf 33538124898317) (lf 7852679251) (lf 112155286896656) (lf 882782498684698636)) (node (lf 66524279136281) (lf 3162371) (lf 819754092523339828) (lf 1098976173398360114))) (node (node (lf 85771370446980) (lf 8634058124478159274122) (lf 10938941456) (lf 122609640030244)) (node (lf 8117288054694580748428) (lf 5973385241) (lf 981886984287633466) (lf 81369766199304)) (node (lf 92487031319406406334308386) (lf 16443654324) (lf 100059853537304) (lf 103358119854116)) (node (lf 35738222026797) (lf 3424537) (lf 112155286896704) (lf 35738222026797))) (node (node (lf 5570453523) (lf 59929625468997) (lf 10939727888) (lf 122610311200806)) (node (lf 1564815) (lf 121510733389981) (lf 138549404860488) (lf 107758045659144)) (node (lf 64324987412501) (lf 8389615675) (lf 810733698323677212) (lf 103359999082532)) (node (lf 139100906021021) (lf 3359023) (lf 105012755791880) (lf 139100906021021)))) (node (node (node (lf 1409359877) (lf 680003) (lf 3342673) (lf 105012756578316)) (node (lf 14429905047) (lf 630801) (lf 98966985670700) (lf 122608700555332)) (node (lf 10773348927598900822020) (lf 7852564517) (lf 819754091852234768) (lf 765688908372852748)) (node (lf 30239992635415) (lf 1056879) (lf 8053588012) (lf 93465736577066))) (node (node (lf 2885787659) (lf 40136939708425) (lf 3449251) (lf 122605479493652)) (node (lf 1286173) (lf 48933972254741) (lf 918833290969448500) (lf 12818677848)) (node (lf 59927477723173) (lf 16443662547) (lf 119852807913488) (lf 846758097832935444)) (node (lf 66524816023577) (lf 3211529) (lf 98964100153396) (lf 1098981670956531768))) (node (node (lf 112160656171140) (lf 7315497035) (lf 10939121680) (lf 122610311200804)) (node (lf 270363) (lf 51133398278219) (lf 112161125400640) (lf 97859890610184)) (node (lf 8929043885775664726162) (lf 8121147447) (lf 8053587992) (lf 882798990016725028)) (node (lf 35738221977645) (lf 3490079) (lf 112158239719496) (lf 35738221977645))) (node (node (lf 1220629) (lf 121509793849541) (lf 102265520603160) (lf 105014769680426)) (node (lf 4362346525) (lf 121510666272924) (lf 138549404860500) (lf 7248478216)) (node (lf 31339638464533) (lf 16980599003) (lf 9297969746852769595420) (lf 107758045659172)) (node (lf 138551150198940) (lf 3424567) (lf 12818104328) (lf 138551150198940))))) (node (node (node (node (lf 1138821) (lf 516143) (lf 3375425) (lf 122610311200776)) (node (lf 83418980840614172431630340) (lf 112713499443340) (lf 138549404860440) (lf 1004413779524010034)) (node (lf 270353) (lf 761945) (lf 100059182202896) (lf 846753699786424332)) (node (lf 64325524299797) (lf 2072701) (lf 98960341893164) (lf 801734195516096550))) (node (node (lf 4630814725) (lf 97926681079912863791333380) (lf 3514795) (lf 1004396185324437524)) (node (lf 48932092846089) (lf 1089990970752647314) (lf 13086818348) (lf 1004423676470984774)) (node (lf 102266058326154) (lf 7315742763) (lf 100059853537296) (lf 882782497342423052)) (node (lf 1107989974220161174) (lf 2023647) (lf 117653516222508) (lf 8117414162626811232298))) (node (node (lf 13624500363) (lf 5973286921) (lf 3391869) (lf 122607492284452)) (node (lf 85837127663780156267462668) (lf 5973401685) (lf 100066497462326) (lf 666609712007053320)) (node (lf 25841409253391) (lf 2007157) (lf 100059182366744) (lf 846758097833099284)) (node (lf 103916399648939) (lf 3244301) (lf 963869282075836468) (lf 103361341489212))) (node (node (lf 13892706439) (lf 59928551710733) (lf 13086818320) (lf 12818251814)) (node (lf 1826977) (lf 6241869853) (lf 138549404860480) (lf 7248052232)) (node (lf 31339638579237) (lf 13872528070710259515448) (lf 8053653528) (lf 846774590507466788)) (node (lf 68723839311901) (lf 3309861) (lf 981896874993287244) (lf 68723839311901)))) (node (node (node (lf 1204359) (lf 11806492703664705601592) (lf 3506497) (lf 105012756004876)) (node (lf 810733704834072708) (lf 122059683872966) (lf 89620667170844) (lf 122608163455032)) (node (lf 319523) (lf 106994141370981130044981282) (lf 8053260304) (lf 765688905285812236)) (node (lf 103366241173652) (lf 114852675792889672121417788) (lf 100059853537324) (lf 103361341259814))) (node (node (lf 2617319431) (lf 112163408068740) (lf 3342701) (lf 1004410478975811604)) (node (lf 6107144219) (lf 51132995625029) (lf 119857706909740) (lf 1004423676739420234)) (node (lf 33538124898341) (lf 110016824868412175078228012) (lf 4832362512) (lf 846753701665669132)) (node (lf 66524279136309) (lf 8658067521) (lf 119854821228588) (lf 990885383758381098))) (node (node (lf 42334217707533) (lf 120410416455883) (lf 3506559) (lf 111063492804644)) (node (lf 121508719730837) (lf 66526426882073) (lf 918836589504331834) (lf 76973061799944)) (node (lf 1466419) (lf 112434676543674628493180980) (lf 819754091852234776) (lf 9002857866071852417044)) (node (lf 9224227824150619963546) (lf 3490065) (lf 100063611781174) (lf 108858899628102))) (node (node (lf 3422724115) (lf 7315628109) (lf 117658683621392) (lf 115461539381286)) (node (lf 1237135) (lf 6241820701) (lf 10939433032) (lf 5906038792)) (node (lf 64325524299827) (lf 13872528070710125068344) (lf 119852807913496) (lf 7248216100)) (node (lf 68723570745373) (lf 3375405) (lf 981897974504915022) (lf 68723570745373)))) (node (node (node (lf 1335443) (lf 565315) (lf 3342661) (lf 105012756414476)) (node (lf 5838675991) (lf 647185) (lf 981874339434151964) (lf 12818677816)) (node (lf 1466531) (lf 133056612024482) (lf 113254932512784) (lf 765688906225369100)) (node (lf 31339772796967) (lf 139104999932092) (lf 4832362540) (lf 846770192461004842))) (node (node (lf 9739988966106397196292) (lf 117661100425350) (lf 3309941) (lf 122605479329812)) (node (lf 12550643867) (lf 64327135158293) (lf 837768497676632116) (lf 1004423677276291154)) (node (lf 59927477723179) (lf 7852679219) (lf 8053653520) (lf 882782500026875916)) (node (lf 35737953542169) (lf 3227907) (lf 819754096281436212) (lf 846774593728774194))) (node (node (lf 112159649513604) (lf 1679437) (lf 89620666875920) (lf 12818513956)) (node (lf 8117414157133615939732) (lf 8120901705) (lf 102265521111098) (lf 81371108376584)) (node (lf 92487031301390908245950482) (lf 138554908754100) (lf 100060390408216) (lf 801734195516096548)) (node (lf 35738222026781) (lf 3391773) (lf 113254932742208) (lf 35738222026781))) (node (node (lf 12013707411) (lf 51132458639373) (lf 13087211536) (lf 12818677798)) (node (lf 1826959) (lf 139103053766813) (lf 1135019267223158860) (lf 107759387836424)) (node (lf 33538930286629) (lf 8255135803) (lf 85766202294300) (lf 990895278289027108)) (node (lf 139100905971869) (lf 3506479) (lf 105013292728328) (lf 139100905971869)))) (node (node (node (lf 2483101701) (lf 1614019) (lf 3424599) (lf 122604942622732)) (node (lf 13745439023113) (lf 598033) (lf 100066497314860) (lf 1004423676336767044)) (node (lf 88255274414894044026257412) (lf 6778560549) (lf 98960341893136) (lf 765688909715030028)) (node (lf 65424633258023) (lf 1007727) (lf 138546787123244) (lf 1098971775351849002))) (node (node (lf 5033271307) (lf 5973286983) (lf 3539321) (lf 1099000914557960212)) (node (lf 51129237020685) (lf 51132995510293) (lf 981883685752750132) (lf 14966161496)) (node (lf 59926403915789) (lf 16443662515) (lf 138546787287056) (lf 81369766330388)) (node (lf 1531963) (lf 3227913) (lf 918833285667848244) (lf 107758045659192))) (node (node (lf 3154255887) (lf 51132458688581) (lf 98966985670672) (lf 12818677796)) (node (lf 221207) (lf 9224371956933029609626) (lf 113260637044800) (lf 3758391304)) (node (lf 8929061900174174208146) (lf 7986667575) (lf 112155286896664) (lf 93464394285092)) (node (lf 35738221977629) (lf 3178789) (lf 113257751363656) (lf 35738221977629))) (node (node (lf 29138736029715) (lf 112713566560397) (lf 10939269144) (lf 1004423674591936554)) (node (lf 270365) (lf 138553297944732) (lf 1135026963804553306) (lf 666609713080860684)) (node (lf 64325255864357) (lf 16980598971) (lf 1134992876326354972) (lf 107759387836452)) (node (lf 138551150149788) (lf 3359035) (lf 12818251784) (lf 138551150149788))))))
set_option maxRecDepth 524288 in
private def p11620 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x158c33583d3010e189413682590c1e19b401480cd0741158e1e98087086e18921e9c5650c8205bc0b1825707a619ac14186770c1e0c6c29b855d0a830f8c216832c87a7095c1a2c5650c8205bc0b1831f004e047c1f3841502c3085c12285fc810f021c1a28641004a05bc0b181610a8219cc2b183e707a60bbc0424541810e15c42a0866a8ae3158c1f383c90aca08bc30785fd045609f43368677007e17320b0c1610ccd159632082cf0cc604cc33b4087868a1904012816f02c617f42b183e707a6021c05086668ac7190401285630c820c6c33b45638c8205bc0b1811c859f190429d82ce8a830af4338434580e201bc337807b0cc9058605085fc80f70824105807b068a058229bc3270a6e198a29dc2090a5914e62ce81b10b2514de1048323064a04b4023866c8a5b010c0934525804a021c223c09102390d0e00f85fc82df082c0b78666859f19dc09f860e858b0b3c162434186860d0221ec375071d0466012811887c3007c18e817f007700ec1f0811c85b307bc091843c858b025c1ad82c485a3053c0cac34703290b36223857105a2159a164c2cd05b20b22166c2cd0bc60b6c2b242cd85960b342b342c985ae0b242b9451b86b60da223bc2db02d5113e16c82d50bc1111e16b82d30ac510c62238128884f07540918426880310042aa43f98212048c0ea8377016a0fe40e28401880210221ebc3d702410a6608483f8820f113408385330212146c28c847708ea14dc02e82990a720be41f783970a82074c0fa83f90a5a101c0918377016a0ffc0e243f382e61e7a083c29f053a168c2d985d9020e17441bf81f5072e0be42ee410780be0a7c14e810703aa048c1fc840706f60ffc090839f038a02d42f2844d0bba0fbe1798430828b048c0ea814507de0fcc1bd840d02420e742aa444d889a14ec14a8536889b0a7c14b85de889706ac294444980520152223c32905210b7e1be82de8887155406283d9081d0d061a083a888830cc4090441383ce104a21ec0ad06ea071221cc3af086b15541c78429081110ce09181c488630df405cc0b905bd10ae292829f0b79105e1f48416813302640d443db86f20f6a213c0b506ee0712211c71d027e1eb2208c37b07fe10440904413875e155216fc24f05bd10461cf81c487f30ecc2aa43a1808a016a1ccc3990aa90c6607083a0861f106c187424d803e1cca10ac3190bd506b607d81ac840304e41fc4119821a04620a6c20104290486103814c821f043c090414b840e052a113c21b04990476086811c823f043408f4159822605620aac11302a908461008210841f0804107420d8402083210bc217044d1016209841081c3109c07043d9884e0f621e7c427079d0fa620283e8878310141e040038846000a1e4c42307910fce21983f2883f10f420f44298892111a200c44908010fc622483f0877311341dc43ff889a0ffa20dc43108690f1e21c83c687bb110c20d43b788820eda101c44104050e8622783a08773112c1d0430f88560c3a1dbc429061d03861ee80e080070ee400143b5876e000a101c3b50005070e10181c2838b080c0e245b5821216d22a9c2090aa508be10f822e87eb088c1fa4205868a08122aec31b0ab9038e10180e2824f04540934129822a04a2115c21f04550956111825484a7088c129428f860a0a3a149c3050525069610581a48353082c0d442a3844a0a8a0e8c20903a1072e10481ca839308240e442a5844a0a9211bc221046d068e10581a2834f082c0d34161822e05820afc11702bd04b608a812c846b088411a4233844208ca153c225054d0b7e18082de8a9f08942a7412b822a04aa1e8c20b07a110de01683ea87ab10f41ea43db87b60382210c42708410ff621e83fc845308a420a84368453085c11445b587660c222a8c1090aa1154e1bf81ca887710f421d455187660c242128554845f00ac11741cd841207322a7c30106060a8a0abc11302ad073e10481ce82570ca4023812a87570eac1a4838c82df05bc2a785510b6a06f42db4551836206d42dc454f82de154c2a781b30aa11056211841487a7108c1e947658106030a109c3ad040204240f2821287f300f42e6423984420c141818238855311041fc420580f60aa20d0c20503410fd6022825287af101c1bdc44d07e90de622483d680bb0dec1bc831680b30164003805c8ec30df417b8396884b103c1c1c4270849038e1bb80b50385036e10483830751036606c80e301b51cce08d803907c30f841dec44307791bfe21683e28bd70e2413d832e8b9b006c139856b80d2014a2aec10d004604fc08f442d887210b21ddc41507760f9c08d43d186c602740d3422f850608ba048c3e508620f42046c09100120232132c32504ca0cba2acc1370ec1057608b818b02b90a46182829087d7087c117422d843e08b21e6c44107d5026e21983cc8133026c04c8018888b0ffc22684448aab080410941ad809601aa0b7c16f035a06ec0d78554835b05bc2e681ad0ab905be0dc81ab036e15620aec077067e05720b5c56b059a17aa08dc10d023500860b7816b00411b1e391870702e61cca0b5c16b0ef6059c3dc416f82de05ec0b281770ed105ae0b5817f0ecd0086010816f8d8e05bc0c287648d8f1dc40b687b480431dac3d881730f79007600e80210036007c37f4021803a1b4401186c6803b007401080250d91) (ReplayFast.packedGroup 6 0xcbc0b1813d0d320584096834d001218e40b882670d150b0e20b816082b30c840ac869e847b0c0c182823d05850cde09f86c286431b0c09f802b0c350ab60c6808c825b04b40b0c41d0cfd05661228606825b1b1420b86af055a04b430d803f0312009420c831d021a058420b86af0436080c33a802f0c0d04b636282ad0312106422284170d5e086c19b831d008604b4345836502b20c8433a43658312009418e8160825b010c0c48025082e1abc10d8337063a04340e3812d064619d419083b702c10c86181830506420b0e11986a6855b1b1431c8337063a1b0c3038695003e05fc03c851d0d6e1aec1f282ad06ca0b0a222c699027a1b0a20ec1330d851066038806f08310cde19b833508331a2c20286b687bb08b41e0c00504690d4618a8350875309742ae433b805a08b2045c00b002e022a08cc3dd083101160668448808301040228290807300e41e0841c8037006c01c407f8016005402b4037806e01fc08c41c5888a071219cc33b06720ea2220c0fb03de012c062441f86fe07421c5c10503aa155207cc6930d2203e215bc09706b60ec40a6840b07aa107c21d8441058a0adc1b44091820a1552042c025023a0244042433d867a0a8a00cc4a5094e00620d0c23700660a4206fc40b080e0ff41ff80df03410df61be847108e601721b1c1b507150cb618d832c813b0d8c04e455f8abe09ac13987268abf1f04136872a8a9f04fc3ac45098a66142229cc539027e04e43ae45398e3604cc38445338a66050409b813d0e0514ce299870702661c62299c13f0a650cbe18f8027065d0ad629c82b48a97152c2a3436786ba0d9a131c263042d153619283270f31152e3ac81390e09152609d871e8a8f1dbc39581310f3914ce09c81410eb514a629985288a73108c3af81390e1514ce09c813f0db50ad63d6873902621e0a044c2b5011114a636581330d910e8636783a10dcd108e09984228a4f1cfc050876c8a3f04bc3e3451d86360472165c2cb0a91143e17385e681a30b2c068854c8a131cc43d481310ef10d0e1d883430299016e005801500b51096212854a8a0b0b9c27841c3863e085a06fc0df03850dae14b85d686870d0c1b5444b8896141429981bb0a1114160db81b90a1d112e215851f037a14120d7c44b035e14ca225c44b037206cc28e444b889610aa1b6c35d03660db2043c529010e06f40da85268a5314cc28781b10a51145e37282410f010db61d8836c8a2b003411a44438126069a0bac09506ba05d2209c343041d0e6e25384a5062d0d4e14f829480430d4c010436f822e06920f6c1ed0aed0b2e165853886d70dbc1cd836a852b145c14a8514819303242094309875a0bb418443bb81d2069a1c5c09508850c3e187834e813b02740d44217804e0eec10b40c987161b640b886ec818f031c06e80c88a8b157c2ea81bd0bb906be29381af0a3d14de29b824704861b8229bc6e5048a1df2209c38b0dd10db61b68210859b104c166417587aa0ff421d8443015205d41b444258b4606f42cb40d18366151a02cc0d100b10e262da8425041d097612e8388807705f401d443f85ce10fa196c0230659106e012841a889f0be421b441385b6113a10bc31f042d0bce07e841285bf0bcc16f40b985ea02e2107c3b3041d085e01382168a0f045c08a847783f607fc223c0b703a1110e1ae81a0847708ec12282410f9108ee37c823b0de90a9e17a82a68883040c054411f823e0b6c2b4443f815e10fa061c0ff018510fe07f80c4886b06240ba8646885f09cc3614089804a022220dc17d02390b0616082bb0d810f4e15d82b10d6905661548113076e056419183d2869b032c04642ff808604a20b6c16d02ce05dc342416d8d1e05b434142a58bde0bb42f9425f855e097c1a6425984b21aba12ac301060a011412a402b805608b213fc301060a09fc1fa40cf819e0c0417f4225860208941c982fa82bf17bc14b853c80ef0cfc03b818b02bd099e19f8266844b08bc07380ed060210dc112423985020fd2007c30306020a940078238882f0c0418280470652095220ac27d04a50bfe1c982fe84a70c041828253000e0faa1ebc30107ad1016181830104090f5e2b782e70a89019603284408663019419883d6877f0f1c1df407986060c0403c43e9867a153a112c0d305f901e603c82a4840b08941024391875a0e421b6c40b08760db21b9c3af06e610d21e9c1bf02590e8609886ea87170e2c0b981750da10e2e36981890db90e261928540869b0b742f34267838e057a113c03f064a099c113434581fa110a044c44701110d0e202843e80270c340ab40098012004c02b432d827e046a10ac32d042a10ba197c11d082e085a167c5cb036a176203dc06f00e2191403d8652859706d40de858e8587106c1a6403b804a028401d4265807a014a10ac3e9023505be12e832c82d7047c23b856882c30f7c08e411f85860b2c0b540878a0e06cc2844029810e18940b0866b086e19041a1867704ae058433580290ce619040b78163042a183c13f866d065e047c16781330cc5047e18d811f0dfe0992197c0290ce6021c312816f07120d1210ac5370c820c6c0148673010e18940b78163027e15741f1842d065e08541a2c38b07410586014867304d20d12014c64102de058c2b285630cd60c7c013811f07ce10540148160874319a40c686788053)) (q (ReplayFast.packedGroup 6 0x31c0ea8021009a1d8425740c780420134063876109c5031e251804d0042045406382f9061204ba063c0b7053a137205bc0a908ca075422d40a9822e0454010855309ae045c08a80210aa611f408b81150042154c05483b1099502a60638117022a00842a98463015202dc26140c7822e04540108553037a132a05bc117022a00842a983d109a60b6c08084cb056e1342054c2db022e0454010855308c604040da84cb029a102c0ba80a9096d022626580ad091d0136044804d022e0454010855303ae128a026c089091203fc08b81150042154c25080ad016e013408b81150042154c250876703820b443aa81470292031c24f84a305a2081c08b83b30532103c20380e1064a0ee2063c2d1028e05241038194809b022424480ff022e04540108553094202b405b82d1024a0054005845b00aa031c06e8723009a01b43db40dd85a2052422d805f040e070406e849f032b067c1d984a281bb0b44103811707a212b425183b30532101c19084b0818f002c00a805508b61224388804d00da1e3a044c0b7018e005400580550111031e08b81150042154c1688123091a078c26540b7818e02dc08b81150042154c16884a30912116c0eb80ad00be0a642088406818f02dc08b81150042154c25040b7822a005400580550a66022408a85490ec5022608a850880b7119414b84de80430b440108089024604540ca805b01170c1c3d24089816e022c02d82ed09a1016e05b805b00fb118c14f84cc80b7016c0ca802105a2045409187a70f5204540ca82d10042048c3ad81170f2602f40458315002e14cc19580cd0e8601bc0b8807f05060a9c3d080890f45016e05b8195011600841688015022a002c02d848f091a048c0e48375075e073406e843880b702dc045802105a2016c26580ad0389016e05b819501160084168811505e6103c20383d907fe0b640e5807d027214cc09980c700b61ddc14184d10ee60af42a8407d80420b4404582f3080e10241ff82d90852103c1ec80b7032a045c00a800b07220d1c02a830d00fa1b1c25b41cb832a04543d48021002a045400581c980aa14ca0e2c2d908060f642208464816f00840e2808b075e045c08a81c903960dc405b80bb032a00540058055032214cc2048429071e099c1728496838b045c08a81c9015602dc18c80bb032a022c01082d1040e005400584e3098a123c175846500aa0b0c02581c50e22067439141958116008408b811503ca07bc0ed8217091d022e0108117022a139c04581d503c6136410b849a8117008416884e7022e0454194812309b2072418c80b70156132424d80fd011613040d58195081e0832045c117022a0b440108329024613640e480b701150ca627381150f2e14040de8486832b0b441038117022a06ac3d8878d0f2e06740a380e083230ebc04882f308ad00860c880210939064608b83510321008618a811702c6008203ec117018e0e4403e8194864b0d64221432186b60ee218cc117022a072c0e483a307750c36246804b08c5063e03f823c8117022c0c7430985c613820cfc1c1033a067c18c42d388da0b4c18442f1822e045422342e785ce125c171849485cf0b9c17784f883af0bc424481d709410bc60ea81e3091908f608a823c83b7128c27381db0995058627c84950956138427e804b02c10b4622e829f0969074608b874502e61cea05dc0bb03a10b2e08b811503e6154a054c35d012a0f541fe843b01520d8c1b4807d05a10556087830d02a908ee11d8243048e08fc37941d1822e04541c281d0858703f407d846484cf0bc41c742638eda1f14099879a84b31004071423d8a520e820e2c05f07b6110206ec0dd0389073e209851a82b7073c0ad422983ce05820e7c229090a0b540e7422985b60b4c24042238ee21e7c098872c844304fc3ba421f827e1ca210bc0b7039105be0b787be842b007c18d821482b7087c110823b042d03a60ad81a503460e8c074421d8196015210bc467042e0a5c27642178442088c14741d983d21d92097c12f0ab21e12097c12f027a1eba0e7c2db09f507360ec843c831708a41a74053807e014a0b7c26b0f89011e0238329025103c635e816f0c2e195c09f80f082df05bc078c0f101ea0394075820b01a203e20b7c53b0cfa195c09986bc81d303a40e64161875e02bc175834482b3188c21a866082230c6c088412d8e1a04bc38f40d181a20b2a08dc27304d61cd2088c13f075101de29c87ab0efe04c439b406d86361504196403d822200f4101400980121972016c303060a08ca004c00906361b0a004c02d00da1a7c13f86af0012181c00f811b07c610b4361832502dd01b6016806d02b2181a036c301060a095c1fa8258805b181c30d802d0d8a0c7403686af0012008c08d83e70792105c33f82010d8501b601686c5063a186c01f821b025a008c004810d023601b41ef83e70d3e080c1e484190c7201a40298257086d00b6096802c80db002418f823d04c500b630d842f0c360e9407680770d5e105c33f803d02b21a7c1f486b7043a085c036841900ea00b431c40778c36086c01f81590d3e085c20c8160805b1a2c0168077067e062c04781cf03ea0d5a10bc023001204341da83c70ad5058619d863882b3002418f823d042d002600483370c3500261618321050a0022096c02f0ce90026190869f05861abc361826102b2) (ReplayFast.packedGroup 6 0x115c1658463015a116c091846501fa0054005805508a2074c08b810b022a0f64210801f0026000c0a9807508c20f442378455058a11d2009c017002211e401a845f08b60b4416584630246045c08a8757027e1e52001c10b002e004423c8021006a117c22d81f708ae045408b81d308a20054005805508ca03f416882cb08c6048c056801900c6018400f805100060fec1f6820307be004c024811d0616055c2a381970f15012601a801708be004423c845b05a20b2c2318123022a1d8a009c115027e1d4c04b81970026043a00fc7030e2a0304012806f04061c7c1ef851c8033005c01a845f0042004423c81f708ae0b2c23180ad08b60064168812308ca03f41038117022a007c23080490f0e1e440cd80e080930b44103811501c206740cc8788803f005c01a845f0042004423c81f708ae0b2c23180ad08b6006423280fd05a2081c08b81a30126038200bc011006a016c00b84c10972007c1d8842a803f127401081d30122103c20383d907fe007c24581f9009602ec21f84be803f1274168802103ea12dc21384bf07de0a7425e401785a2017c02d802103a600540058017059607dc02a8049003e12242468123009a0244203837b07fe0484213839f092e10cc05582df09260a6c248404d804207dc1d88498803f01f40108017059607dc00a800b00aa012400f805b009a0194207804f015602bc26a82df099e0a6c26640658042074c04883b109ad013e02582d100be00840e9820707b20f3c06081ad01c2027c23e404d809600d40108017059607dc00a800b00aa012400f82d100be074c1038117022a048c05681450e061c5400c831b07b20f3c07080c5018206b4039809f0a4a0aec15a4049803e0b4402f8207022e04542518089091e132c025812300321c5438780e1033a024c0d184c4803f041407d848e802f004400b810509cd005e0088021002e136405d81f109fe126c05784b30096139c01081d30092103c1ec801e809300840e980910762140200fc0c505d2058200bc011096600d4168805f00b6048c00b80ad016602d4058849b09fe139c00f83cb01360dec2068121073a0e2a00fc02109ce0b44091845300be074c0858299080e10241bd83f1029601240a2806b0286007c017804c8093012402784f7049e0bd4144401785a2017c00c82d1040e045c0708093002e068c264401985a2048c01081d307ee100c090839f0865005e04a84868023004422d84650426103c1c1847502120b4a008c011053e0bb4277401180ca0e1c01a805b004201fc00880bb05ea093c05c81fb06e203fc032802103a6045c08283af0aaa10242148289071a051c03b40118042020c0f8829f002e004400a800b0032022c2664083853e12ea03fc07f053e124203fc021070e07f405d807d009601fc27183ad015e0a7c05b407f809602ec114829f09e101f600b8011002a002c14f801880ef0d1c0c94065853a045403f84a900160fac2748077048a063a026c00307ce147201ac035009a11fc0dc8482809b06ec0db84e4806b013401081d305a2019422d84a300be0414106840f079e01ac01a84a480cb020c03e82f1074600840fa8117034a023c0328479069211d2047c29f00ca13cc1a484f480fb0b44047812300f9023e0818124809b01340248017002200540058069053e08f400c404d81061194080846508b6040c0b1802103a6083420383ff011e11e402681fb06e202ec06e8470811f0b4401081f508c6109c238837d05ee0e52041c10302c600840e98117022a07e40ff837f083e02ac1ca82e10106115c22d84650586083420783d903b211b2041c015022a002c02a81030106122409781630206045c00b800b011e01a4064408382c600840ff810303f20dfc08a8117083e0e5417080ab03a603ec0a4804b0946083420784ab07b2020c061414981f6058c01081ff020607e41bf8015022a045c20f839505c202ac005805503a603141bc8409041a128c097c223025e1c120a3c021002a002c10e412f820604940108117002a002c098817303121c8410e81d0824b045c08a879107e61d62081c163062a0d52032c06508ca03fe14f84da80cb058c01081d307660a64205843b00ca13cc26381b906cd0196084829f08ea06bc16b834280b7019402d829f09d5019614b805b80ca119402d847908d603fc080c10308a903fe22d8465075e008407f8463017607c4178847108be0dc406ec2e508ca0ebc01081d30aaa102421483ab08e90196232805b08f211ac01081d305a2115c161845b03fa02ec0c88471080e0bac114806506e5016e236846b00b6040423180dd08a9040608483b308b603fe01081d305a2048c198855481bb00840e980bb03ea07cc17380dd08bd00d601a847a80cb0dec09c806481bb0b540db8388818f1bf412287cc816f00840e9849109b614141a2405d82b6017204cc15b013102a60ad8316812f04542a5408b85a2136c1fc84f0809b141c010c0b7004202a402682d10116025c17c839706fa0fe4232409781160b4405480b70246045404b804d004211a403f871908ca09c41fc87a705ee11c2045c29d053e13a416880a9016e048c08a80970042013417c808b0f4d02de189831508b60a7c1cd4097815202dc06381d501ba02d408282d100be081c08b847b09620ec40de814d081e038404a8097093e0f4425640dd8152))) (q (q (ReplayFast.packedGroup 6 0x4f40094085852e1582041c03d0349005600a874881031d7c09b877480631bf4378813d0dc90066018876a802f005c00c8141044101ae299806a80ff07bc0f185ba80eb011c1434071807a01d2027c04f00e101b609f806c80fb060c0c2874a80f3046c3e6826d0e7101de3e6826f0f9501d61b7809880e71634039858680e301c40f6859e80e7079c2ba407183c2077c2bc406f809e15ec0f2857c80d71424096813502761d8a00cc70b00321cba02dc27300b5019628f87ac809b01343e782470df5013611f804c80c7145c123823f0dc5018612b822a80bf04e409f864280b70a3411381190541005e3e380170f0501562a380550272153a02ac70502661c5a029c7c5043e1db2028c515024d012602485670aae06cc2ad404f83ba07a40f5857e80930b3c0d881bd0b9d003e0078048809b090437e404b818e091c12186f680930e04054403980721b5c05286fc807b0d840544035814e00d201cc0a701421d4201ac0a10e9900c63de81890e8d00b60c0877a804f0a541a982970b41008e01180528043099401e83c2803f0dac2974019827a005e09d8738802b05c40be87b28027004c00a80a701461cea00ac6df014a1b42009c5270dc900060008338802300041a0400f8002036a004c241051a00c401c82a08003000400986048003012400f800f0012000412b801300320cbc34e822f04fa00b2000c021002a012400f800f00120c0c18082c905f60bf43608019017a0c7400880170c6e0f84000808480230e1c00f800f001201e422786b50d3a0cd400840158092007c00780090602004c00a803500321a74197825705fa033435f80270c3100d60078009082a08bc016c01f005900560098049003e003c0048019002a08bc112827d005b1afc35681110c310056007800907d20084024801f01ce03b4180804b063e0cbc12b82fb05fa0e4c05e80d3005a00d405080150109012e009869c8093004c32c402d801e002418083050471006601680190d49005e0538016802b01bc038801504c21ae201ac62f0c66098431e4027827e09e40e1401f803e008607980ed01ee039c00980f8803f058c00780090042007c0138393009205f40b380350c510126010801f001e0024013839302c6188c0b48647006b0cfc1ab4027804e19840c08622804f05f40bf863e80430e9c07981a9004e004c0104027801e00240ae80cf02da191c0b2864a80431b040bf8658803f007c010862b02ee18b2010c17d03061a3a00fc6490c4605e4325401781ee03cc07380ed002d006611f82410c09005618183010d0e0814355401386060b22007c0f301ce004c00780f701da005400bc6050c6e028407c4015802a18ac05385f8802b028c0528600801f005400783d68027004c010800f05c20e94046818d072d00560098021001e0b841d28397002a0ac415582ad0c6d005600983e90042003c00a83a505c20e5c1568634802b004c1f483d28027008417083a50729003e170800f074a0e54010400f802a003c17080ed01ce004c06a83e9002e0ac415f86ab04fe1a6a00bc01f001e00d418280170092009c00c804c804f0b8407680e70026035400a80350ca209541888354802b013c0288035060a00540258026802b013c028824906020c1400a815e80a3003c158805107d21952028c2c1001d013e007804f006a0c0417180510a460204286405185c6003c01a8301060a0a5c2e280810ad9013e0248017001e00d400f830500320c14026c5db052e14c200cc019004f170c14b85208033074c0be8171041e101c1ff80e300320a5c29f81f50a5500662f881f50ba5005e1c38020801f004c00c8301060a009c00786350c46005c20b8627026618f2024c301060a057a00bc63305ba057a007c027006a0b8407680e7002603541818301060a101419e82a3001e18a431f8333062218c40898255043218cc00b86230b8e17242e1831d05ca08c4125830e804f004c1818301009218d419e80270c7d01261558636806b007c0fb8020804f0ae431b4013803e032c00982e106760a2a00cc019003e0c0417180270b16012401a859a80930c0c18085ac804f07dc013403580320b1c1d982e3003e074c18085af069606e40e74019860216a417285ab003e074c2cc83030b4e07dc2c483b303ea16541bb81090032164407983a7034e053c12c402785da0b8c2d8401f803e0086182802105c60b942f882970a7d0086180830500420a5c15240218a7a0bb42a1401f85c20e941cb401986be06ac0a880df0421005632882dd0ca9004e00a8035020e004c170830301ce03b41808305023e008401380d501ae18dc1fa81f70d5a012400c86b5080a007a025c303060201e4202833d02b101262e082e30b7d00d600983010041009e009830302d601e435a801306020c1421b869d04be0abc35685a5082e0fd415a402180420bb417185ec804317a417285e6803f1a240b8865880330b7415885e6802f005c31f862302e618a200bc4350d1a05c4330401580260c0400a82ef0a1d00562c182e30b01004e009826f04b61aca009c301060a0fd412980130d4209ec309401384ea09dc30f4011863e009c159818a80170a0402c4003806a00840e982d10022005c23c845f059607dc232846308ae116c07e80ad0006100c20783990865000e168801900c2018c00b803508be0084008847903ee) (ReplayFast.packedGroup 5 0x4c00887390f8a01a4050850b010e003402640138e161db400980690a16021c006806280230c6c03682150e261ca42118017005e106c09383df037e071c1e682a900221c92000c00b045600ac1448001008e0ad401340158d9a1b9403686fc801b0274045400984ae006a000c0030512094402380a90002003c00680830326002400c80d900d61614215802d0a2200542c34009800607ec0048476800300040544011832e059c0aa40058ea21c0409f873e80030014000400f800a0042004c3a3001d001601c800b000a009400f80090bea182400d827d0c0600d4088401b8456002a004c01f0016006c00e8039001603d4148800907ba1852004c01d00720094305800500120c6c014802f0066184200ec00500120c6c014802f003e002c07a8273027e01a41968021049a097413e8241045a0a441e086a2801300e4005861d00c200a4002802f003e00e4012801d0016082407a8069004209f431d86b10522008c098868100a2002435440218a6a091c078401f801608ac12b800500720824144812b006e1a5c2ff8055011a19ea00dc27d0455001632f80f5000a0a44104812b0072002c01480e501d60cec115860d003e17ec3218621003a095c13e805f005e01ec06a803108b20082002c039001600a4104865f045a183400f85fb000a00bc11a864d0482016c327812b0036190a01cc02b001500de1058048806b17dc0be85fe804b0cec005402384360094086803f00460f0c1e283c904060ef41f380368067090401d401b80d208041df801a805b013c039807f00dd006600c8033006a00b439e403582f605e43a04019803201f43b881870e7500ce0be817702fe1d3a018c65b017e188200fc0690bf50056082836c801b01741ca400b802a0b34001800b0092027403c801f047614dc0258081046e0014006806700e210c419182b500da0854366401f80f210942a280750569002e00a82cd009200cc001823b0062007c1478293001603bc0d4803d04a2151403b826904d61f4200fc01f089a06f4042850a806702740018081046e01040028057006601c2018c049013a109403280310086011c17f852d01d2112c14e82970a8a00cc142828f008a158401c80348093021c14f8048802b0b3400a855f0dde1efc02982450111005604882cd0dde1efc3e2816f0eda09140e1805904c6058c296834d038e0052048c2cd02de1eec37787bf0f8a1db4122813d0385023e2898519037a140a019c237046600cc1288290811b0c9c10a408b834208ca044c7bf03861db202cc76d027a1eec197825704ea01643e14081813a08ca032c08100ca04f409987a4810302043c140398072)) (q (ReplayFast.packedGroup 1 0x1d240158701000a001a000c0030001001e034808e8007002c1178009000608ac116827d000e003419180a90252003c15a808301a215343e2400d802a) (ReplayFast.packedGroup 0 0x4a0b3400580010daa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11620 : (runProg 5 (evenMask 217) (s11620,get4 s11620 0) p11620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h40 h48 h76 h84 h86 h88 h104 h106 h112 h116 h120
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u84 Z1215 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1226 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1227 84) 88) 120)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u84 Z2680 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2686 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2691 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2692 84) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u88 Z2892 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2898 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2903 88) 116) 120)
  have u63 := Z3230
  have u127 := Z3231
  have u108 := (R (R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112) u124 124)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s11620 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 (R u15 Z1563 15) 63),Z3591,(R (R Z5984 u68 68) u92 92)⟩,⟨Z475,Z1959,(R (R Z4096 u76 76) u106 106),(R Z6342 u118 118)⟩,⟨(R u15 Z763 15),(R u127 (R u79 Z2443 79) 127),(R Z4730 u124 124),(R Z6896 u108 108)⟩,⟨Z1304,(R u127 Z3163 127),(R Z5158 u106 106),(R (R Z7260 u82 82) u108 108)⟩⟩,⟨⟨(R u1 Z40 1),(R u113 (R u65 Z1701 65) 113),Z3722,(R Z6102 u82 82)⟩,⟨Z579,(R (R u40 Z2053 40) u56 56),(R Z4266 u86 86),(R Z6564 u118 118)⟩,⟨(R Z941 u20 20),(R u49 Z2610 49),(R (R Z4819 u72 72) u106 106),(R Z6959 u92 92)⟩,⟨Z1364,(R u63 (R Z3247 u47 47) 63),(R (R Z5374 u86 86) u100 100),Z7434⟩⟩,⟨⟨(R u65 Z221 65),(R u40 Z1825 40),Z3866,(R (R Z6170 u82 82) u83 83)⟩,⟨Z692,Z2155,Z4418,(R Z6688 u108 108)⟩,⟨Z1096,(R u113 Z2953 113),(R (R Z4896 u72 72) u124 124),(R Z7052 u82 82)⟩,⟨Z1465,Z3359,Z5554,(R (R Z7650 u92 92) u118 118)⟩⟩,⟨⟨(R u15 Z314 15),Z1930,(R Z3998 u72 72),(R Z6232 u82 82)⟩,⟨(R (R u15 Z741 15) u47 47),Z2348,(R (R Z4526 u96 96) u106 106),(R (R Z6754 u68 68) u82 82)⟩,⟨Z1287,(R u127 Z3057 127),(R (R Z5013 u76 76) u100 100),(R Z7198 u82 82)⟩,⟨Z1513,Z3489,(R (R (R Z5772 u100 100) u106 106) u124 124),Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u127 (R u79 Z1595 79) 127),Z3615,(R (R Z6022 u68 68) u118 118)⟩,⟨Z484,(R (R Z1974 u104 104) u118 118),(R Z4126 u86 86),(R Z6432 u108 108)⟩,⟨(R u48 (R u15 Z768 15) 48),(R u48 (R Z2477 u47 47) 48),(R (R (R Z4740 u72 72) u76 76) u96 96),(R Z6907 u82 82)⟩,⟨Z1308,Z3194,(R (R Z5333 u86 86) u106 106),(R (R Z7295 u83 83) u92 92)⟩⟩,⟨⟨(R u65 Z66 65),Z1736,Z3765,Z6120⟩,⟨Z588,Z2135,(R Z4278 u86 86),(R Z6594 u118 118)⟩,⟨(R (R Z1072 u86 86) u87 87),(R u113 Z2745 113),(R (R Z4836 u72 72) u124 124),(R (R Z6977 u92 92) u108 108)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R Z5398 u86 86) u106 106),(R Z7442 u118 118)⟩⟩,⟨⟨Z247,Z1871,Z3875,(R (R Z6188 u82 82) u92 92)⟩,⟨Z697,(R u48 Z2247 48),Z4466,(R (R Z6714 u68 68) u82 82)⟩,⟨Z1142,Z2978,(R (R (R Z4941 u76 76) u86 86) u96 96),(R (R Z7113 u92 92) u108 108)⟩,⟨Z1494,Z3378,(R Z5567 u106 106),(R Z7736 u108 108)⟩⟩,⟨⟨(R u40 Z366 40),(R u40 Z1935 40),(R Z4014 u72 72),(R Z6250 u83 83)⟩,⟨(R u79 Z747 79),Z2355,(R Z4554 u100 100),(R (R Z6763 u68 68) u82 82)⟩,⟨Z1291,Z3094,(R Z5023 u76 76),(R Z7226 u82 82)⟩,⟨Z1517,Z3496,(R Z5801 u106 106),Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1629,Z3619,(R Z6054 u92 92)⟩,⟨(R (R Z511 u76 76) u106 106),(R (R Z2027 u104 104) u119 119),(R Z4150 u100 100),(R (R Z6474 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2534 113),(R (R Z4785 u72 72) u86 86),(R Z6921 u83 83)⟩,⟨(R (R Z1336 u82 82) u92 92),Z3203,(R (R Z5345 u86 86) u106 106),(R Z7411 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),Z1782,Z3823,Z6136⟩,⟨(R u15 Z630 15),Z2143,(R (R Z4306 u86 86) u124 124),(R Z6622 u118 118)⟩,⟨Z1082,(R u63 Z2826 63),(R (R (R Z4852 u72 72) u96 96) u106 106),(R Z6990 u118 118)⟩,⟨Z1400,(R u63 Z3271 63),(R Z5411 u86 86),(R Z7567 u92 92)⟩⟩,⟨⟨Z264,Z1900,(R Z3895 u72 72),(R Z6204 u82 82)⟩,⟨Z717,(R u48 Z2253 48),(R Z4486 u106 106),(R (R Z6731 u68 68) u82 82)⟩,⟨Z1236,(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R Z4968 u76 76) u96 96),(R (R Z7165 u108 108) u118 118)⟩,⟨Z1499,Z3417,(R (R Z5670 u100 100) u124 124),(R (R Z7844 u108 108) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),(R u40 Z1939 40),(R Z4030 u72 72),(R (R Z6274 u83 83) u108 108)⟩,⟨(R u79 Z752 79),(R u48 Z2364 48),(R Z4570 u100 100),(R (R Z6834 u68 68) u108 108)⟩,⟨Z1296,Z3124,(R (R (R Z5040 u76 76) u106 106) u124 124),(R (R Z7237 u82 82) u92 92)⟩,⟨Z1532,Z3528,(R Z5822 u106 106),Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u49 (R u1 Z1675 1) 49),Z3663,(R Z6084 u108 108)⟩,⟨(R u79 Z550 79),(R u48 (R u40 Z2041 40) 48),(R Z4182 u124 124),Z6520⟩,⟨(R Z885 u20 20),(R u49 Z2546 49),(R (R (R Z4797 u72 72) u86 86) u124 124),Z6935⟩,⟨Z1344,(R u63 Z3232 63),(R (R (R Z5366 u86 86) u96 96) u106 106),(R Z7426 u92 92)⟩⟩,⟨⟨(R Z164 u20 20),(R Z1817 u115 115),Z3854,Z6156⟩,⟨(R u79 Z648 79),Z2148,(R Z4378 u96 96),(R Z6668 u118 118)⟩,⟨Z1086,(R u113 Z2940 113),(R (R Z4874 u72 72) u124 124),(R (R Z7029 u108 108) u118 118)⟩,⟨Z1407,Z3325,(R (R Z5540 u96 96) u124 124),Z7587⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R u40 Z1925 40),(R Z3979 u72 72),(R (R Z6216 u82 82) u108 108)⟩,⟨Z722,(R u48 Z2260 48),Z4510,(R Z6747 u68 68)⟩,⟨Z1260,Z3018,(R (R Z4989 u76 76) u124 124),(R (R Z7190 u82 82) u92 92)⟩,⟨Z1504,Z3456,(R (R (R Z5715 u96 96) u100 100) u124 124),Z1504⟩⟩,⟨⟨(R u65 Z441 65),Z1943,(R Z4046 u72 72),(R Z6290 u83 83)⟩,⟨(R u79 Z757 79),Z2394,(R Z4654 u106 106),(R (R Z6851 u68 68) u108 108)⟩,⟨Z1300,(R u127 Z3151 127),(R Z5087 u86 86),(R (R Z7246 u82 82) u118 118)⟩,⟨(R (R Z1547 u86 86) u96 96),Z3553,(R Z5960 u68 68),(R (R Z1547 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 (R u15 Z1569 15) 63),Z3595,(R Z5998 u68 68)⟩,⟨Z478,Z1968,(R (R Z4114 u76 76) u124 124),(R Z6404 u92 92)⟩,⟨(R u15 Z764 15),(R u127 (R u79 Z2446 79) 127),(R (R (R Z4735 u72 72) u76 76) u86 86),(R Z6902 u82 82)⟩,⟨Z1305,(R u127 Z3165 127),Z5160,(R (R (R Z7285 u82 82) u108 108) u118 118)⟩⟩,⟨⟨(R u1 Z41 1),(R u113 (R u65 Z1704 65) 113),Z3756,(R Z6104 u82 82)⟩,⟨Z580,(R Z2130 u106 106),(R (R Z4270 u86 86) u96 96),Z6570⟩,⟨Z1025,Z2700,(R Z4821 u72 72),Z6960⟩,⟨(R (R Z1388 u83 83) u92 92),(R u127 Z3253 127),(R (R (R Z5380 u86 86) u100 100) u124 124),Z7438⟩⟩,⟨⟨(R u65 Z226 65),(R u40 Z1829 40),Z3868,(R Z6174 u82 82)⟩,⟨Z694,Z2189,Z4422,(R Z6696 u118 118)⟩,⟨(R Z1097 u24 24),(R u113 Z2956 113),(R Z4897 u72 72),Z7071⟩,⟨Z1470,Z3372,(R Z5559 u106 106),(R (R Z7678 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z317 15),Z1931,(R Z4002 u72 72),(R Z6234 u83 83)⟩,⟨(R u79 Z742 79),(R u48 Z2349 48),(R Z4534 u96 96),(R (R Z6755 u68 68) u82 82)⟩,⟨Z1288,(R u127 Z3063 127),(R (R (R Z5014 u76 76) u100 100) u106 106),(R (R Z7200 u82 82) u118 118)⟩,⟨Z1514,Z3491,(R (R Z5777 u100 100) u124 124),Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u127 (R u79 Z1598 79) 127),Z3616,Z6030⟩,⟨(R (R Z507 u76 76) u106 106),(R (R Z1976 u104 104) u118 118),Z4134,Z6436⟩,⟨Z811,(R u49 Z2511 49),(R (R (R Z4741 u72 72) u76 76) u100 100),(R (R Z6912 u82 82) u108 108)⟩,⟨Z1324,Z3197,(R Z5335 u86 86),(R (R Z7305 u83 83) u118 118)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1759 u100 100) u106 106) u114 114),Z3771,(R Z6124 u92 92)⟩,⟨Z618,Z2137,(R (R Z4286 u86 86) u106 106),Z6608⟩,⟨(R Z1074 u86 86),Z2771,(R (R Z4842 u72 72) u106 106),(R (R Z6980 u92 92) u118 118)⟩,⟨Z1395,(R u63 Z3265 63),(R (R Z5402 u86 86) u106 106),(R Z7451 u118 118)⟩⟩,⟨⟨Z261,Z1885,Z3880,(R Z6192 u82 82)⟩,⟨Z714,(R u48 Z2248 48),(R Z4470 u96 96),(R Z6716 u68 68)⟩,⟨(R Z1150 u24 24),Z2981,(R (R (R Z4942 u76 76) u86 86) u100 100),(R Z7117 u92 92)⟩,⟨Z1495,Z3392,(R (R Z5598 u96 96) u100 100),(R Z7759 u108 108)⟩⟩,⟨⟨(R Z374 u24 24),(R u40 Z1936 40),(R Z4018 u72 72),(R Z6254 u83 83)⟩,⟨(R u79 Z749 79),Z2358,(R Z4558 u100 100),(R (R Z6791 u68 68) u118 118)⟩,⟨Z1292,(R Z3095 u52 52),(R (R Z5027 u76 76) u124 124),(R (R Z7227 u82 82) u92 92)⟩,⟨Z1518,Z3498,(R Z5805 u124 124),Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1630 u24 24),Z3620,Z6064⟩,⟨Z512,(R (R Z2028 u104 104) u119 119),Z4154,(R (R Z6476 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2536 113),(R (R (R Z4788 u72 72) u86 86) u96 96),(R (R Z6927 u83 83) u108 108)⟩,⟨(R (R Z1338 u82 82) u92 92),Z3222,(R (R Z5350 u86 86) u124 124),Z7412⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1812 u100 100) u115 115),Z3830,Z6140⟩,⟨(R u15 Z632 15),Z2144,(R Z4310 u86 86),(R Z6624 u118 118)⟩,⟨Z1083,Z2912,(R (R (R Z4857 u72 72) u96 96) u124 124),Z6991⟩,⟨Z1401,(R u63 (R u48 Z3274 48) 63),(R (R (R Z5471 u87 87) u100 100) u124 124),(R (R Z7573 u92 92) u108 108)⟩⟩,⟨⟨Z270,Z1919,Z3971,(R Z6210 u82 82)⟩,⟨Z718,(R u48 Z2254 48),Z4490,(R Z6735 u68 68)⟩,⟨Z1247,(R (R Z3013 u114 114) u124 124),(R (R Z4977 u76 76) u124 124),(R (R Z7173 u82 82) u83 83)⟩,⟨Z1500,Z3418,(R Z5680 u106 106),Z1500⟩⟩,⟨⟨(R u1 Z420 1),(R u40 Z1940 40),(R Z4032 u72 72),(R Z6278 u83 83)⟩,⟨(R u79 Z753 79),Z2382,(R (R Z4582 u100 100) u124 124),(R Z6839 u68 68)⟩,⟨Z1297,(R u63 Z3127 63),(R (R Z5045 u76 76) u124 124),(R Z7238 u82 82)⟩,⟨Z1533,Z3531,Z5831,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u49 (R u1 Z1678 1) 49),Z3690,Z6088⟩,⟨(R u79 Z555 79),(R u40 Z2043 40),Z4186,Z6548⟩,⟨(R Z887 u20 20),(R u49 Z2548 49),(R (R (R Z4811 u72 72) u87 87) u124 124),Z6936⟩,⟨Z1349,(R u63 Z3233 63),(R (R Z5368 u86 86) u96 96),(R (R Z7429 u92 92) u108 108)⟩⟩,⟨⟨(R Z165 u20 20),(R u40 Z1819 40),Z3860,(R Z6162 u118 118)⟩,⟨(R u79 Z660 79),Z2149,(R Z4382 u100 100),(R Z6676 u108 108)⟩,⟨Z1093,(R u113 Z2943 113),(R (R Z4881 u72 72) u124 124),(R (R Z7041 u82 82) u92 92)⟩,⟨Z1410,Z3326,(R Z5541 u96 96),(R (R Z7638 u92 92) u108 108)⟩⟩,⟨⟨(R Z298 u86 86),(R u40 Z1926 40),(R (R Z3986 u72 72) u86 86),(R Z6218 u82 82)⟩,⟨Z723,(R u48 Z2261 48),(R (R Z4514 u96 96) u100 100),(R (R Z6749 u68 68) u82 82)⟩,⟨Z1262,(R u63 Z3024 63),(R (R (R Z5002 u76 76) u96 96) u100 100),(R Z7191 u82 82)⟩,⟨Z1509,Z3462,(R (R Z5725 u96 96) u106 106),Z1509⟩⟩,⟨⟨(R u65 Z452 65),Z1944,(R (R Z4058 u76 76) u86 86),(R Z6302 u92 92)⟩,⟨(R u15 Z760 15),(R (R Z2395 u106 106) u112 112),(R (R Z4668 u106 106) u124 124),(R (R Z6854 u68 68) u118 118)⟩,⟨Z1301,(R u127 Z3152 127),(R Z5104 u96 96),(R Z7247 u82 82)⟩,⟨(R (R Z1548 u86 86) u96 96),Z3560,(R (R Z5962 u68 68) u82 82),(R (R Z1548 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 (R u15 Z1572 15) 63),Z3613,(R (R Z6012 u68 68) u108 108)⟩,⟨Z480,(R (R Z1971 u104 104) u118 118),(R (R Z4116 u76 76) u124 124),Z6408⟩,⟨(R u15 Z766 15),(R u127 (R u79 Z2447 79) 127),(R (R Z4737 u72 72) u76 76),(R (R Z6905 u82 82) u92 92)⟩,⟨Z1306,(R u127 Z3166 127),(R Z5327 u86 86),(R (R Z7288 u82 82) u118 118)⟩⟩,⟨⟨(R u1 Z43 1),(R u113 (R u65 Z1705 65) 113),Z3762,(R Z6106 u83 83)⟩,⟨Z581,(R Z2131 u106 106),(R (R Z4274 u86 86) u100 100),(R Z6584 u108 108)⟩,⟨Z1038,(R u49 Z2706 49),(R (R Z4824 u72 72) u124 124),(R Z6966 u108 108)⟩,⟨(R (R Z1389 u83 83) u92 92),(R u127 Z3255 127),(R (R Z5383 u86 86) u106 106),(R Z7439 u108 108)⟩⟩,⟨⟨(R u65 Z227 65),(R u40 Z1831 40),Z3873,(R Z6182 u82 82)⟩,⟨Z695,(R Z2212 u47 47),(R Z4426 u96 96),Z6700⟩,⟨(R Z1100 u24 24),(R u113 Z2958 113),(R (R Z4914 u76 76) u106 106),(R Z7095 u92 92)⟩,⟨Z1471,Z3373,Z5561,(R (R (R Z7680 u92 92) u108 108) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z1932,(R (R Z4006 u72 72) u96 96),(R Z6242 u83 83)⟩,⟨(R u79 Z745 79),(R u48 Z2351 48),(R (R Z4546 u96 96) u124 124),(R (R (R Z6759 u68 68) u82 82) u108 108)⟩,⟨Z1289,Z3087,(R (R Z5015 u76 76) u100 100),(R (R Z7215 u82 82) u92 92)⟩,⟨Z1515,Z3493,(R (R Z5781 u100 100) u124 124),Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1627 u24 24),Z3617,(R Z6034 u82 82)⟩,⟨(R (R Z508 u76 76) u106 106),(R u40 Z1978 40),Z4142,Z6448⟩,⟨(R u49 (R u1 Z821 1) 49),(R u49 Z2515 49),(R (R Z4746 u72 72) u76 76),(R (R Z6915 u82 82) u118 118)⟩,⟨Z1333,Z3200,(R Z5339 u86 86),(R (R Z7332 u83 83) u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1762 u100 100) u106 106) u114 114),Z3813,Z6128⟩,⟨(R u15 Z621 15),Z2139,(R Z4290 u86 86),(R Z6612 u108 108)⟩,⟨(R Z1075 u87 87),(R Z2776 u56 56),(R (R Z4847 u72 72) u124 124),(R Z6981 u92 92)⟩,⟨Z1397,(R u63 (R u48 Z3267 48) 63),(R Z5403 u86 86),(R (R Z7481 u108 108) u118 118)⟩⟩,⟨⟨Z262,Z1894,Z3881,(R Z6198 u82 82)⟩,⟨Z715,(R u48 Z2249 48),(R Z4474 u100 100),(R (R Z6726 u68 68) u108 108)⟩,⟨(R Z1153 u24 24),Z2989,(R (R (R Z4950 u76 76) u86 86) u124 124),(R Z7123 u108 108)⟩,⟨Z1496,Z3395,(R (R Z5606 u96 96) u124 124),(R (R Z7761 u108 108) u118 118)⟩⟩,⟨⟨Z406,(R u40 Z1937 40),(R (R Z4022 u72 72) u106 106),(R Z6262 u83 83)⟩,⟨(R u79 Z750 79),(R u48 Z2360 48),(R Z4560 u100 100),(R Z6817 u68 68)⟩,⟨Z1293,(R Z3096 u52 52),(R Z5031 u76 76),(R (R (R Z7233 u82 82) u92 92) u108 108)⟩,⟨Z1519,Z3505,Z5810,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1631 u24 24),Z3639,Z6066⟩,⟨(R u15 Z518 15),(R u48 (R u40 Z2035 40) 48),(R Z4162 u106 106),(R Z6480 u92 92)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2538 113),(R (R (R Z4789 u72 72) u86 86) u100 100),Z6933⟩,⟨(R Z1339 u82 82),(R (R Z3224 u118 118) u128 128),(R (R Z5356 u86 86) u106 106),(R Z7421 u118 118)⟩⟩,⟨⟨Z159,(R (R Z1814 u100 100) u115 115),Z3847,Z6148⟩,⟨(R u15 Z634 15),Z2145,(R (R Z4330 u87 87) u100 100),(R Z6656 u108 108)⟩,⟨Z1084,(R u49 Z2920 49),(R (R Z4859 u72 72) u100 100),(R Z6996 u108 108)⟩,⟨Z1404,Z3317,(R Z5510 u96 96),(R Z7577 u92 92)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z1923,(R (R Z3974 u72 72) u76 76),(R Z6212 u82 82)⟩,⟨Z719,(R u48 Z2255 48),Z4494,(R (R Z6743 u68 68) u108 108)⟩,⟨Z1257,(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R Z4980 u76 76) u96 96),(R (R Z7177 u82 82) u83 83)⟩,⟨Z1502,Z3434,(R (R Z5708 u96 96) u100 100),Z1502⟩⟩,⟨⟨(R u1 Z426 1),Z1941,(R (R Z4042 u72 72) u124 124),(R Z6280 u83 83)⟩,⟨(R u79 Z754 79),Z2383,(R Z4586 u100 100),(R (R Z6843 u68 68) u108 108)⟩,⟨Z1298,(R u63 Z3128 63),(R Z5074 u86 86),(R (R Z7243 u82 82) u108 108)⟩,⟨Z1536,Z3536,(R Z5954 u68 68),Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u49 (R u1 Z1679 1) 49),Z3696,(R Z6094 u118 118)⟩,⟨(R u79 Z557 79),(R u48 (R u40 Z2045 40) 48),(R Z4258 u86 86),(R Z6552 u108 108)⟩,⟨(R Z888 u20 20),(R u49 Z2550 49),(R Z4813 u72 72),(R Z6941 u108 108)⟩,⟨Z1355,(R u63 Z3234 63),(R (R (R Z5371 u86 86) u96 96) u124 124),(R (R Z7432 u92 92) u118 118)⟩⟩,⟨⟨(R u1 Z200 1),Z1822,Z3861,(R Z6164 u118 118)⟩,⟨Z671,Z2151,Z4386,(R (R Z6682 u108 108) u118 118)⟩,⟨Z1094,(R u113 Z2946 113),(R (R Z4884 u72 72) u106 106),(R Z7042 u82 82)⟩,⟨Z1413,Z3352,(R (R Z5549 u100 100) u124 124),(R Z7642 u92 92)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R u40 Z1927 40),(R (R Z3990 u72 72) u87 87),(R Z6220 u82 82)⟩,⟨(R u15 Z726 15),Z2300,(R Z4518 u96 96),(R (R Z6751 u68 68) u82 82)⟩,⟨Z1285,(R u63 Z3025 63),(R (R (R Z5010 u76 76) u96 96) u124 124),(R Z7192 u82 82)⟩,⟨Z1511,Z3465,(R (R Z5759 u100 100) u124 124),Z1511⟩⟩,⟨⟨Z459,Z1955,(R Z4074 u76 76),(R Z6330 u108 108)⟩,⟨(R u15 Z761 15),(R (R Z2396 u106 106) u112 112),(R Z4670 u106 106),(R (R (R Z6876 u68 68) u108 108) u118 118)⟩,⟨Z1302,(R u127 Z3153 127),Z5114,(R (R Z7252 u82 82) u108 108)⟩,⟨(R (R Z1550 u86 86) u96 96),Z3575,(R (R Z5966 u68 68) u83 83),(R (R Z1550 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 (R u15 Z1573 15) 63),Z3614,(R Z6016 u68 68)⟩,⟨Z483,(R (R Z1973 u104 104) u118 118),(R Z4118 u76 76),Z6420⟩,⟨(R u48 (R u15 Z767 15) 48),(R u48 (R u40 Z2465 40) 48),(R (R Z4738 u72 72) u76 76),(R Z6906 u82 82)⟩,⟨Z1307,Z3177,(R (R Z5329 u86 86) u96 96),(R Z7294 u83 83)⟩⟩,⟨⟨(R u1 Z45 1),Z1735,Z3763,Z6112⟩,⟨Z585,(R Z2134 u106 106),(R (R Z4276 u86 86) u100 100),Z6588⟩,⟨(R (R Z1070 u86 86) u87 87),(R u49 Z2707 49),(R (R Z4827 u72 72) u96 96),(R Z6972 u92 92)⟩,⟨(R Z1390 u92 92),(R u127 Z3258 127),(R (R Z5397 u86 86) u106 106),Z7440⟩⟩,⟨⟨(R u65 Z239 65),(R u40 Z1836 40),Z3874,(R Z6184 u82 82)⟩,⟨Z696,(R u48 Z2243 48),(R Z4430 u100 100),(R Z6713 u68 68)⟩,⟨Z1141,Z2965,(R (R Z4939 u76 76) u86 86),(R Z7107 u92 92)⟩,⟨Z1478,Z3375,(R Z5566 u106 106),(R (R Z7725 u108 108) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z1934,(R (R Z4012 u72 72) u100 100),(R (R Z6246 u83 83) u92 92)⟩,⟨(R u79 Z746 79),(R u48 Z2352 48),(R Z4550 u96 96),(R (R (R Z6762 u68 68) u82 82) u118 118)⟩,⟨Z1290,(R Z3093 u52 52),(R (R (R Z5019 u76 76) u100 100) u124 124),(R Z7216 u82 82)⟩,⟨Z1516,Z3495,(R Z5797 u106 106),Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1628 u24 24),Z3618,(R Z6038 u83 83)⟩,⟨(R Z510 u106 106),(R (R Z2024 u104 104) u119 119),(R Z4146 u96 96),(R Z6452 u92 92)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2524 49),(R (R (R Z4749 u72 72) u76 76) u124 124),(R Z6917 u83 83)⟩,⟨(R (R Z1335 u82 82) u92 92),Z3201,(R (R Z5341 u86 86) u96 96),(R (R Z7351 u83 83) u118 118)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1763 u106 106) u114 114),Z3817,Z6132⟩,⟨(R u15 Z622 15),Z2141,(R Z4294 u86 86),Z6616⟩,⟨Z1081,Z2778,(R (R (R Z4849 u72 72) u96 96) u100 100),(R Z6987 u108 108)⟩,⟨Z1398,(R u63 Z3268 63),(R (R Z5410 u86 86) u124 124),(R Z7484 u118 118)⟩⟩,⟨⟨Z263,Z1899,Z3885,(R Z6202 u82 82)⟩,⟨Z716,Z2252,Z4478,(R (R Z6729 u68 68) u118 118)⟩,⟨Z1235,Z2990,(R Z4966 u76 76),Z7127⟩,⟨Z1497,Z3397,(R (R Z5615 u100 100) u124 124),(R (R Z7789 u108 108) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),(R u40 Z1938 40),(R Z4026 u72 72),(R Z6270 u83 83)⟩,⟨(R u79 Z751 79),(R u48 Z2361 48),(R (R Z4562 u100 100) u106 106),(R (R (R Z6824 u68 68) u92 92) u108 108)⟩,⟨Z1295,(R Z3097 u52 52),(R (R Z5037 u76 76) u106 106),(R (R (R Z7236 u82 82) u92 92) u118 118)⟩,⟨Z1520,Z3527,(R Z5818 u106 106),Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u49 (R u1 Z1669 1) 49),Z3641,(R Z6082 u108 108)⟩,⟨(R u15 Z519 15),(R u48 (R u40 Z2039 40) 48),Z4170,(R (R Z6486 u92 92) u118 118)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R Z4791 u72 72) u86 86),(R Z6934 u92 92)⟩,⟨Z1343,(R (R Z3227 u118 118) u128 128),(R (R (R Z5363 u86 86) u96 96) u100 100),(R Z7423 u92 92)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z1815 u100 100) u115 115),Z3848,(R Z6152 u108 108)⟩,⟨(R u79 Z647 79),Z2146,Z4374,Z6660⟩,⟨Z1085,(R u49 Z2921 49),(R (R (R Z4866 u72 72) u100 100) u124 124),(R Z6999 u118 118)⟩,⟨Z1406,Z3321,(R Z5519 u124 124),(R Z7586 u118 118)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z1924,(R Z3978 u72 72),(R (R Z6214 u82 82) u108 108)⟩,⟨Z720,(R u48 Z2259 48),(R Z4506 u124 124),(R (R Z6746 u68 68) u118 118)⟩,⟨Z1259,(R (R Z3016 u106 106) u114 114),(R (R Z4981 u76 76) u100 100),(R Z7189 u82 82)⟩,⟨Z1503,Z3452,(R (R Z5709 u96 96) u100 100),Z1503⟩⟩,⟨⟨(R u65 Z440 65),Z1942,(R (R Z4044 u72 72) u124 124),(R (R Z6286 u83 83) u118 118)⟩,⟨(R u79 Z755 79),Z2384,Z4618,(R (R Z6846 u68 68) u118 118)⟩,⟨Z1299,(R u63 Z3140 63),(R (R Z5077 u86 86) u96 96),(R Z7244 u82 82)⟩,⟨Z1545,Z3542,(R Z5958 u68 68),Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 (R u65 Z1695 65) 113),Z3719,(R Z6096 u118 118)⟩,⟨Z567,(R u48 (R u40 Z2048 40) 48),(R Z4262 u86 86),Z6556⟩,⟨Z889,(R u49 Z2551 49),(R (R Z4815 u72 72) u96 96),(R Z6944 u118 118)⟩,⟨Z1356,(R u63 Z3238 63),(R (R Z5372 u86 86) u96 96),(R Z7433 u92 92)⟩⟩,⟨⟨(R u1 Z201 1),(R u40 Z1823 40),Z3864,Z6168⟩,⟨Z689,Z2154,Z4402,(R (R Z6684 u108 108) u118 118)⟩,⟨Z1095,(R u113 Z2947 113),(R (R Z4888 u72 72) u106 106),(R (R Z7048 u82 82) u108 108)⟩,⟨Z1447,Z3353,(R Z5552 u106 106),(R (R Z7647 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z308 15),Z1929,(R Z3994 u72 72),(R (R Z6226 u82 82) u118 118)⟩,⟨(R u15 Z731 15),Z2345,(R Z4522 u96 96),(R (R (R Z6752 u68 68) u82 82) u92 92)⟩,⟨Z1286,(R u63 Z3037 63),(R (R Z5012 u76 76) u100 100),(R (R Z7197 u82 82) u108 108)⟩,⟨Z1512,Z3488,(R (R Z5766 u100 100) u124 124),Z1512⟩⟩,⟨⟨Z462,Z1957,(R (R Z4078 u76 76) u96 96),Z6336⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R Z2397 u106 106) u112 112),Z4706,(R Z6884 u82 82)⟩,⟨Z1303,(R u127 Z3154 127),(R Z5147 u96 96),(R (R Z7255 u82 82) u118 118)⟩,⟨(R (R Z1552 u86 86) u96 96),Z3589,(R (R Z5982 u68 68) u92 92),(R (R Z1552 u86 86) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11620 ok11620)
