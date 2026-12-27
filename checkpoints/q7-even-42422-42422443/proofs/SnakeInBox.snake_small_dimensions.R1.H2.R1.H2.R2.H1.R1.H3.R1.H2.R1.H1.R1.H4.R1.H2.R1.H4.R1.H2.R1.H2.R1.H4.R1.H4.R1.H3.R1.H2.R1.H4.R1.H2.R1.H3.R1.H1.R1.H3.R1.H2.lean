import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s30274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 107758314094628) (lf 57349)) (node (lf 6509830173) (lf 963880277192015916) (lf 6509830173) (lf 6509830173)) (node (lf 47834058006599) (lf 1004400582565707784) (lf 47834058006599) (lf 47834058006599)) (node (lf 2064612) (lf 1044942872669577284) (lf 2064612) (lf 2064612))) (node (node (lf 2885787659) (lf 3391869) (lf 7231970451485188653106) (lf 2885787659)) (node (lf 1351104630041640972) (lf 8264961099116549947444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 61028197556295) (lf 122604942491660) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880247) (lf 6567671468958578475016) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715081) (lf 8265105194513416765456) (lf 1098986069003272260) (lf 10805715081)) (node (lf 134702859493557) (lf 102262098100282) (lf 134702859493557) (lf 134702859493557)) (node (lf 12691900407449987498056) (lf 14965997604) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 974943) (lf 9002677717688710758412) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 1116978477548535836) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 1008916275210747976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1004411580500721714) (lf 1990887) (lf 1990887)) (node (lf 3244315) (lf 6789167512429386874900) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3490135) (lf 6936741474914936373286) (lf 1089541)) (node (lf 1400995) (lf 1008923970718318636) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 945830694914506760) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 202318730371182) (lf 1044943972181205062) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 42332338626571) (lf 102259078152236) (lf 9003056040948131495986) (lf 42332338626571)) (node (lf 1466419) (lf 98963563216948) (lf 1466419) (lf 1466419)) (node (lf 15034073232) (lf 1004400583371014164) (lf 15034073232) (lf 15034073232)) (node (lf 136905775554745) (lf 828737101985251336) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013756563) (lf 1116978477548273692) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 109956263641152) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 860290894061338662) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 6789167508031340363788) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569869) (lf 1116978477548830748) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 1117012562409111628) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876165) (lf 860290895269298232) (lf 1876165) (lf 1876165)) (node (lf 3326245) (lf 9002839851673342902292) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 7231952432688632627242) (lf 13221666949)) (node (lf 12282290311) (lf 9150395804158429397038) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147973) (lf 105012755988492) (lf 128106595147973) (lf 128106595147973)) (node (lf 16309182643) (lf 1098989372571549770) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771571798148) (lf 7379400270195359711248) (lf 909828285973217336) (lf 85771571798148)) (node (lf 8929043885775664726162) (lf 9298086853637220974644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14161584277) (lf 1004418175557320724) (lf 14161584277) (lf 14161584277)) (node (lf 8389615675) (lf 7305712368694143107080) (lf 8389615675) (lf 8389615675))) (node (node (lf 450583) (lf 819740898383806492) (lf 450583) (lf 450583)) (node (lf 4362543159) (lf 1008919572671742016) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 1098983323579875366) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 828739303156154380) (lf 3162371) (lf 3162371))) (node (node (lf 846764701413228692) (lf 98961147199532) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 138551150149788) (lf 9298140915524447191126) (lf 138551150149788) (lf 138551150149788)) (node (lf 15503777959) (lf 882810542942093372) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 1044926379994693668) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 8560172049193664806954) (lf 11208417415)) (node (lf 58827026571307) (lf 927837185985052718) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233316286277107722) (lf 882782499154460684) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712114405) (lf 127550328922200) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187857) (lf 819734301314039824) (lf 8560199080687033729084) (lf 1187857)) (node (lf 64325524332597) (lf 100063074844726) (lf 64325524332597) (lf 64325524332597)) (node (lf 118211661586583) (lf 105015306240036) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 882780299661443080) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5973155849) (lf 85769423683612) (lf 5973155849) (lf 5973155849)) (node (lf 67623924949035) (lf 1008916274136842312) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 105014769680426) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 8560199054298754662412) (lf 3293453) (lf 3293453))) (node (node (lf 1319055) (lf 102259682132012) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 12818571352) (lf 614467) (lf 614467)) (node (lf 8255266859) (lf 891820491177246788) (lf 8255266859) (lf 8255266859)) (node (lf 3522881) (lf 882806686598234148) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 108857825738788) (lf 155659)) (node (lf 4362346513) (lf 1135017065582231596) (lf 4362346513) (lf 4362346513)) (node (lf 98531217785703672605851654) (lf 860290892048072712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 1099000917779185732) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3383707) (lf 882803389405626418) (lf 5033517067)) (node (lf 25841409253391) (lf 7379535397975390371892) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879339913230) (lf 1098983321835044876) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9150697582724241866934) (lf 7305541231908302716936) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1812111379) (lf 783712100156801052) (lf 1044943972181147718) (lf 1812111379)) (node (lf 1098981675520925874) (lf 900822187572265018) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133398212635) (lf 127556167467044) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105591) (lf 882782497342259212) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 9150512887853136592924) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 1135017065582559304) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 1004418177570586674) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 6789203541226405904404) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 8560054953404329705510) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 119854284357676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 105012488011784) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852679251) (lf 1099000917913403462) (lf 7852679251) (lf 7852679251))) (node (node (lf 42334217707533) (lf 1116991671687872547) (lf 8560136028093227171896) (lf 42334217707533)) (node (lf 32439284424723) (lf 7896107282434980642868) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033618214931) (lf 846758100181942292) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641238713) (lf 74772696563720) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3557007381) (lf 7600842270470639566876) (lf 3557007381) (lf 3557007381)) (node (lf 100617327796375) (lf 109958679560256) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1004410480183771174) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 765688908641288204) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280076) (lf 819750793317302316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570810909) (lf 1135030259721961548) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986815079) (lf 1004411580903374904) (lf 7986815079) (lf 7986815079)) (node (lf 3162411) (lf 846758099712180244) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 828755795830571050) (lf 2617319431)) (node (lf 1368201) (lf 9150404811357684154414) (lf 1368201) (lf 1368201)) (node (lf 128106595147913) (lf 747674510333100044) (lf 128106595147913) (lf 128106595147913)) (node (lf 112434676557187077582389300) (lf 115455096979538) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154255887) (lf 810727101253910544) (lf 101161244491832) (lf 3154255887)) (node (lf 33538930286643) (lf 981883682330198068) (lf 33538930286643) (lf 33538930286643)) (node (lf 14094467220) (lf 105013293318164) (lf 14094467220) (lf 14094467220)) (node (lf 16980599027) (lf 9002812823478508863496) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 7379535384781250838556) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 1117010363385823296) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 860288695306485802) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 7231970430594467725324) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 98963563118636) (lf 270363) (lf 270363)) (node (lf 516151) (lf 1117010363386036310) (lf 516151) (lf 516151)) (node (lf 13282160193960349040712) (lf 1004411581171810364) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359031) (lf 882798990016725028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3178869) (lf 7748542331546732412970) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 8265069182209072152622) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053962173398212802) (lf 1004411577950584844) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104664461493) (lf 134155384815704) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224996691971784716) (lf 79169937997840) (lf 1098981670956761148) (lf 1224996691971784716)) (node (lf 33538661720085) (lf 963870381587398710) (lf 33538661720085) (lf 33538661720085)) (node (lf 999917328870719638) (lf 122608163455012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599029) (lf 8560181037701221892104) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330573028832359645192) (lf 7600959364060951412764) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 94905178124558541550600218) (lf 7896134315027861192776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 1044940128319766570) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 1098955282677694476) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 1116994970222805036) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 860264503768612872) (lf 1663171) (lf 1663171)) (node (lf 1925323) (lf 909834883244310596) (lf 1925323) (lf 1925323)) (node (lf 3227973) (lf 101161244229668) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 1098989367538040868) (lf 1204357)) (node (lf 15100813469) (lf 123151745384492) (lf 15100813469) (lf 15100813469)) (node (lf 113812943986823) (lf 1004410478170505224) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943791) (lf 945864786217418822) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 85764860043292) (lf 8560181060790966075442) (lf 13624254603)) (node (lf 11745452199) (lf 9150422829054728552500) (lf 11745452199) (lf 11745452199)) (node (lf 13893165199) (lf 81370236092436) (lf 13893165199) (lf 13893165199)) (node (lf 66528306077785) (lf 9002641686692668473352) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570224147) (lf 85766202294300) (lf 111056849141834) (lf 5570224147)) (node (lf 1499191) (lf 102262098198586) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 134148203995172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 1044912086343516172) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 9298122869240100470812) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 1117005965339246668) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258149) (lf 122607492628530) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 9002812830075578630164) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 7453367402570055188518) (lf 2483200005)) (node (lf 30239724199943) (lf 1135030259721961516) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 1044909887320743944) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577896691) (lf 111063492919370) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000834017453136196747268) (lf 1008916278633300040) (lf 882806687940509752) (lf 81000834017453136196747268)) (node (lf 92487031319405306755432466) (lf 927840484519936052) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512453668770955282) (lf 1004410478975811604) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153058410315284664) (lf 6789167505832317108232) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339626117) (lf 6862999529118679597084) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 117653516156992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718491165) (lf 945860936248999974) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034785) (lf 7231925394598193938444) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914386186389) (lf 1008901980485435436) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021045) (lf 8265105228598277226574) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040927463) (lf 105015709237304) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 9002893894868871446548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 7231970447087142141994) (lf 4764917767)) (node (lf 15637733513) (lf 95662612414510) (lf 15637733513) (lf 15637733513)) (node (lf 1044945627757707400) (lf 860285394758287372) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13724936103172250566708) (lf 1044950575089516626) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956875) (lf 79169937834000) (lf 1098979471933538360) (lf 9731956875)) (node (lf 33538661834789) (lf 9150593965840568942644) (lf 33538661834789) (lf 33538661834789)) (node (lf 16376168596) (lf 1044916484390510612) (lf 16376168596) (lf 16376168596)) (node (lf 16846315739) (lf 828737104132898824) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 837755300114546716) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297269) (lf 1117015860944044096) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 1004410480452206634) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 8560136003903971360780) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 100059853537324) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 9298276025712291807322) (lf 1564847) (lf 1564847)) (node (lf 15638257865) (lf 105015977639996) (lf 15638257865) (lf 15638257865)) (node (lf 3391803) (lf 1044928579017981988) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205138888510980100) (lf 3342709) (lf 9002920928561263624234) (lf 9740205138888510980100)) (node (lf 1053944579064422562) (lf 1008901981559586862) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478159274122) (lf 945860934504169484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 134153237332060) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956873) (lf 900799097828081680) (lf 891820484265033796) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 1008906379606097974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 108864469516324) (lf 6510288983) (lf 6510288983)) (node (lf 16980549821) (lf 1044909887320686600) (lf 16980549821) (lf 16980549821))) (node (node (lf 1946378251) (lf 900805694897848348) (lf 1946378251) (lf 1946378251)) (node (lf 103916399583387) (lf 8043744296414825070664) (lf 103916399583387) (lf 103916399583387)) (node (lf 942147) (lf 1098971775352168490) (lf 942147) (lf 942147)) (node (lf 3277077) (lf 801722100888141844) (lf 3277077) (lf 3277077))) (node (node (lf 1564823) (lf 113254932676652) (lf 1564823) (lf 1564823)) (node (lf 11953832472922519257092) (lf 666607518017028104) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16846250187) (lf 1004418178778546244) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 909830483788398628) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3227987) (lf 127550328897572) (lf 1335431)) (node (lf 319523) (lf 981897974504865836) (lf 319523) (lf 319523)) (node (lf 118211393151111) (lf 909832137216704520) (lf 118211393151111) (lf 118211393151111)) (node (lf 1076488969238724782) (lf 122608834773062) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13624369291) (lf 89620667269148) (lf 1044932977064869938) (lf 13624369291)) (node (lf 16040452263) (lf 927840484519837748) (lf 16040452263) (lf 16040452263)) (node (lf 15101190289) (lf 765693306889125908) (lf 15101190289) (lf 15101190289)) (node (lf 66527500640313) (lf 6936642379230459625480) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094675) (lf 963856087935975452) (lf 1099005860212703320) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1008908578629353530) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868826) (lf 860285396503117862) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023663) (lf 6936723446222775697420) (lf 2023663) (lf 2023663))) (node (node (lf 51129505521685) (lf 9298140883638609985564) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738221977645) (lf 117655261069388) (lf 35738221977645) (lf 35738221977645)) (node (lf 1908965) (lf 1098976173398417458) (lf 1908965) (lf 1908965)) (node (lf 3195173) (lf 7453313349478921994260) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 9002893904764476096550) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 7379508373079091216430) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 1099000913752653832) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577880275) (lf 111057050501194) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 123151745384515) (lf 891813887195267128) (lf 702640716170477700)) (node (lf 133603213631667) (lf 98963563315252) (lf 133603213631667) (lf 133603213631667)) (node (lf 16309248211) (lf 909808494965243924) (lf 16309248211) (lf 16309248211)) (node (lf 2056315) (lf 7453250292487068925960) (lf 2056315) (lf 2056315))) (node (node (lf 810733704834072708) (lf 8264952078723155656732) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 136347495530560) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726917660) (lf 105014501277734) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8657838145) (lf 6936804511016068513804) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914654638221) (lf 819754091852234796) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150198964) (lf 1008919573745631310) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040911047) (lf 1044936275599810616) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 9003056024455457079316) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 9002857878166480322602) (lf 11208302727)) (node (lf 15637880969) (lf 1135002771931004974) (lf 15637880969) (lf 15637880969)) (node (lf 58829979623499) (lf 828739303625916428) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980549875) (lf 12818546776) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706443) (lf 7379508356586416799760) (lf 8560172059089269456956) (lf 13892706443)) (node (lf 64324987412517) (lf 900819985864589366) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 105014500835364) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846119099) (lf 846751502642413576) (lf 16846119099) (lf 16846119099))) (node (node (lf 5972860937) (lf 927827290380304412) (lf 5972860937) (lf 5972860937)) (node (lf 1531963) (lf 1135043453861691456) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537184) (lf 909832139498405930) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293449) (lf 8560172032700990390284) (lf 3293449) (lf 3293449))) (node (node (lf 778255) (lf 1116992771199516716) (lf 778255) (lf 778255)) (node (lf 11806492703664705601568) (lf 105012756471820) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117020816129425608) (lf 122608163717180) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408193) (lf 97862440861732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490004101) (lf 3506553) (lf 6936804531906789441586) (lf 13490004101)) (node (lf 33538124898341) (lf 819754092523339828) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 76972190007308) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130791) (lf 1099005860212703327) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 1116971880478769168) (lf 8560199085085080240196) (lf 9731940489)) (node (lf 103915996995733) (lf 102259682181178) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769417) (lf 122609103093796) (lf 66526963769417) (lf 66526963769417)) (node (lf 1056863) (lf 666609713080860684) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 963856087936237596) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109979) (lf 8265123239698251857992) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 882810542271004722) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 81369766330388) (lf 3473689) (lf 3473689))) (node (node (lf 1318945) (lf 136347495432236) (lf 1318945) (lf 1318945)) (node (lf 15369576645) (lf 1004393985495842824) (lf 15369576645) (lf 15369576645)) (node (lf 16913350884) (lf 107764958068804) (lf 16913350884) (lf 16913350884)) (node (lf 3342663) (lf 1098981670956531748) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 1044942872669356068) (lf 90117)) (node (lf 270353) (lf 1008916274136809516) (lf 270353) (lf 270353)) (node (lf 47834057990151) (lf 860288693024784392) (lf 47834057990151) (lf 47834057990151)) (node (lf 1957999) (lf 1044957722250641476) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3416479) (lf 7453331380370105925682) (lf 5033271307)) (node (lf 1351112876580225036) (lf 819754095744565300) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 43435743043599) (lf 1044940126306500620) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781975) (lf 6789032397843495747592) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187977) (lf 9150548910053085855760) (lf 1044942872669552708) (lf 1187977)) (node (lf 134702591025301) (lf 1116994970222854202) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 12818546724) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 747674506507878412) (lf 909407) (lf 909407))) (node (node (lf 14698127515) (lf 1134992876326453276) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 9150593976835685220424) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 909832140035276850) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 6936741465019331723284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3178841) (lf 7231889380094826070054) (lf 872488965)) (node (lf 1466531) (lf 117655261069356) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 1004418174752014344) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200723048) (lf 1044957722384859206) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42333143932939) (lf 4496818220) (lf 7231970454783723536440) (lf 42333143932939)) (node (lf 32439284441139) (lf 1116991671687970868) (lf 32439284441139) (lf 32439284441139)) (node (lf 123159128375440) (lf 860288693830090772) (lf 123159128375440) (lf 123159128375440)) (node (lf 136905775456441) (lf 846751500763168776) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 1134992876326191132) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 963880277192015936) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 1004406082137194534) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 7231889365801174908940) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85835946946058649289785356) (lf 1134992876326748188) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 1135026961187029068) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 882810542673657912) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 7231970434992514236436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 882786900221427845) (lf 3490145) (lf 7305739408983605051434) (lf 882786900221427845)) (node (lf 15503646887) (lf 819750793988456494) (lf 15503646887) (lf 15503646887)) (node (lf 110514274869385) (lf 76972189581324) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007157) (lf 1098989367538212938) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 702640711807500304) (lf 8560199078488010473528) (lf 1171471)) (node (lf 8929061900174174208146) (lf 8265105214304626065460) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443400341) (lf 105013293285396) (lf 16443400341) (lf 16443400341)) (node (lf 8255332411) (lf 801715506368626696) (lf 8255332411) (lf 8255332411))) (node (node (lf 712727) (lf 819740899189112860) (lf 712727) (lf 712727)) (node (lf 66524816023607) (lf 1117005965339246656) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 1099000915765919782) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 828739303424589836) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228684) (lf 963869282075574316) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564735) (lf 1008923971792142422) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 882808887433527356) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 1098969576328445988) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 9002893906963499352106) (lf 13355901063)) (node (lf 58827831894059) (lf 1008901980485681198) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 1004410478438940684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905641205941) (lf 127558314950744) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9346855575561) (lf 9150404794865009737744) (lf 9002920938456868274236) (lf 9346855575561)) (node (lf 31339638464533) (lf 1116992771199598646) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 122607492284452) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025499227422780) (lf 8560172030501967134728) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10330428900450144256008) (lf 1116978477548437532) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 67623924883483) (lf 109958679593032) (lf 67623924883483) (lf 67623924883483)) (node (lf 876645) (lf 93464864423978) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 9002920912068589207564) (lf 3326221) (lf 3326221))) (node (node (lf 1564833) (lf 927843783054671916) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 14966030399) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 891820484734795844) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 891813885987192868) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 1044943972181000228) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 113254932774956) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821732469624815622) (lf 1004406080123928584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960527) (lf 909835989198389318) (lf 7449960527) (lf 7449960527))) (node (node (lf 9597722763) (lf 3408255) (lf 9002893911361545863218) (lf 9597722763)) (node (lf 61026049810471) (lf 837768491838160948) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893198023) (lf 1098955282677751820) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 810733698323677212) (lf 1098987168514900038) (lf 3422724115)) (node (lf 1098979476296319124) (lf 9298059835337991585850) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626072694811) (lf 127550328922148) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105583) (lf 909804095509135372) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 8043744272225569259548) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 963883575726948428) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 105015306551346) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 6936777493816350752788) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 9002812839971183280166) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 1135026961187029036) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 40136939708425) (lf 74773166784520) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852679219) (lf 945866985240674378) (lf 7852679219) (lf 7852679219))) (node (node (lf 42334217805837) (lf 1116991671687995444) (lf 9002857885863061717048) (lf 42334217805837)) (node (lf 92484965266054652776169490) (lf 8265042163909842763828) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470512453668972421186) (lf 1004406080929234964) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141303956185273) (lf 74772964999176) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182836931262867980292) (lf 8264925057125391384604) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 1117002666804314176) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057741) (lf 891817740720455718) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067553) (lf 8560054939110678544396) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663780156267462668) (lf 837765192095219756) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570745373) (lf 136347495825484) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 945860937456959544) (lf 7047274567) (lf 7047274567)) (node (lf 3195179) (lf 846758099980615700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 828755796099006506) (lf 4764803079)) (node (lf 1908903) (lf 837765192497971246) (lf 1908903) (lf 1908903)) (node (lf 15638012101) (lf 1004393985764278284) (lf 15638012101) (lf 15638012101)) (node (lf 13724936103172250681396) (lf 122609640079442) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5301739535) (lf 819734300642869264) (lf 1044936275599753272) (lf 5301739535)) (node (lf 31339638579237) (lf 9150566944242804670516) (lf 31339638579237) (lf 31339638579237)) (node (lf 16376283284) (lf 81370236551188) (lf 16376283284) (lf 16376283284)) (node (lf 16980599019) (lf 6936804508817045258248) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 837755297698627612) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 1008926169741606976) (lf 8120639541) (lf 8120639541)) (node (lf 1827035) (lf 860290894329774122) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 7453331359479384997900) (lf 3285391) (lf 3285391))) (node (node (lf 270359) (lf 1116991671687872556) (lf 270359) (lf 270359)) (node (lf 516143) (lf 1008926170815397978) (lf 516143) (lf 516143)) (node (lf 13282196222757368004680) (lf 909830485197799484) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424567) (lf 909820588183601188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1140924423) (lf 3195253) (lf 909820589123387434) (lf 1140924423)) (node (lf 102816082649227) (lf 8265105211006091182126) (lf 102816082649227) (lf 102816082649227)) (node (lf 981897982089117834) (lf 909832137485139980) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980549813) (lf 127556167467100) (lf 16980549813) (lf 16980549813))) (node (node (lf 1224996691971784712) (lf 1116971880478670864) (lf 1044938474623041596) (lf 1224996691971784712)) (node (lf 64325524299813) (lf 981884780365316150) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553951382) (lf 107764957872164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598973) (lf 9002902895471056437256) (lf 16980598973) (lf 16980598973))) (node (node (lf 10330573028833030750216) (lf 7896107269240841109532) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 103916399648939) (lf 8043708267617806041160) (lf 103916399648939) (lf 103916399648939)) (node (lf 843843) (lf 1044928579018416170) (lf 843843) (lf 843843)) (node (lf 3490065) (lf 1044912086343974924) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 1135009369000722476) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 630578720997998600) (lf 1728707) (lf 1728707)) (node (lf 1925291) (lf 1004413780731969604) (lf 1925291) (lf 1925291)) (node (lf 3260741) (lf 1044936275599491108) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 6174736420) (lf 1335429)) (node (lf 15100813457) (lf 7516815404) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 891817738707189768) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911055) (lf 1004418178912763974) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 89620667007004) (lf 9002902918560800620594) (lf 11476787339)) (node (lf 11745452175) (lf 9297996781644673400884) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 122605478903828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077753) (lf 666607514057605128) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 900805692213264412) (lf 1044946171204436042) (lf 5570256915)) (node (lf 31339772796967) (lf 8265069188806141919290) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 134155384815652) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 1098955282677268492) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 8265123215508996046876) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 1135020364117164108) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 1044940128856637490) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 6936804515414115024916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 882796792335859750) (lf 4630683653)) (node (lf 56628540203047) (lf 136347495825452) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745221) (lf 1044957718224109576) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846332147) (lf 111057050468426) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720907) (lf 109958679560227) (lf 882806688208945208) (lf 86321394720907)) (node (lf 102816619602099) (lf 963869282075770932) (lf 102816619602099) (lf 102816619602099)) (node (lf 14698602707) (lf 891817739512496148) (lf 14698602707) (lf 14698602707)) (node (lf 1121531563521933496) (lf 6936741458422261956616) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537312389) (lf 810733699129049116) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 119852807848000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861196) (lf 1004418176765280294) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658034753) (lf 801717705391882252) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386186381) (lf 95665028186156) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021021) (lf 9150548944137946316878) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577798375) (lf 101161445851192) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 81370035191828) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 846770194340085802) (lf 4765048839)) (node (lf 1515657) (lf 963865983540789294) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 801717705861644300) (lf 1663051) (lf 1663051)) (node (lf 139104933028083) (lf 1044957723190165586) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956871) (lf 927820693310373904) (lf 7453367414664683094076) (lf 9731956871)) (node (lf 33538661834773) (lf 9298167918430513791028) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 1044957719029415956) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 8560117987306438590472) (lf 16846315707) (lf 16846315707))) (node (node (lf 963870385950048390) (lf 9150422815860589019164) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622839) (lf 1135030259721961536) (lf 16711622839) (lf 16711622839)) (node (lf 70925010313305) (lf 891817740988891178) (lf 70925010313305) (lf 70925010313305)) (node (lf 3178761) (lf 9002857861673805905932) (lf 3178761) (lf 3178761))) (node (node (lf 221199) (lf 900819985864507436) (lf 221199) (lf 221199)) (node (lf 11806208975238779568160) (lf 1117015860944175200) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136904835899593) (lf 122608163684412) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277117) (lf 828760191729549348) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9731907719) (lf 3252619) (lf 93464663097386) (lf 9731907719)) (node (lf 1053937981793255562) (lf 9150593962542034059310) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688581) (lf 945832893937762316) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147447) (lf 134148203995228) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956873) (lf 963849490866470928) (lf 8560181070686570725444) (lf 9731956873)) (node (lf 103916265447603) (lf 9150593966940080570422) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426882121) (lf 122608834625572) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609606975676) (lf 1098953083654438920) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959660571) (lf 9150485866255372320796) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 8265105225299742343240) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 860288695843356722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 828743699055018004) (lf 3293461) (lf 3293461))) (node (node (lf 1564815) (lf 119852807749676) (lf 1564815) (lf 1564815)) (node (lf 97926681079912863791333380) (lf 105012487553032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846250155) (lf 107764958036036) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 103359999082532) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 134148203970596) (lf 1204363)) (node (lf 352291) (lf 1008919572671741996) (lf 352291) (lf 352291)) (node (lf 8486466157489772093634) (lf 909801897895477256) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200723048) (lf 108864469696582) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624500363) (lf 95662008287276) (lf 1098976173398622258) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 963869282075672628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101141137) (lf 1004396185324437524) (lf 15101141137) (lf 15101141137)) (node (lf 113643749955258445950812216) (lf 9002677715489687502856) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013707411) (lf 981870486713892892) (lf 1099005860212703324) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9150593969139103825978) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331803290) (lf 1004400584578973734) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023647) (lf 7231871351402665394188) (lf 2023647) (lf 2023647))) (node (node (lf 33537050976269) (lf 1008892085954936860) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 1117010363385823308) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443580645) (lf 1098983324385181746) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 828743701202665492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 6789203553321033809962) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 810743595539005486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532535098123534404) (lf 860268902083624972) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577880243) (lf 122609103241290) (lf 16577880243) (lf 16577880243))) (node (node (lf 79174300680324) (lf 123152819290179) (lf 891813887463702584) (lf 79174300680324)) (node (lf 133603213598867) (lf 1116991671688069172) (lf 133603213598867) (lf 133603213598867)) (node (lf 14698569875) (lf 1004413777510744084) (lf 14698569875) (lf 14698569875)) (node (lf 8389615731) (lf 765686709349597192) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 810733702350274588) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 138546787221568) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839492372788972978204) (lf 122606687322150) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 17249050873) (lf 7231952416195958210572) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386137229) (lf 837768490630152236) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135011022429913244) (lf 9150593980134220103758) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040911015) (lf 1044957721445335096) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 765703198936973348) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 7305793452179133595690) (lf 13355786375)) (node (lf 127555698213000) (lf 900815588086579246) (lf 127555698213000) (lf 127555698213000)) (node (lf 58829979639883) (lf 1004403881369075724) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104933028069) (lf 6376095832) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 810727102864588816) (lf 9002893916859104002108) (lf 11745222791)) (node (lf 64324987412501) (lf 100060658925622) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 122606686879780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 8560136001704948105224) (lf 2072701) (lf 2072701))) (node (node (lf 5973155861) (lf 963856087936139292) (lf 5973155861) (lf 5973155861)) (node (lf 33539064487979) (lf 927851479636213832) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 1004413778987139114) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326217) (lf 9002893890470824935436) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 1135007169977434156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 12818571300) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 1044940129527726140) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 1044932977064558628) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490069641) (lf 3539321) (lf 7231952437086679138354) (lf 13490069641)) (node (lf 24741897609229) (lf 7379517383576880857140) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495245658989871116) (lf 122604942458892) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 7896134284241535614992) (lf 9002920942854914785348) (lf 10805715085)) (node (lf 134702859460787) (lf 927843783054721082) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288969) (lf 115461539381284) (lf 6510288969) (lf 6510288969)) (node (lf 1007727) (lf 6789068428839538032652) (lf 1007727) (lf 1007727))) (node (node (lf 85232590957988797898440714) (lf 981870486714155036) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150620029098) (lf 981894677446475848) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 882803389875388466) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 1098959680723779604) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 138546787123244) (lf 270365) (lf 270365)) (node (lf 13490495621) (lf 860280996443275272) (lf 13490495621) (lf 13490495621)) (node (lf 1917156) (lf 107758515617860) (lf 1917156) (lf 1917156)) (node (lf 3424585) (lf 891820483057057828) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 1098986069003108388) (lf 155653)) (node (lf 532513) (lf 109958679560236) (lf 532513) (lf 532513)) (node (lf 98531217821735768226848834) (lf 828737104602660872) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211047) (lf 1098986074036666436) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033287691) (lf 3539325) (lf 846774592386596914) (lf 5033287691)) (node (lf 1351112876580175884) (lf 9150404814656219037748) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 12322848423038629232654) (lf 1044912086343999500) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577781943) (lf 6936606350433440595976) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319057) (lf 8265123208911926280208) (lf 9003056050843736145988) (lf 1319057)) (node (lf 134702859460757) (lf 1135009369000771642) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133398278219) (lf 6376095780) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 828739301008506892) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 7896134290838605381660) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 9298167929425630068808) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925315) (lf 1004413779524010034) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 7453250299084138692628) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 7453250308979743342630) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 1117010363385823276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 105012487979016) (lf 1646665) (lf 1646665)) (node (lf 202318730371176) (lf 1098987173548294214) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 24740957921293) (lf 10939662380) (lf 846777890921480248) (lf 24740957921293)) (node (lf 30240126951443) (lf 1135006070465888308) (lf 30240126951443) (lf 30240126951443)) (node (lf 15034024080) (lf 828743701672427540) (lf 15034024080) (lf 15034024080)) (node (lf 141303956283625) (lf 882780298319003656) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 783712101364776988) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 981894675969933376) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 882810541465698342) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105473) (lf 7453250294686092181516) (lf 2105473) (lf 2105473))) (node (node (lf 85837127537679366701088780) (lf 9298275991627431346204) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33538661785629) (lf 123152819290188) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 1004410481391730744) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 7305757411287486660628) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3514795) (lf 7453313361573549899818) (lf 1105927)) (node (lf 8486322024707295297670) (lf 7379517380278345973806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 122604942032908) (lf 15638012103) (lf 15638012103)) (node (lf 68727597867123) (lf 1099000918181838922) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140973579) (lf 7600761199080276983824) (lf 9002920936257845018680) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 9150548929844295155764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443285653) (lf 81370236518420) (lf 16443285653) (lf 16443285653)) (node (lf 8255266907) (lf 801715506637062152) (lf 8255266907) (lf 8255266907))) (node (node (lf 3691175955) (lf 9150404801462079504412) (lf 3691175955) (lf 3691175955)) (node (lf 8120639543) (lf 981902372551442496) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 860285396771553322) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 8560117989505461846028) (lf 3195139) (lf 3195139))) (node (node (lf 846763051944411276) (lf 981883680853491756) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 532543) (lf 9150593984532266614870) (lf 532543) (lf 532543)) (node (lf 66528037642313) (lf 1004410481660166204) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 828755793682972708) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3506545) (lf 7453376411968333201450) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 95665028431918) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 891817738975625228) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712114357) (lf 134153237332056) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143082815497) (lf 837748700628860944) (lf 103360267747388) (lf 18143082815497)) (node (lf 64325255864357) (lf 900819988549009462) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 105015708942372) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675216444) (lf 9002893888271801679880) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10330573015638220111880) (lf 1134992876326354972) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 94905178124558541550665770) (lf 1117002666804346952) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942181) (lf 122606955724842) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 76971988680716) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 1008908577555300396) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 127556167467103) (lf 1614019) (lf 1614019)) (node (lf 1958123) (lf 1004411581708681284) (lf 1958123) (lf 1958123)) (node (lf 3178821) (lf 909828284765110308) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 111056580591652) (lf 1106053)) (node (lf 6510092321) (lf 117653516156972) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 882810539452432392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449731119) (lf 909835982755938374) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3506559) (lf 891810588660383794) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 8264979113515059462196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040714443) (lf 1099000914021089292) (lf 16040714443) (lf 16040714443)) (node (lf 66528440295513) (lf 630578720528236552) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570207763) (lf 819740897712635932) (lf 1098987168514932806) (lf 5570207763)) (node (lf 1098981675319574676) (lf 963872580610654266) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608357357961290) (lf 127558314950692) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105567) (lf 76971719819276) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 8265105201110486532124) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 981897974504865868) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852597349) (lf 122607492595762) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 7231925398996240449556) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 828753596807315494) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 123152819290156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745223) (lf 122604674056200) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986896947) (lf 945866978798223434) (lf 7986896947) (lf 7986896947))) (node (node (lf 80999653353768227677749252) (lf 963880282359513160) (lf 7305793459875714990136) (lf 80999653353768227677749252)) (node (lf 92487031319406406334308386) (lf 900818889037381684) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12470404365078690807826) (lf 882810540257738772) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153058410315284712) (lf 1044909887320260616) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 9297942725255005323292) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 1135017065582231616) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555702301) (lf 1004411579695415334) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067521) (lf 6789203536828359393292) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736230924) (lf 95661806960684) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 95509714830349899919687724) (lf 138546787516492) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7047274535) (lf 105015709204536) (lf 7047274535) (lf 7047274535)) (node (lf 3244331) (lf 8560136008302017871892) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 8560118005998136262698) (lf 4764852231)) (node (lf 12416508041) (lf 7379535394676855488558) (lf 12416508041) (lf 12416508041)) (node (lf 13490495625) (lf 860280996711710732) (lf 13490495625) (lf 13490495625)) (node (lf 13724918087124272316468) (lf 115455097012306) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154239495) (lf 79169132527632) (lf 1098979471933505592) (lf 3154239495)) (node (lf 31339638579221) (lf 9298140896832749518900) (lf 31339638579221) (lf 31339638579221)) (node (lf 134154513055892) (lf 122605479362580) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599003) (lf 7231952413996934955016) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 7600896313666168111132) (lf 12282159239) (lf 12282159239)) (node (lf 8120705081) (lf 1117012562409111616) (lf 8120705081) (lf 8120705081)) (node (lf 1827031) (lf 882810541734133802) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 846753701665669132) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 1135006070465789996) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 9150593986731289870426) (lf 1564859) (lf 1564859)) (node (lf 136904835915977) (lf 1004413780195098684) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506487) (lf 93464394285092) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1140924421) (lf 3277173) (lf 909820589391822890) (lf 1140924421)) (node (lf 129205167055019) (lf 9150548926545760272430) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053955576127045770) (lf 909804096918732812) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9298276040563618513076) (lf 127550328922204) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971768328) (lf 900799095412162576) (lf 1098981670956793916) (lf 1224996691971768328)) (node (lf 64325524299797) (lf 1116992771199696950) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553853078) (lf 107758515421220) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249050869) (lf 909801897694150664) (lf 17249050869) (lf 17249050869))) (node (node (lf 10330573028833030733832) (lf 8043681221830785957916) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 103916399648923) (lf 8265069196502723313736) (lf 103916399648923) (lf 103916399648923)) (node (lf 843811) (lf 1044957720505810986) (lf 843811) (lf 843811)) (node (lf 3522833) (lf 1098955282677727244) (lf 3522833) (lf 3522833))) (node (node (lf 1826971) (lf 109955995140140) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 1004379691844468744) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 945863686705791044) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 1098979471933243428) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 127550328864804) (lf 1138823)) (node (lf 123156108116112) (lf 136347495530540) (lf 123156108116112) (lf 123156108116112)) (node (lf 118210990497927) (lf 891787499385962504) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911023) (lf 108864469663814) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 85766403620892) (lf 9002920932959310135346) (lf 13624270987)) (node (lf 16040452267) (lf 900818886352961588) (lf 16040452267) (lf 16040452267)) (node (lf 15101190345) (lf 860278798225293332) (lf 15101190345) (lf 15101190345)) (node (lf 66528305946681) (lf 6567707497755597504520) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 85767007600668) (lf 127550328897624) (lf 5570453523)) (node (lf 30239992635415) (lf 981886980865081402) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868874) (lf 860280998456541222) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056415) (lf 6272640659568023879692) (lf 2056415) (lf 2056415))) (node (node (lf 33537051025429) (lf 981870488190664732) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860077) (lf 981902372551442508) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 1044932977064927282) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 7231952420594004721684) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3244381) (lf 882796792604295206) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 138546787516460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 1098983321566609416) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443662547) (lf 122609103208522) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720901) (lf 109962102440008) (lf 8560172056890246201400) (lf 86321394720901)) (node (lf 100617462112403) (lf 981883680853688372) (lf 100617462112403) (lf 100617462112403)) (node (lf 16309215443) (lf 891794096455729172) (lf 16309215443) (lf 16309215443)) (node (lf 1153058410315186360) (lf 7231889363602151653384) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12147990677) (lf 810733699934355484) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 123151745384512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839366271999406604316) (lf 105014501244966) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8657969249) (lf 801717705660317708) (lf 8657969249) (lf 8657969249))) (node (node (lf 88521223348365) (lf 1116988373152940076) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905971869) (lf 8265123242996786741326) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638257863) (lf 122607895281720) (lf 15638257863) (lf 15638257863)) (node (lf 3506477) (lf 1098959680724205588) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 846770194608521258) (lf 9597689991)) (node (lf 1908921) (lf 1008901980485582894) (lf 1908921) (lf 1908921)) (node (lf 50033081294923) (lf 1004400582834143244) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712114419) (lf 1098993770618060882) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892722831) (lf 1008885487811002384) (lf 882808886963765308) (lf 13892722831)) (node (lf 64325524299827) (lf 1116991671688364084) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106587207) (lf 1098983322371915796) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 9002839845076273135624) (lf 16846250203) (lf 16846250203))) (node (node (lf 3825475605) (lf 900805692213428252) (lf 3825475605) (lf 3825475605)) (node (lf 16711622837) (lf 136347495825472) (lf 16711622837) (lf 16711622837)) (node (lf 53332555800609) (lf 891806191083634730) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211529) (lf 7305793435686459179020) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 1008906378532012076) (lf 188431) (lf 188431)) (node (lf 11806492703664705601592) (lf 1135030259722092640) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016101) (lf 105015977672764) (lf 16712016101) (lf 16712016101)) (node (lf 3350935) (lf 846774590507466788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490004103) (lf 3424633) (lf 1044928579018358826) (lf 13490004103)) (node (lf 1053944578863022218) (lf 9298167915131978907694) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 1004418175020449804) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 134155384815708) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187983) (lf 981863889644388368) (lf 9002902928456405270596) (lf 1187983)) (node (lf 101716973740181) (lf 1116992771199991862) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 111063492804644) (lf 5973401673) (lf 5973401673)) (node (lf 1056891) (lf 1098953083654471688) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 9298059818845317169180) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 963880278936961096) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 860290894866645042) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 846758097832935444) (lf 3326229) (lf 3326229))) (node (node (lf 1826959) (lf 123151745286188) (lf 1826959) (lf 1826959)) (node (lf 11953940559313576148996) (lf 122604673597448) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772246187) (lf 107758515585092) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 103360267517988) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1099005860212703268) (lf 1335443)) (node (lf 417827) (lf 113257214492716) (lf 417827) (lf 417827)) (node (lf 7896134315035445444742) (lf 1004413776705437704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657395039200723048) (lf 122608834805830) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7453250302387237781643) (lf 98960543219756) (lf 1044932977064902706) (lf 7453250302387237781643)) (node (lf 1433745) (lf 981883680853590068) (lf 1433745) (lf 1433745)) (node (lf 15034073288) (lf 860285395295158292) (lf 15034073288) (lf 15034073288)) (node (lf 113643749955258445145505848) (lf 765686706262540296) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161191059) (lf 1008892084880769052) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 9298167921729048674362) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 860288695038050342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 747674509863337996) (lf 2023615) (lf 2023615))) (node (node (lf 51129237020685) (lf 9150593952646429409308) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311925) (lf 1008926169741606988) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241477) (lf 1098976173398679602) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 828743701471100948) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 9002812842170206535722) (lf 10000375941)) (node (lf 12282355879) (lf 8043591159733843034158) (lf 12282355879) (lf 12282355879)) (node (lf 12101532535098123517960) (lf 666609717040283660) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16846315731) (lf 1044946171204460618) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771571798154) (lf 702640709660016656) (lf 8560181064089500958776) (lf 85771571798154)) (node (lf 6863008549520194945170) (lf 1135006070465986612) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8929206034056095482002) (lf 945860935041040404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615723) (lf 8560054936911655288840) (lf 8389615723) (lf 8389615723))) (node (node (lf 188435) (lf 9150395794262824747036) (lf 188435) (lf 188435)) (node (lf 3825655861) (lf 963883575726948416) (lf 3825655861) (lf 3825655861)) (node (lf 12839492374438441746460) (lf 1044940128051331110) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 17249050849) (lf 7453313345080875483148) (lf 17249050849) (lf 17249050849))) (node (node (lf 6936696433977169445004) (lf 98960341893164) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138551150198940) (lf 8265123247394833252438) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 1098983324787834936) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 846767993437601828) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 7453367404769078444074) (lf 11208351879)) (node (lf 1400875) (lf 7896107279136445759534) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 860290892316508172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980582645) (lf 14966030424) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 8264952072126085890064) (lf 909830484728037436) (lf 13892706439)) (node (lf 33538930286629) (lf 981884780365217846) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215052822) (lf 105014769303588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329235005) (lf 7305793433487435923464) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3825475593) (lf 981870486714056732) (lf 3825475593) (lf 3825475593)) (node (lf 67624059232299) (lf 963880277192048712) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450662432) (lf 945860936517435434) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3178765) (lf 8560181039900245147660) (lf 3178765) (lf 3178765))) (node (node (lf 1319067) (lf 102258876825644) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 122606687084582) (lf 565315) (lf 565315)) (node (lf 7449960523) (lf 1044957721713770556) (lf 7449960523) (lf 7449960523)) (node (lf 3473729) (lf 1098976173398310948) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900799099506311300) (lf 3187075) (lf 828760193877082162) (lf 900799099506311300)) (node (lf 33538124898317) (lf 819754093328646196) (lf 33538124898317) (lf 33538124898317)) (node (lf 1495245658989821964) (lf 105012756447244) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16712130743) (lf 630578717038575624) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 8265069165716397735952) (lf 107758314258500) (lf 10805715085)) (node (lf 134702322573461) (lf 963872580610555962) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967257) (lf 122609640030244) (lf 8120967257) (lf 8120967257)) (node (lf 1007711) (lf 6936642381429482881036) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 1008892084881031196) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 9150566955237920948296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 1004410480989077554) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 6936723450620822208532) (lf 3522841) (lf 3522841))) (node (node (lf 2214830097) (lf 109956263641132) (lf 2214830097) (lf 2214830097)) (node (lf 1026930679425286276) (lf 860285394489851912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2064618) (lf 122608700588100) (lf 2064618) (lf 2064618)) (node (lf 3490121) (lf 909834881834975268) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155655) (lf 3342667) (lf 108857557303332) (lf 155655)) (node (lf 794657) (lf 1117002666804314156) (lf 794657) (lf 794657)) (node (lf 98530627489893313900199942) (lf 1004403881100640264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211023) (lf 1098986069003329604) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3359103) (lf 9002857882564526833714) (lf 2885902347)) (node (lf 1433647) (lf 837768491032854580) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339945998) (lf 1044957718492545036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 9150593946049359642640) (lf 108857825886278) (lf 1204243)) (node (lf 846777897163571348) (lf 900822185156345914) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 67626206978123) (lf 14966030372) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105595) (lf 846753699786424332) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 8265069172313467502620) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026797) (lf 1117002666804641864) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925283) (lf 945860937054306354) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 9002776801278559600660) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 765703202024013862) (lf 2483101701)) (node (lf 10773348927599370608674) (lf 1008926169741606956) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933166964805) (lf 74773166751752) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990771) (lf 1098987168514957382) (lf 1990771) (lf 1990771))) (node (node (lf 42333143965709) (lf 136347495456812) (lf 846777891189915704) (lf 42333143965709)) (node (lf 32439150206995) (lf 7600959377255090946100) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728595) (lf 860290892853379092) (lf 1728595) (lf 1728595)) (node (lf 141303956283577) (lf 891787497707962376) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 783712102170083356) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 1008916274136809536) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398229021) (lf 882796792805621798) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067577) (lf 765688908372852748) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280084) (lf 810743593928343596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570810925) (lf 1117015860944044108) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449944167) (lf 891817741928415288) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 7453331363877431509012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 7748461266753439596586) (lf 1006706695)) (node (lf 1515687) (lf 8264961095818015064110) (lf 1515687) (lf 1515687)) (node (lf 13490512009) (lf 860278797688422412) (lf 13490512009) (lf 13490512009)) (node (lf 13724936103172250681444) (lf 115461539430482) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140973575) (lf 8264843985735028801552) (lf 945857082723811384) (lf 1140973575)) (node (lf 1482805) (lf 8265123228703135580212) (lf 1482805) (lf 1482805)) (node (lf 16376283332) (lf 122605479329812) (lf 16376283332) (lf 16376283332)) (node (lf 8255135803) (lf 8560090965708674318344) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 837755296893321244) (lf 5838921751) (lf 5838921751)) (node (lf 4362543157) (lf 1008923970718318656) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 1004400584847409194) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 9002839847275296391180) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413179532) (lf 1008905279020367916) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 516155) (lf 9298167937122211463254) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 891817742196850748) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473717) (lf 846770192460890148) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 8560181056392919564330) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 8043708253324154880046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439435) (lf 891789698409218060) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980549861) (lf 134148203995224) (lf 16980549861) (lf 16980549861))) (node (node (lf 1224988445433233416) (lf 900799095143661584) (lf 1044938474623008828) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 9150485880549023481910) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 105015977410596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025498824769596) (lf 891787498916200456) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10330573028833030750228) (lf 900805692481929244) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 94905178124558541550665754) (lf 1135017065582264392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 122606955757610) (lf 876647) (lf 876647)) (node (lf 3440913) (lf 1044912086343942156) (lf 3440913) (lf 3440913))) (node (node (lf 1269911) (lf 102262098051116) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 134155384815679) (lf 1630403) (lf 1630403)) (node (lf 2056427) (lf 909834889686761540) (lf 2056427) (lf 2056427)) (node (lf 3195205) (lf 101160975794212) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 111056849027108) (lf 1138821)) (node (lf 10805813393) (lf 119852807847980) (lf 10805813393) (lf 10805813393)) (node (lf 118211393167559) (lf 882780300131205128) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943823) (lf 1004413780866187334) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 3539327) (lf 891810588928819250) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 837768494254080052) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714439) (lf 105013292859412) (lf 16040714439) (lf 16040714439)) (node (lf 70926621122665) (lf 8559919828922833928200) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422740499) (lf 837755296490553372) (lf 9003056051943247773766) (lf 3422740499)) (node (lf 1098981675520925844) (lf 1008908577555447866) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 104576584825608357357961242) (lf 134153237332004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 76971988254732) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 9150548916650155622428) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 1008919572671742028) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258181) (lf 105015306584114) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 801722103438393364) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 7231970444888118886438) (lf 4630618117)) (node (lf 1368103) (lf 1117015860944044076) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 1044940126038065160) (lf 48933166964745) (lf 48933166964745)) (node (lf 7718199347) (lf 1004418179181199434) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000834017446539126980612) (lf 963880284506996808) (lf 7453367412465659838520) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 9150485879449511854132) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512451469747699730) (lf 882786897200971796) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9445854497302812360888) (lf 1098953083654012936) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12147925139) (lf 6715425576528734748700) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 113254932774976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1004413778718703654) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 6936777489418304241676) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 900815587817930796) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399665309) (lf 8043744299713359953998) (lf 103916399665309) (lf 103916399665309)) (node (lf 6912794663) (lf 122607895248952) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 9002857866071852417044) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 9002839863767970807850) (lf 2617434119)) (node (lf 15637880999) (lf 900815587818078254) (lf 15637880999) (lf 15637880999)) (node (lf 15638012041) (lf 765688908842614796) (lf 15638012041) (lf 15638012041)) (node (lf 13724936101522781798452) (lf 122609640112210) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301985295) (lf 900799095143497744) (lf 1044936275599786040) (lf 5301985295)) (node (lf 64325255864371) (lf 1008905280094470196) (lf 64325255864371) (lf 64325255864371)) (node (lf 134154513055892) (lf 1044940126843371540) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980598971) (lf 7305739390291907379208) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 8264979100320919928860) (lf 14429642887) (lf 14429642887)) (node (lf 12416639157) (lf 123152819290176) (lf 12416639157) (lf 12416639157)) (node (lf 1827023) (lf 882798991828877354) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 846753701934104588) (lf 3318163) (lf 3318163))) (node (node (lf 778273) (lf 837769590141796396) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 9298167939321234718810) (lf 1564855) (lf 1564855)) (node (lf 16712016103) (lf 1004418178241675324) (lf 16712016103) (lf 16712016103)) (node (lf 3359035) (lf 93464662720548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899086345) (lf 3309941) (lf 8560199070791429079082) (lf 4899086345)) (node (lf 837765199679471754) (lf 981880383795314734) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1053962173196812426) (lf 1004413776973873164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023543) (lf 127558314950748) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 7896107262643771342864) (lf 9003056046445689634876) (lf 9731956877)) (node (lf 64324987297813) (lf 8043708257722201391158) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769431) (lf 122608700391460) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249050813) (lf 74772965425160) (lf 17249050813) (lf 17249050813))) (node (node (lf 1269787) (lf 8265042150715703230492) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 9150512912042392404040) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 1098983323848310826) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 9003056020057410568204) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 5100797996) (lf 1237135) (lf 1237135)) (node (lf 11953940561512800755778) (lf 860268901815189512) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040943787) (lf 945863680263340100) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 882808885621522468) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 134148203937828) (lf 1204359)) (node (lf 303139) (lf 138546787221548) (lf 303139) (lf 303139)) (node (lf 127008023109831) (lf 1004411577682149384) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 108858027212870) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 900809546141335580) (lf 97862709608498) (lf 11476885643)) (node (lf 11745419407) (lf 98961147297844) (lf 11745419407) (lf 11745419407)) (node (lf 13893181585) (lf 860280997248581652) (lf 13893181585) (lf 13893181585)) (node (lf 70926621024345) (lf 6789068426640514777096) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10134659219) (lf 927827290380140572) (lf 134148203970648) (lf 10134659219)) (node (lf 65424633258023) (lf 9150566947541339553850) (lf 65424633258023) (lf 65424633258023)) (node (lf 999919527894007962) (lf 1004396186532397094) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056383) (lf 6789149493632830849036) (lf 2056383) (lf 2056383))) (node (node (lf 33537051025421) (lf 9150566931048665137180) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 1008923970718318668) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 1044957721042681906) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 7305739396888977145876) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3277149) (lf 8560172046994641551398) (lf 9463472261)) (node (lf 10847144912193109418018) (lf 810743594733699118) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259970569) (lf 1098953083654496264) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662515) (lf 111063492952138) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 109958679560259) (lf 9002893914660080746552) (lf 702640716170477700)) (node (lf 133602945179827) (lf 1008905279020564532) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430134419) (lf 909832138022010900) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410180968632) (lf 7305676339897124077576) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12147925125) (lf 8043591149838238384156) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 7516815424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861148) (lf 122606687289382) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657969217) (lf 9002812825677532119052) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638229) (lf 1135002771930857516) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916332548252) (lf 981897975981359182) (lf 103916332548252) (lf 103916332548252)) (node (lf 15638257831) (lf 1044940129259290680) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 1098959680724238356) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 8560136020396645777450) (lf 10134560903)) (node (lf 1908873) (lf 1116988373153087534) (lf 1908873) (lf 1908873)) (node (lf 43435877294091) (lf 860288693293219852) (lf 43435877294091) (lf 43435877294091)) (node (lf 136905641320629) (lf 1099000918718709842) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222795) (lf 79172353753104) (lf 882808887232200764) (lf 11745222795)) (node (lf 29140480991253) (lf 9298276004821570879540) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 1099000914557960212) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846250171) (lf 7231970428395444469768) (lf 16846250171) (lf 16846250171))) (node (node (lf 3825377289) (lf 85767007764508) (lf 3825377289) (lf 3825377289)) (node (lf 136351858475188) (lf 138546787516480) (lf 136351858475188) (lf 136351858475188)) (node (lf 12986944728738600517664) (lf 1004411579963850794) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227913) (lf 882782498684698636) (lf 3227913) (lf 3227913))) (node (node (lf 778263) (lf 100063074762796) (lf 778263) (lf 778263)) (node (lf 96718788228421268288241696) (lf 105012488036360) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016073) (lf 103360469106748) (lf 16712016073) (lf 16712016073)) (node (lf 3375425) (lf 882803388063301668) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907717) (lf 3449251) (lf 1098971775352143914) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 6863008549512073887796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688525) (lf 105012756414476) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130803) (lf 1099005865245966440) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 79172354015248) (lf 909834882774548548) (lf 9731940489)) (node (lf 134702591025331) (lf 900822184887844922) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901719) (lf 111057050353700) (lf 8120901719) (lf 8120901719)) (node (lf 1056879) (lf 9003056017858387312648) (lf 1056879) (lf 1056879))) (node (node (lf 3959644179) (lf 927827290380402716) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109995) (lf 9150548940839411433544) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 1004406082942500914) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 882786895388770324) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627507527822) (lf 7516717100) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940561512599404548) (lf 860278797419986952) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16913350884) (lf 122608700555332) (lf 16913350884) (lf 16913350884)) (node (lf 3260743) (lf 1044938474622779428) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 6789167522324991524902) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1117005965339246636) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 945860934235734024) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317723713640) (lf 1044943978019749958) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1155085) (lf 100060054863916) (lf 1098976173398655026) (lf 1155085)) (node (lf 1425552) (lf 1008905279020466228) (lf 1425552) (lf 1425552)) (node (lf 13826064528) (lf 801722103908155412) (lf 13826064528) (lf 13826064528)) (node (lf 136905775554793) (lf 801715503818375176) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 85769423519772) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 9298276008120105762874) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 1004403883113906214) (lf 53332555817037) (lf 53332555817037)) (node (lf 1958111) (lf 8560036924712169029644) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569877) (lf 9298167905236374257692) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 119854284357708) (lf 35738221912093) (lf 35738221912093)) (node (lf 2007269) (lf 1099000916571226162) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 8560117993903508357140) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 6936804527508742930474) (lf 13221601413)) (node (lf 11745419399) (lf 8264952088618760306734) (lf 11745419399) (lf 11745419399)) (node (lf 13490512069) (lf 1004384090159480844) (lf 13490512069) (lf 13490512069)) (node (lf 16846315699) (lf 1044957722653294666) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771370446980) (lf 6641530507245635469328) (lf 909828285704781880) (lf 85771370446980)) (node (lf 8929061901273753084066) (lf 9150512901047276126260) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443400389) (lf 945837291984273428) (lf 16443400389) (lf 16443400389)) (node (lf 8389615707) (lf 6789203534629336137736) (lf 8389615707) (lf 8389615707))) (node (node (lf 188423) (lf 9297969746852769595420) (lf 188423) (lf 188423)) (node (lf 66524279136309) (lf 981897974504865856) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 1044957720237375526) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 7748461250260765179916) (lf 17249018081) (lf 17249018081))) (node (node (lf 720662262378037388) (lf 900818886352863276) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1135011022429913244) (lf 9150566962934502342742) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781927) (lf 1099000916973879352) (lf 16577781927) (lf 16577781927)) (node (lf 3195187) (lf 91265370996772) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 882798991359115306) (lf 13355835527)) (node (lf 32438747504683) (lf 9150485876150976970798) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 882810539720867852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104933028021) (lf 127556167467096) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892968591) (lf 9150395787665754980368) (lf 909830484996472892) (lf 13892968591)) (node (lf 33538930286613) (lf 1008906378532094006) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116164807) (lf 122606955348004) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619388) (lf 7453367386077380771848) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5972959241) (lf 1008892084880932892) (lf 5972959241) (lf 5972959241)) (node (lf 32439015923739) (lf 981894675969966152) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589668512) (lf 1004418177033715754) (lf 140752589668512) (lf 140752589668512)) (node (lf 3244301) (lf 909804096448970764) (lf 3244301) (lf 3244301))) (node (node (lf 1319063) (lf 900822184887795756) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 107764958093380) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 1098983325056270396) (lf 8255266891) (lf 8255266891)) (node (lf 3506497) (lf 846777889042399268) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1812045835) (lf 3219847) (lf 9002839868166017318962) (lf 1812045835)) (node (lf 33538124849165) (lf 8043600170231632674868) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 76972190040076) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 6272523563778688778248) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187981) (lf 8043744265628499492880) (lf 1044942872669519940) (lf 1187981)) (node (lf 103916265447573) (lf 1008908577555349562) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901705) (lf 12818513956) (lf 8120901705) (lf 8120901705)) (node (lf 974959) (lf 666609716570521612) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 85769423781916) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 9298140907827865796680) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 891817741525762098) (lf 1925351) (lf 1925351)) (node (lf 3162395) (lf 9002758786880050085908) (lf 3162395) (lf 3162395))) (node (node (lf 4362346525) (lf 927851479636181036) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 801715506838388744) (lf 1630279) (lf 1630279)) (node (lf 16913350884) (lf 1044942878508122180) (lf 16913350884) (lf 16913350884)) (node (lf 3162443) (lf 107758045659172) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p30274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d28ebc58f0b95185630a86110b11475610d808104d14426228848f084523b64768967014a27f2878d10921fe10c48785109886e10ac88451d389fe2dca4c7c98f144a029448151d189ee13c427a8b82a39f473c0b081591df5473e7a081571dfd473621b858f07e92b8e57191cd14f20d3454251cd86820d1455151cb8e221c1c35a51c98436022413447ed90721fb23b9c8390ee5471e2cf86f10cd91dd63ea8774a38b1824420886310c218828e1c6090796032414651c19102220c42e51bf8c1218828dec72d07ad46ee2a087350ab546e61f3854f0a9a108a8dbc6a30d561c8a8dac29b012a037c23651b38112099a3dec87d0f7946c62c486530bed46be09284bc86330f2418c51ad8eaa1f9a8c2c3c5230946ae01483f2a3530f9c02f80df0845469e048846aa34b1534300801f02fa07da8d1c8890f6d468641e878591061e128cfc6cb0d921622060c523141d02f605e800f01814676048846ca337074c074519982ea14428cbc6090c454656048846e89731b4425c8518a32716648c8c5e90bf546362a0820d230a156c8c3c7df108721144215185841a0f6a8c0c03d022e007a8bfc6c702f20d9a2afc5490abd45e62a583cd0db21c8a8bbc04107f945ce2e686aca2e3197437941c78c82049416041c5838a07740e3516f85b6042c095516d8b2208aa8a3c5af00a6102a85cd1270fe301c43cc875590fe1d523a1c0f901710fbe8b785a107dd15c607f80ba87df0fbc7688fe7042e1d0c2cf90cd0b1615f42bc90b10ae208ac16382ef05d60b647cd90a520fa046c161836b209208a47a0803d0e9f06ec09c457187de3b4485884370e8615c485f83e10b161e7c3a787ed07e91ade23f849e8d671adc38486b28e87009c7f345718ae215ec2bb874307be42e4245846c8e8746042b883ef1da210dc8a387e50e861fc42bd857722ee11b28a3c58b07e915c61f78ed10b1602447a080230b4242c41ee843707ea0fbc76880911e82008c04d904922e2162c3f6874f0f3e449c7f343efa302167c86691870c5641f42b8917f001e162c6d68daf07da43248bc916d07de1fb43a7879f22e63d04045808f209246147f384d1231242940dd82f9228d45ce864917f22e645e623c847322f1461e8c385a1216245fc8c68091217e463e23990c8a30f168485883dd1fce085c8bf858b22da462c3f28743109245cc7a08091011e42fc82485e30ae616b48c351738b16167c866917f0b4242c48b6918b0fda1d3c3cf8fe7042e461400d857d0af2463c8249127045609fc16382d9214a45cc83e518f8fda1d3c3cf8fe70b4208a4858518b87ba0fba8c3c249205945fe2cf90cd22fe3f9c8c591872301462e2be857b05de0b647cd907d0072046c00f5187a30e462c01b918d9e8211e4864518ba3161e7c3a787ed230e3f9c01a83dd22fe162c2bd857507ea109421490b900fa107c07c848b1e8211d485f518b9fce00d410b858b0455460e01b9182a30f3f9c01a83dd042e167c866858b230e00e47cd82ef22ce1fb43a7879f0455461e7f38035042e45fc2cf90cd0b1615f42bd801f07ee1fb43a7879f04560bbc16c91871f35462610b82eb04f208b28c3c11b20f90fde1ee83f6a2ff45fc8c2c5a11fce00d4858518381f202ea8bfd17f0b4242c47f38059205a086402b8055002e00342cf90cd0b1615f42bc8dad1b5e08ac16382ef05d60b647cd90a520fa0b0c1b5836d209207dc11481b7228e3d028bfc05b217245fc8c0c5a1216145fe3cf874f0fda0f7c2c5842907e945b6212916ca2fb1fb43a7917b8f3e449a8bcd0bf01223d028bbc47f091642e42d5804b08111d2e3a5886d0c9d45d63438151066545ce1b582c2a2e309ec7f3516da2da45be2cc90caa2db005400784371da245ae081807c8fff1ffc43e87e4a2d31ffc43e8796845300bc10d827b0b2e08a28b3c59300660fda8b2c63f0db20b0a8b1c10d025545862ca82ef0459457e343815109d54576095915b8f3a1dc642c8770a2b31a7c3528722a2af00fc1fe5155828619c40b5869d22a71dec4228878a2a31b3428c514f811e02da8a6c3e90bea026c236514b8dae0dea8a4c08f052209ca8a3c1390036045c07d80b6822f046408b81f6a28b153c30b8492a25f088c17e912ea287222442d514190fa1ffa89fc7430fe11ea643e87a890371d2c40d48518b5610223a3c74710a144f62e585690c8d44de2ce91368fe71d1c3f9513b900621cc40c47a58f4a21fc3df513990fe1e9289bc3e508960ff23d5c7a510fe1eaa3e0cf771fc20bfc7f747a390fa1e8a3d6c7c110e61eb23b4c8630ed118060a5814f003d17f630085770bf905260a68149003d44d636681830a3144ce06480ea87b30f141ec513185ea046c1604ae386960d1c19e8ae2a25f046c31b82c0a183077c0f381c2a15f42bc8598475218142be23b8479215d44b65d384f1173544ae0f081e9038544a686882eb1fd13b9e214843708663b9a893c2170451448e10f85810572091288fd1212246447a797cf2f1e0e0b647a95123a2463fe41659086a243448417082c905ba3f72892c70f0e0e06041be5123859e0b947ea511fa23e448689082d505d63f4a890cfed05a241fa88fcfdf20f20b64855405d80ba01840fb43f187ba0fc277cd11f2242008c0138ef8a243447c749802d1cf5447e012802b006239f288ec20d07ad) (ReplayFast.packedGroup 6 0x48c2921c7770ecd4906115923f8f421fba91ec0c904be03a48e18765a3461d9291dc6c708aa144291cc3d7241605aa91bc0cf0911481e91387df0ed61cdc0ff92071576029c91980cb157e2abe24a806f155d147636c851ca46b032c24484310c4548ce1ec922101d10aee369818505760e02918d227110b484c310478b8f162212917c14302d548b639683d8a457060c28d52298b821082904c1750a521afc28848318de213423bec6c12266182412f885b23461f3c904828c8def063436c851a8c4b1df4418461f8c4a1bdc30f522783fe488a912c383040214b48d88aa2a4471cdc1ec52218ed61f7a90fc73907b148768d081a8a437137c26351b18e7246c290cc8610c45485e0b981a8a42b1b3428d52138fc2219a908c7410fc9483e0558284a41b47942ae520b8ef61f7a904c1d306d1481e07680a7157547a62ad91e5908621928efc76d01d51e1e07687690f0d473640d87eaa3831afc28751bda3821b8a8dac5590dc6216441e51b1a3620f628d9c3d723631f7c421855aa357050c0b3519983062b2a02bc05500ae07da8c6d19b035121260ed8848a31303a4310876d8eda219a8b9c40f09d945c606580eaa2df14bc2ac516d824a190416151618b3e46c289ec58d227945561f491b4a173009c85c514989ee4552899c729237d44761e2918c911f0f448f4488d80524732445c21f23c922261e591de910f0f148de488387ba46aa440c5e3236521fe2a1919890a30f7c428487d8062458243bc595231121ce10b916c90db00cc8b748638cf245ca422c73b22e120e61109148855708741554225842e08921edc3c507b50a361e5828c84d3086c13442678436099a231c3e108c520be10491328ab715042ad440587be1012205c3df08150c6e1e4831a8477086411d4237843208da11cc219047108d610c8234851f0f2c147445f87c2117a1b2c3c706c908ae10b822a844f085c113426584360992116c21704590ac610e82b0855b087415647e3878a44721ebc3c507ad0f561e283d487a70f141e943f387ba0fca257c3e3095d101e1ef840688130f7c204440d87be1032255c3e3095512b61f184ac8a23150c28844878a8e121a286c5430a191e363f1878c8fc31f8c3f047bb8fc61eea3bec7e30ef91db63f1876c83b721140ed4789908a1e22405c8451015204642288108ffb2114417476b908a1daa3eac8450ff91dee422877a80171f5400547a18faa1e823b1c7d50ec51d6e3ea875a8f871f543e1474d90721d32414c83910511d8641c876090c3218c430480f90c6203a3d9c8630f651f1643b87c4903b21dc40e47fb90ee1fea42cc883110120b6441882c9013220c40447d191061f423d8c8830f611e5644487948eff22243bf482b911220aa3e7c8890f9d1f2644487c8909b2164436483790b220da413c859104d1f4e42c87d28ea321cc3a8483590e620d2401c87310051d7e439875e904b21fc412479390fa1e4a0bdc87d02f51d0643e8740902b21f440a4705911e1c12425c88b0e09212644687048f2b221c3824573909615ca3c9c8490ae51e46426857283b71e4c0ed478d8f2a076a3c0c79103b51dfe3c681da82f71dfc0bd47518f0205ea005c75100151d363a6800a8e931d2400547458e8a002a3a0c74100150d9e1e3836686d30f1c1b4450f8a86143a26dc54509b513762a284dc890b151c24244898a8e122222ec3e108b911861f0846089630f8c25845598a8215622abc5410aad0a4e1108292a3eb152c8fa51eb879a47aa8a8c54b22a147861e691e0a377082c8dd51858e7246128e4c5e32391469e1f491a6a35f19048d7519587d246528b3c3dd22cd4816108855ea2cb088c8b2517f878e45fa8cec3e92339451e1ef9146a2ef0f948bb515787ca455a25cc54b0971452e1e6914a85370f4414d44938a9e124a137c22104dd09ce110827284e3088413843fd87ca0ff228ac54b0a2911c61f4847088d70fa4235446987d211a2898c22322610cc61e78330866b0f3c19a4337879e0cda1c0c3cd07010dee1e6837a848b087c1224275844209d215ec22305790b0611182c0897b0fac25e442187ce1082276c54d09d913ae2a684ea865f0f3c1974333879e0cca162c22305890afe11182be8587088c1614277844209da211c3e70845107e1f3841e88370f9c20d441d87ce1072236c3e908d911be1f4846e89cf153427344e98a9a13a228ec54b0a3914662a585188a2f152c28b451b8a96146a8f8c3e723e1476611091d8a2bf15348af41c78446071a8bac3cf22e9480e01f9136a403059c41f877790ee1dda3c7c78f03b547fe01983f4a3fb16043364821908a20823e5c8770f9521be437864ca3f700cc8fcc64d07ea21be3f6886e85270a4c0498272a3ef1dcc43751f5831645428f9c05900ca11428f8c0650b82108a06dc2230d9e1b2416240d781b6035c00f43f587ba0fd28f7c6cd0de547b61008847034e1e2e3f1878aa3c708348f151eb8d9e0dea8f4c26d06f515762a0855ca3cf20fc43ac87710e9479614882708f5f1ebc4b18953070e24828f1c5410e7215648c383d88f5f478c4fc838913d10df61e6837c8b7f1f543d745bb8b7e16ec39142af843a0aba8f1c393073e2c0a8f0c6cf06f9450e42a875990721d623dbd1430f6d477e064828e86ff0f341bf51dd879a1b3c1bf51db8302070a8ecc5f50136)) (q (ReplayFast.packedGroup 6 0xc00282690f5a0ac268accd904f2345297dcb55068a2b8297cc3d1053d4bb61e683d125d927664fc834113b1345668a92f7879a0f4491252f58c56042c1a082af0f7a21a41a6864ca5e706ec1db52ef8c6e0afa968c081016134ae6958cd88f371d7c3cd4d2ba5a2346469582d91a820b4469092dd879a4b4a695d2dd04aa34aa967c43507e934ae69e85911a56349401a88730f3e1fb41fa84331a6934ae96784251a7a164496e83cf25de325401888730f321d1c1ab868b0b9634d42d581591a56110c5fb52f1879a0ee2977cd3d0e1e1c742628d411a6a1ab4975c69101854b3e69e92eb17ee009c439879f0ee616848bb9157192a311c9678d38a5db023c13752eb84a64b72967d2cf0062067409552e98d160d5a973c4310b56012c205515ba2b608aa972c4290b56475a970c5990bb14ace01a92b2a5bb34740f883cf0e3a2b8c96e92e50bae173c9708d3525ce349421a842717ee34ac02d842109d6056c2618c94a5cf34d4262815b19294b961e78d1d15c64b8e387871d0d694b861e792df94f60d0454a52dd879e3474571870f0e3a1ac2968c3cd079e0afc9388637192a350417780310b2a08ac3ce884d25a21a2c1ab8ae31a394b6e116864d25b321343ce52d7807644da96ac62b0c994b4e37883b8a5a30f341e782bf0c4e18dc3268d40a59f0f341e7810702160af468c52b789ee4ada966c39d110d051e1c581470cea0a8c19d8319110e1f263e487d6a4670824919463f806a45f48c5463b8c7e18ea965c0310449199e32c86670c29498e0679262a59310cc8eb52c7840e059c3bb883f0ab94b160c686d90a314b0e39d865d0d614b0639f86b081a30344069801ea4431cfc90241a9a4420f6a0b8c0a302e206a21b3c1730d820d9a95fc685066d4af639585210ab54aee39f855ea573082c2ae52b7828619c426d52b58542190c18652b38b2e0fd2958c87510c21a7437f861a856b052400f82b50665460604782212301487690e8558a55f0d140a086730635474e8e891d317894ab651784ff14054a9e27d92a69dff067c0d08efea5574aa4515852312454aa6290852f12354a9e27884fd16ed4a96338869aa54705f40de52a189fa44b24ccc52b0a5a147c4cc529f8966139a94ec181075e06f294dc205073a1cb41a383d695af01bc56b4329a2460ca294cc23d053548f60a3923ca52f06dc08b5295858e49c488f521f841a097c1c386c702f2487c1b4c3690fa21f62949c08f252317ac1394ac587662b12947c20d243d4a360c091e0a51708248e1873723461f5c1ed528983d20a4c1bf485b8f2a216a8c6c1fd0ed61e248c652878842124a942c4b309d51e1e3c381a2a4f349e40c382bca507167c3365281809208ea93fc1ef066d49f6037816aa4f3071c93c82bea4970804925527b8d7e1b8a8b2c2c322ca190428c52798c7e146293bc03900f949d64078840a4e705f409681bea2ff0a8c8bf527182360af2937c15109d949b625e84ce9153080c454526b89e22efa930c1d501d548f633a8318a377005c09c48138f1a204a3c5c78b03511e063bb8780816f00f405b51a58e8e15ca8ccc4b322bd2b563a387e695a30f349304abf8eee1f6c1ed4aa38b7a1082548c8610c3d272e1ec81a9127b1e243ef48dfa47e0fd2454c60701964622061cad111be03fc56a8aa30e6e22a424c8abf0c0e084c06189cb0c42219c3f09223073e0e1c548893c95a308145514abb816a4692454cad123762aec56a8ad10e6a237c91e893d041e03fc8cc855b108221844548620a40f05f40bf801ea333030c28f9198a37708345514ad7828205aa46fd20711be2b2e10892530bf90ca619482c0901b20b44064ac58302477246fc8df15a2082c9038ad50e6a272c14f8abb094212942a7861701be46ec295851f15ae2b2c89a84a709662b1427881430aba20fc420881d10c2136c37f8620a37702a439a820b237620fc41e8841103a20243b4886108f603a4310845303aa1bfc24983ff081e2b1427884dca4d305f409681c090b7216c3104a91a3b62a42933c67f0e45499622a92638c1a121a930c6d306fa18ee31d8722a4bf1834146525d8b96496e3a38798a4b318ac3c952578fbe4956421855ca49f1b5c1bf5199a332070a903cad5249e237c49e8aa313960e7c90352538e7a157a928c6db0bf948b61d1922ca49f237c49e8abb03fa2b4491ec52d154648f48d8524b8a5e1cac2ad523d873e272a912c5eb04e12abe3968a8587b21b8c520c8590fb122ae366922a81872b5455187370706030c31088670fc2081491140c395aa030c46f88a98c120a7452040c395762b549128383115622a455783b315462a444e58737041202a4911923d24661f7c3eb87d90fba290406181d3018e0314065876b0f9e1ec44308abf01da0a0c14286210c3e185c036825d10e61bec14d879706ce08f43a082a915092abe9258ad507062b5c3948aa30412488c3ee88610c42181c55f8aaf154608241c18ad524461f7c3b58abb01da02a44e5524d80de03aa925cad5244a0e0c568873524962a8c106922323621f7c421855d1576147c565854b226a12cc2788ac4a4972b5c5688383157614ac5519249841a46c2906d20d0c41491e3038620a44b2b5449e8383244a237c14e8a41154649163049230a44b24f49128ad10706481c5515225927a489455d52318e6e) (ReplayFast.packedGroup 6 0x2ff49858c1f09aa043431484ae997b163416d8d3890af0f7c69a83fd08962f1c21287170e1e078c0f5804b1c22361c42b8ccf1876330c66a85ab0b1a1a442e5884f227e2144205847f09aa32f49858c9d0abe332410e862b1c561e4c28d85db2339215e0ac84251cbe39942d593230b1a215c2e5824719b1361e2258e11084a1c3c0f184bf1a4a157c6c38159263e31da991c025079e1e840ab8dad06ae0b1c4398cfe9b0f012c38e8d1903e213b41e78ccf198632f42d584d508161fe43d08d870d32328c1ab82c7262e323a708c04b084a0f3438783cf0e3a1a2c35686650caa12fc15f8e11199e330c65e8c9d0b56135408a862f2643102c2578e1b90361fda708c425004a056472f8d8b19fe16ac16b8dab8b2249744394da797ee34646098bf71a323854659c15919652f1e69a83fd0492109468c87170e1e078c0f5871d098a130435685190abe369c5e38e1f1c2a389470d8e110b1a1a443148dab1a3221c43d08cf1079a0f3c013887305b20b1c9388d7e978f078c387855f03d61c5c28c871d0d5a0f3c5e38e5f1cca396472385ab0b1a18a47158cd925ff0d5c16382ff19fe374401388730dba4bfa715c58d0b96214c4268dab8c8e14ac2928bcc978f078c387855f03d61c5c28c871d0d5a34640f884ed1c5639ac72884d51b56394426a8e771cd6078c387855f0e3a1ab468c81f109da1c5c1e78cd906ae0bfc3798ddb09fa1b745e34e2b80961c3c38e86ad1a3207c427683cf0b5638ac72a84d508161fe43d08d8719b20d5c1638d0f262f009c4394e2b8b56163434885cb109e44fc428840b08fe135464a8e2b08aa46562788bcc9b4f078c387855f03d61c5c28c871d0d5a07c42768c13185e465461240a197ee34d41fe80a1089a131412584c11b4e396423b91911c61369e387871d0d5a078c2af81eb0e2e146468c81f109da369c6098c2f232b30d46148c1f0d2213546d5cbc50a3e2efa6d3c70f0e3a1ab40f1855f03d61c5c28c8d1903e213b41238cd91b0e05846d384d51b55361e5e28b49177e058439c851f2239350627b84fd1201240e48184f1120d02865fb8d3507fa092c5fb80a1198611345f78d3d82c2091c65140a197ee09245fb80a1184a028e0ad8247180502865fb8d831a320f3c1e880a1048a011400b8d3d02b2028c1ef8e148147085c01583cd079e35046c582bd26160b1c43980a3021a391a6a0c2170056042c16b8d408143028469ec1591cbd02862c0857f005610941e683d10b2234f41ef804b1b0e02843cf8873224e0b5c13d82711a89028602583df042e00ac3ac807102b202843a68e0b8216362a6c3c21700560f341e782bf058a0b1c0838d41814621ca69ec1591c2934d668c83cd079e0f44006800f00220084020803b007e0fec122857f0b0216942db8277058a319469a8e1f1aa632cc6788d7f0b2209ec08582d7224e1e7c3b9812b033a386a69ac3cd07a209dc69a8ccf17de323c64b85910862012c13d91270f2e1e7c89f8759081201c423f80e1093d34d61e683cf058a0f4413b8d3517e62fec5fe827b02160b5c112879f0ee604ac0ce8c289a7318ac9864d3587be0f341e782c507a209dc0258d3508de34e423b80831a0634f42188e6a9a7b085c02583df079a0f3c1628d3d227e1d04205810d0216134c25e8d869a6b34946a08d351b07056467f4d4182b2362a69ac21705ae042c05188730456165473b40a38f2e1e7c3a08773014604aa632c3cd07a209dc6418c3b18ca31445f48c411a6a10c416b804b08da21cc23f8797227e214269ec7530f2e01c405492cb224e0b5c2c88d929a7332dc7058d59183233d46c183df043609ec040804b05ae042c69592ca9a6b320c61d8c6518a231ac5f48c41189a0f7c10e82d70216012c04488731a571d343cf4d258e2e07ac25f85189a330f3c1e88d158b8201941224cd999b2345473286931cbd345634c86951ced33666d68db70d2236f264ac3cf07a211a4235857f002a0912623c5e923292fde69c8d251a2a32545fb8d3d0b3a112c8bb4bf799b216445fb879d109a34e46928d15192a34ac16384c51a8234d468c930c97ef33645fb8c47005a345464a8d391a4a010469582c7226e21cc69e4bf781fe345464a8d391a4a13146a08d1919b2480c69e85911a6a34ac16386910c9a21c43d08041262e009c5fb844d026a4c7603e801501714c5e66c8591262d34e669c931d08f2311c98fc3d101fe0a7a98eccd9006a165c69582c724820fda98dc7a104554c3e245914ca603237c1164d318b561012690c05b0841347604485e308c1345669c8cd9006234ac1638d151a8216541158d151a82346466c85951a6200c469582c70f3e1e743b9884d261d34566988cd9006234ac163930117ee34543cf87730256067c0ab8d1c9a2b336469582c72596345469093198de217f298bcd2b262b0b1c1154d1d9a420c0468e530199b200c469582c7262634942cb93010f3e08aa980ccd91a6200c469582c70ee604ac0cf8d210de24c02989c5a3262300ec22683fca61f04ac32786db26014c36348864ca60706449814a43868a290a980c191079a067c1de8d209a3318ac9808d189a6304340858d311a324c2e1e683cf2613049432082c4a60f17a42fb530580760ff2981c6db07794c061e683cf0c4e18a416281251a614bfe3a5879ca5fb08943cd80ae8007))) (q (q (ReplayFast.packedGroup 6 0x39526f0c0810106353464a8de69b7b0b941154d1980520fd48d680708e971d2c3fb4cf18fce1d1c1a291d6903f0d141a689d08143028440f8ae995d216442c78cea95d337fc2cb8d08903f02845fb8ae919e2207c6ff80351a32387c115879f0fda0924617842b07e92a262bf85f6903f2fdc0508cf115d22a246de83dd006a08ac3cf87ed111a3782407c80f103d37865748cf1079e0f448ce803504561e7c3f68d19182610a41fa4dbd97ee02846f08dbd045537863cc874717ee34640508de10b560f3c1e88e770b9610c4606919d80b209148a9c5750afe17ea73bd33117ed2a265fb80a11a324c945fb80a119e22a24574932f01423814728c66b0bf936f601392a09b070f341e78d5382360b1269ac143254a340e8a9816699e32a246758cf11a1133ee36e864e99eb17a48ce4cf19a3233c421483cf07a233ec5f98059049a091467285750afe34d44278855227e1fb41fa918b000200bc620932319ea11cc6814d35a5ca1a4c687866b0bed33ee2d5804b08520f7444687e5227e102c3f3874725ca13dc67f4a8995122ba46758d351aa6093467d8bf31b06323a6a9ca8925c60f3c571835719c934d66848d0f1aa6030c3488cfe95132ba468c870f0e3a2a2469a8e1f1bc238941ee80351b7a1abc1268e51182536f668c80c30d22385269acd35265a00d4115879f0fda0fd42138e5e9aa71c3c38e82470d5d34d6387871d1bfe38146de8c0d049a368c357869301852a265748d191cee2a240188ae91a320f7469a8e1f1aa63946115879f0fda22326a9cd19234934d669a842908564cd269ac03126552a265748d1926524ccc0348a89085634d46a98cce9aff4bdc6b44d5383e21c7427684511cbe2aa426a84c31ca12a2603486431afe2ba468c8e1f086e4bdc6a98d1915124b746e34a89879a0d6c2288a88a667346499a933323494cd61248c2ea6674cb4994cd191cef37846ff92a11b7b16ac1e78027086208ac3cc87470b961a2c57183571b4533862c1866c95d30f34163932915d233ac6bc933305a238149698dc095d30b1c9948d19079e2ba46848cf119c210a46de8ce5049a2fcc0148e771a1e18ac16a8ce725e21b6c1fa87eb109a4ba43234e7795d20b1c9948ce11b7a339467d8c8f05a64b746734cfb99fe3464678824d17e6012c0148d09085216ac99b87e5098644fc67d84d5081536f616383cd059e0b2468792d319cd2ba616393351afe0b441658ae91cee4bc46de53379a320fd421a90f09b7b00d468c8dbc9cef00d468c86f11b7b376c6e38da108520fd46de824d18112ba601a8d191c4a39dc2d5842915d20fd26bfd3291a32366c6bf8d93267200d499b9126a6730f3497b8d4504f24b4c6ba53378852237a99ac2c726520b6417282471ae54cce67582d91af14cc634982471b454cbe01a932aa65b00d4214932b91be08aa994c3cd079e0f4415f82bd0b02005c1225327879a0f3c70292ef1af135fe1e683cf1afe4bbc7125325a64a378421892a0a64b34642148437234909de0478276a64715fc2d2919d08fe102297fc081015d4a861248c0ca4ab1e8489351a58492304a708c8df224d34d66de84311a6a220a6dec0270862012c1e887ef0eb601c46d3c0e1053d34d601385ab0862012c1ef888d0fca1fbc3f3913f0eb61e843a3885100e2449c2e485cb0406032c054872f0c0e462264ac3cd07a217d404d827695d30f3c3f787e70f421d1c43985cb058e0d2c34583571b79093e01382d910e502862d080a0814746942e540a197ee093c57480a122ee0ff401d80a317dd02865fb8c9515d2093c0508d349a7b215c69cd2a1172d34d62268247185e1c3c1e7871d0d6a300c34c8404992b092c5fb4ae9849e2ba45fb4c65801a0ff25e3c5e308bd2ba61248c24849f02845fb824f15d2112c5e38c651986091c0ab8dac98cb397c38783cf0e3a131473286ad1cb213042c68e470c524bfc387871d0d5a0f3c6d68cd9080b10145764bc795d2112c38781e30e3a2f1c26286ad0abe215a60cc027004a323a5e3c1591a792c3634583571ae52ba60348d19079a0f3c1e8917722ae0ff4006800f00220084122857f0b0216dc13b82c518ca2ba465981e30e1e10bc278855f16c12ba672f8e1519fe330c6b08d8b07be012c10b859101020b5c085874115671e5c115485789a613dc8964853a4aa1f32202c341068a2ce2127c0a117ee34640f883cf0e3a0f442768b3115d210142db824f048a00341fe83410bae36b44298b9a880b028438e8bf71a3207c427683cf15d22cc42028341048e36b2202c0a10e3a2fdc68c81f109da215c0ac8161080a1c745fb8d1903e213b41e6870f079e214c5cd86ad0caa0d5415f4857814205640b0871d17ee34640f884ed080a0f3c57483cd161a1c3c4298b9b0d5a0d542628ab305463272429c71d17ee34640f884ed0e1e078c27e855f172d1016387871d0d6a328c5cd84c519b102865fb8d3507fa0924050844b0e3a34640f884ed084a0f3438781e3079e2f1c6d3885717de30bc61285ab10a630d425f8d25183e157c26a810d080a1a2c3328655057e2ff45f9862f0b2212bc2e58747102d10165f7810d09aa30a42d58d3917fa18bc25788170fe6101423f8c95183214145df8d8789fa2ef269ccbef079a0f3c31b82bf05ee056c60148538b56163434885cb109e214c40a884d197a) (ReplayFast.packedGroup 6 0x2c3665b8d75193a2c346c7c19f1b1d2c366ba81e303d62c340e08932961b0f3c1c58b0c996f0f344dd4b0d86822c3432844598b2e00d422c8cd51bbe042c115879f0ee604ac0cf8e708c4b1ce42ad445981420f341e78cb7194e4bb464b862506b6333c53b831308b132de3158597006a02841e7810b196e08ac3cb879d0f7a2134157864d06261a2c1ab8da0996f042c3158597006a32dc1154cc9a6aa165c01a8c51187631749a38c89021608b43158cb78f2e1e7c3ce87bd0ee62134158886d072e193a3d2d14917b202148ad87a506164d549b0879d109a1e7c3b98597006a0f341e7935d076e0ee40c886db0256042c6cd8d7315c61a2c32847a5879a4c0c3d282c725a51e962cb803526c21e7c3f683f70f4a33242399351196d1e969b092ed0f4a35cc9b1c15b1b154d862cb803504551e960858597006a02843cb879f0f7a1dcc3f6812b07ee0fd49a283130f494d160c88dad084a10d42b88c028f4b042c050870f03c60f3c3d282ab0abe4d1427f84fb15e61994540534583c61c3c2af83cf1cb23584296825f13a94c0e61d8c5702b631da8adcbd92292165c01a8085263e314461d810b05ae4c0c644915b26894c0e31582d702164c0a9afc73307ae21ec34d535da6aa165c01a8c9d19aa18ac115879d109a49443275355a6aa32741778d9aa68b0c041e683cf025606449af514997b202140508d7918be32b49a283131b464d748a4535f877619741ab535d82160b5c9ad8e050c564c0a9adc3cd06024b4a8a4cd79195a0b5c6e0914925da353413c92caa29337046bc8cad02160b5c0189148a68b0b5c018935b1b824d749a28224a6bb042c8a4535b80620b5c0859359263238129acc5950c5608ac15788798f7a1e5a3d2c8790f2e08ac2b28561055e1e9411b48798f461ef443c530380621654981822a939707fc4e5535781fe02f2981c3cd0f3e1e743b9884d02564c0c32746258b2e18929aac2d905ae33529a9c57118514d463789342a69704549a5534f8b2e00d4893534da2fa0fda9a5c62f09614d261e689bb137a0e24485534784f24bdc626534584f24bb46a64d938d52362c2198d929a8b09e49768d44a687167c9835341871626f243dc7e110f51f0e15887c30f214cfe399869b10f61f841ed533d8e660f6a99dc191076d24be1e683cf14ee29e41c4892e97b34c7c6204879846e15a4157457181f221e2042c3cd079e02146208bd91a1e18dc1628011003615c25ecd3391b062f6299cc5830af217ea99ac4450bb14cce38b870f0de54c760cf8c7ca6371e8c11c4085854202142cb859518be4c9c70282c705f60bf49768dc1195a35340188e4104f24b2c8a4c79f0ee604ac0cf8df8810b021497c4e558022006c05d4c1f802a02ea43cc0372639144600880b9803602e222cc255194509de3cf87ed07ed021613b808501fe30ea042c0850a2209dc22c887917b200d4171822b0f3e055c3b98c1e9c83041c72a4c1f85c600d407b930b079a0f3c60f8c35021a18dc095933905892f66321930b099d21e60ab8c8304ae2fa2042c511006a09dc22c930b01fe2f646388c3b18ae021443c8c88810b0bbc0424879879a0f3c31b82f7057d144613b845926160a845ef8c5f1bda32b40188e4125f24ccc98d8085845618a408683e3014208641e187970f3e1e7440a8773109a12bc25891630c9a193c27b867102861afc294817503f61c9c34e914910f201243fe81db0e820214288531ba636317a999c2a1264e381417b8da32637055c07b8c0c9c830b1c6b7c2ef264d09de22c930b079a0f3c8978d8324e2189c2c182c705ea0be46b78dff18be37b47028da31b8209dc1f18d4d04f2089c3cb879d109a095c60680a100921e8c1e683cf1c824c6c1a0834d139e0e2c324531b814208641e683cf13a227748b3c23304c61e4a720c0a107a208d41a089ac9adf0f3c1e69271058e00d46b78e1fa63621c26b7c3cf079a49c417c82c71b06189c897931f1912317432786dd18f921fe2bc85830bfd09de1e683d104ed11661e683cf266200d422c912f1b0649c431382c705ea21cc3ce884d263e322462b87438d26193222cd33108b230ec01a83dd014216b41e7933317de012421b888d0fca1fbc3f387a30f421d1c11d887323ae0cfc163868b06ae328a312c03510e61e7c3f683f50866330a22cd331006a0f7405085ad2616086499a88730f2e1e7c3ce87730fda21343a19167111a0fd42198e47102a043431491630f2612bc258864d0c9e07ec0a184590d7e149c43f86930c4a05aa3a1c03510e61e7c3f683dd079a0f3c3a18c890c6e22341fa82c517d210946aec011002e45aa3a1c03510e61e7c3f687731c3e4bb41ee930b079a0f3c6ae8d6f021a18dc095888d058a06445fd801100361d0a70fc03510e61e7c3b98e411c3e041c095933983224cda720c79f0ee602842d683cd079e043409581911c820b1499bc011003603fc05c4e418c4e18dc7205335a6160f341e782c7057e18dc2674e4187ba028410c8797102a1e4c25885e30a06311c720533387a203dc14f5331a63e317a996c50508c14ca607092f8a64b01c48a185c8a647317c13d8d4ca5431a642e551a58b56172260cc03118322fba465c34111952fde115923f07e502865fb824b0141467601a802917e539de56c8345165539560868e1f879a0f3c98582c50c6e)) (q (ReplayFast.packedGroup 6 0x20543b188372696338c31b811b05fa0b0c1b581c319d20684058853b074e24da619c5eb0b3e215c6c384c5098630cc04f81e503da152c0e18d0d1be237ac6fe8dc50a0a068448d4d0d805a164464383f5270e10cc72e4c87805a16448be4c33805a16442a6854f04fe36ec6e28dd91ba6373c6e68505270e1f943d19141102a4cb49a585670ade35dc25884ab225e001c26a83111b9247c411d8d2290af34fc6198c8710ae343413f827b1bba35b46ddc5eb1b2f167c6c3c6f10bf134fe6c38e031a1a165c7378e631a7e4e3c31f4cd3a39a4d2a638c59718e130ce7318e6f1b0e380c42b854b0a9e34fc8d387e50fde20543d08c331c7e334c261803d1ca6343426a803525ca388c9c5813899a730cc27884f71a7e469c3f787751b0e380c2a6854b19a61324019815b07d646bc6dd8d9702164c4c6ee819f26f54c4e42b85490a960c04989812901861974563852915a54c4e0858d871c0600cc9894e3f986613c469f91a70fd620dc3f787751b0e380c2a6854b032214d471f8cd3099200cc1f591af1b2e042c989d395025538fe42b854b0986394c2828c471c7d30ce69f91a70fca20548a088570a9630cc2618e53188e38fc28284ad095600242b78460a5cb361c70185972629469e6c38e03271e4dc41f84d3f9b0e380c23992e49867152c6c384c90a9a215c31a84bd002e334c0ac8c33006e056c6dd8e03271e44fc07c807d088e093471191471a7d361e42b8e63098a334c0ac93131865102602985af0811215e6c38e0310ae4dbc71f84731cdd361e2a788570a964eb464391a71c7e16849888d8718654eb69b78e3f08ee39ba42bc70d0a92153438d8e630d5a215a6c3ce6f1cc6361c0ac850519a6130472953ab894e4ea61f684ce9a73479c34e485790ae34e26c3c70d0a92153438d854b1cc61ab46c393a7a32a2efa6c3c5490a9a152c27b8d86a74b111c9b453a380b646e29cfc54d0a9e4e7a9c7d38f084e388a55acab7126a148c55a53a1a71a131a9cfc05b088610729cec47507ed4e6e1fb923f18e14e662a6854b0a9e11ac234801b0b0612f29cbc54b188d4e5616b8d0ca727152c2a7809b0bea11c29c8c63705854e3e2a6854f084a10d420e805b1865215e38685490e36398c3568856a71b15342a59378a717006c00b811b2372365c2bf934b08e2141471f538986d60eda9a6c03526994e1e23c83f6a3ef47dc327525f819e497a9b5c477033a25e24c8d36b0a9a152c4c85385840247942ad49919782148c4c85371806a34329b5c54d0a961484297898aa6cf20943f352e5a6de38fa8f2d1e50c45486690c87dc98b7083439c86bf0a420e749668a410dc122a634585490a9a13f48e9415f990e163c9b58c7b25ca4dc41fa8c870d32316c12987ef0fce1d1c3ad87e50f46321c34b854d0a9e2fb40af91f1115231a20afcbed190e1a5c62585ad009208e42e48071019218240af9188a5cb321c9b5858f25ca21543f6936723154e0e2a6854b0c4e18a463a9381823a12f29bfc4f715854df62a6854b020e04340858c7518aa190425e537b85a604aa9bcc3eb235d4dde177822aa6eb0c441ab48a98fce1d1c3f7875b0fca44fc2d58d45009617244548070a6e731a48f88c4aa6e300d46225367a6de4d9c640536f8a96153c9b6c5e908d14dae2a6854f084a10dc2148bed18d24da602d841ca5cb163c2a6854f25ca31a48f88c4b0b5a172c2128437083a016c5f6536788e611e463753658e7a48129b1c67102861ccc1a683db0fb61ddc40e887502d61374218869ca6bb1b640c6837e950b1cb435f8a84a453019491452a1876247826a0c4330b1e4a82481cd4112054c362c6930ca6ab0d6413a532d810611dc9964e959d2a0b6416d8e929d2b3a541778e9ea2f71d848bd53538b6a107a738c27f1ce1458e2c182748edf458c25888150edd4d46257800708154d1e70d84aaa68b1a44280531d8d9a1452981c5eb0bfd4b4e2f585faa2b70a4494851498b22449a738c2e9033645741164ddf8bd211b26c9c5f508dd363e92d912680ff0f8c089807f0e8135d62d68049047135ce1d982c29a8b16ac218804b0811333e2d69280999316ac21885ca994f126420f4745a2721d12651c5770aea122c20f8c9d802a11b2638c03504592c3601680271d0d21e608a82d1056221e4116457198a215c41688c5d058e4b72497d1cd07ed1e9643c822a8ae3130c63881150c5e31dc2cb803504561e5c3cf88150fda12bc27a83f488b32f640429149006a165c3d284590ae2314461d8c5d268e0b5c085822d0f3e1dcc98e812a8ae32c342b882d105ae329a2b8cb0d0b2e00d44978ca70456042c3cf87730fda04ac1fa8191084a374421a8571181124be5868597006a0f7405083cf04561e7c3b987ed07ea109464e892f0626328c085812b03224d141ab86a91992397c4468571184933262128433086a15c46174ca381420c4c01a859704561e7c3f683f51992328a64ec0350b2e08ac3cf87ed07ea1dcc5868307193a33266618433086a333c12c8bee993b042c0958191033e3964212843526a52c362cb8035193a35d4174822b0f3e1fb41fa8b0d0cca363c38781e303d607046c5855f196f13ec27f899c961b0f3c9b18d731b260d5a497c1e303d624ba22cc597006a078c0f5830d26aa332422c8d751a8a366c115879d109a2c34497c1c1125d) (ReplayFast.packedGroup 6 0x37646e7850514562f045e7828302861dea22dc3e10a96153c3278acd158221a422d879285034e3419c8cd70016215c38a870d0a9215342a58c451a2633f46238cf90f76337c12e85eb011e09d41b58ce91a0e1bcc28286dd14562f045e78281028613c43bdc20702ce1dec3da47bb8a9a153c3dd4cdf8a96311c67c8cdf0bc6086c2c6938d19fa18a41f1879310d2340434892510c8d37962f588389bbb1c3438d86b5238d37360058c8082bf35940af4dc58a9a153c9b4474f807a1c540f6811b1a7e007c047874f06fd36fe3ad87f89b3f13f49bf4d8789aa2efa0afc15f18c535de2628c3e99af30fc0058d6519ad30fe0058c3f1acb15242a78d649adb16848ab44718a96153c04884709acb03fc2504d5f885a10a46fb4d5b85820e026a8c34719e3059c90583d699af057c2628c6299831a643d74cbb822a18bc3e1400ba6de002a56ac43325922b541f94cb18c521932632c01b027130e602490b897cf070c09c4bb3853e091c14d4b9b823604e25bbc43711052dbe21b8cf0915317ac13a47bb8b5a16ac346ccdb23e233ca2efc43323f1028e2a6854f18ca1072005c09f03ca07b400580a3199a32ec0df847719ae215c38685490e36331c35686910f7614264c08523174d12a64b985231705028e00584a9014614242ef847709821c3438d86ad0d1a204e2a4854d22591eee2a58ba08d1b11dc2a58e4b0a0a2e822efc4a90016028c28484770982215c2a6854b0bbe1a34348868f1c9614143dd8207172a15741038339107e1ddc8d547bb8a92152c5ce468d8a92152c7348e570a0a2e742a6854b09de2e522efc5df0d261a446d745df9cd21a646df450990ae39142ef85090d2238d22efc70d0e361ab2284c8571c6a130471785090b9210e42168c1d273e383a2e4c5490a9a2e0c2788b768a1315242a6854b087e383c26a8bbf178a147c5cd45078a9a153c2d685ab1a5e47c470744879026121a26cc56f0ace4d4226bc54d0a9e16b42d584839a5247c46f240a38952002c42b870d0a9a1c6c2a786ad0b9237ac7048df70d22135c69484830a0a028c6f88425085a34346f285810835120e2418df6814716b410c86910b1a0f842828df11a1a2ecc31380a289af38246fb86910b1a0f842a6854b0a9e47c46f285ab085a120c2828df107d646bc6868d7d1766189c10e80a2890715242a6854b274d12062a4854d0a7e152c2a78b6f17062df45bb8483090215542a985090a0e136426b88488b931c6c005870d0d5a12a442b858f005e4e1c3f787a10b92177c3488d0110e60b649d08d8c8bbf354465845dd8a9a153c69b91f11c31172642b85c90b5a16ac6a345c990ae39a4219802f0b1e4e1c3f291411c8a33043f387470fde1d6c89f83dd0e361c343568cb10d2e1a3434c8dbf098e34342c085c907fe17746a188a9049a11422eec4f7228d17265f387a310ae153429f854f1a8e38a410c87930bc617742ef87050f76106c8dc8447008a30e42e48071238608e26a8c58f0ad216b42d58d47098e00bc2a6854b0a9e0fac8d793870fd621343268d5123e2360416c8cf29aa3346c16c8cda9a8f15342a78d4323e238a2658c479005e163c1ee854d0a9632c47228e69270e1f948a08cc1098e0fac8d78d9f043a1e4c5d08bb38a9215342a7845b177613c45d94d0d8a9a152c9c04cc18a9a152c2b78627265a4e0472b4cb1805e163c9c387eb109a324c2634cab82360b0a649c58f0a9a152c08e84bd0c4e160c2bc86470db617e2254c00b10ae38ec73a80830b1a321c64984a91bfa11d41fb87e70e8e397434892c88953215c73a858d0e1a1c6c2608e4f0d5a397434884a9087210b4650cc2d273e3872254cc8707c215242a6854b0a9e326c26a8e1d23e24e7c69d8c2d043201242e5884f0e8212a48ca4c9b8a9a152c2a78bbf176611545cd4c93990e0004002802f004637f461684c1273e393c72e8e1d0c5213542169320990f15342a785ad0b5630ce69d91f11c39246e3788dd8877f1bc4981400b813e215c0f281ed0016333465d81bf08ee020c6198c87123612fc658858f005e4e1c3f287ef0ec602c40d083bf1955246e666809f03ca07b40df8cc10a0a15242a5891b144e06849548cab0de228aa643c08308ee0b1c64d8815192616440168c870f3e1d843f680b107ee06846588cab097e0bec66085bf1941326e16387971926321e2c8802d045930ce0058c33195609fc6494c338b3e1bc4649827b2606326a2dfc50526950efe378881522820efc2df8cc10a0a4cb49a585e319420dac64d45bf8de2167c38a854d03da152c1f591af26060e02005c857098a130c6198d0d0102086c2df8e5d1c9e38ec6fe83e30bc6163c017847507ee1f943f787a9102a321c69f8d91022a18bc257800b0f26135402285a523723872643c35923aa09ec68345bf90ae13142618c331a1a16fc6f5858f005e11e41fb87ef0f4208a467c45bf8bc6321c6f88505265a201c40285bf10364d2c6be8d3f06b2475413d8cee990f178c23b858f005e0fdc3f29141265a33f413d8c869a7f18dc08d82fd0585343638a81ed1aa2356c6af8d651ace163c017850508664e743f287e7228220543a3932d2696159c6a3863702360bf4161837f238e1a2c8eb4c338986131404f885703ca07b42a58c3319de341c67e8cf90b1e00bc23c93870a0a020c3f287ef0fd6)))) (q (q (q (ReplayFast.packedGroup 6 0x326a241cbf90b86056461f44818b864e5c625800b1a764e4c68b8059085a1204694858f00660fd49cb87ef18961d8c23c819d25a209ec66d4481889a11c60ac8bf8849f016421681270e1a15242a681e503da1c6c2a585c31a76093c6979397189606fc0ce896b12de25b42778521095225d432e86ac849f01642168bdd024e15340f281ed1a7611c46a1824f097e312c0df8d33033a13544b54471885a1c3438d85c30c861a443568480849f4e5c697854d0a9634ec22684bf1a6613542828b7083eb350c3488d36814709346d2405980b215342a7868c80b316442a6854b0b861a3c61f80590e860fac8d784c30982141c6a385dd09060b6451540598b861a3c00581f5187e177c2d480270b22085c00183e30f22351c31480591a5a028c3c9879704560bac25885810ad9028e2ed84710b4e383a02cc7911a8e18a41f1868f0b8630fc00581f5007a164410b85df0b52000c38a870d0a9a152c2a791f1188e34bc02c87930bb6178c68b808f04ea028c3cf87ed111a120c2d085ff017e0ecc37940a38bbe16a401385910456093c175850706d61dea02cc5c3001607d42ef85a9004e16443cb87e50456223417284830ad6168402c842501451e4634785c319ad120e2a6854f09051a3e34785dc8ef715342a7877a8d1f177c0ac85a88bbf177c347471f806239c22efc4471b89169e2f188391aad135e018937689630b6417285070ad60c74898421d8f7a08743c982b10bb64d52001c5a50b5a16ac00185a9274634b425885070b4e177a258c5c30b4a16b42d580030b524e8c3dd84b1058e1c7c2b584d705ba351c6e486371bb91c7e9d187c28bbf09342b545a789620b2c3dd40038b4e16ac2d6800302c215aa001c00302b2169a001c5a70872170c00145a78b5616b42ee45078a9a153c3c844d789620b943dd44b18b5616b42ee84d70b5a16ac2ef87430e36170c386871f0d5a351c34885a709621c542a5800b187e07d417f8135272e321c37985070a0a204c4cb853117a1177e2d585ad0e3e351c34885610ad2170c26b8c3f0f7613042ef44d78b5616b438f8d47096205642d48ac110d2135a560c6910ac215a421991fa8e3f12c42d585ad0b861c7c5608d76959b19741e04ac182b216a4434d39f0f870934696477b9b9247c4691471f89ae158451587ba896316b42d587c30e8615ac2e1877b0f7630fc00581f50bba15842b48a2b09ae4e5c28384c51a8e1c7c4348871102a1e841158005096214146434a2b806a10cc99547c38b861dec3dd8c3f0b5a16ac2b585dd0d3215842b484c30982351c2efc4d7006a177a3c8cd8123e2346a3bdc5ab0b5a17740ad856a8e8715342a78d3323e2384a38fc5610ad21d0a347c2491a5916a62a6854f182e47c45fc45a78c8616ac2d6870d0e36170c35692eb0bb915b661f800b03ea0b942b5856d048e34b22b6c03d0a9a153c8f891b91a4600540dd80be8ad715342a78da923e2347a088c2170f861e4c0028ab280b3152c6238c3f0006044466b80590bd6023c139829d0b4d016642b8d470ad6215c6a380590b1a30fc386871b19b634bc6968d1b1a2e085c1f091b905b2178c2c08d0d1a6632ec1ad8d230d5a177417f92ea8ad716342a6854f23e233cc7078d811aae085c1f0862b0bc61e443d0824f049a305a02cc58d0a9a153c2b691f100b233cc7078d811aae305c10b83e10c56178c2b5456d8b1a336c6978d2d1a36345c10b83e100b618ac2f18bf90ad71e443d0824e8007044466b8c3f0016215c2a585a50ada15ac2b085ad0b561eec6a381f5188e141c0018d2d1a3646e4022801500b62fe4013824f0f2e1e7c3ac87ed00e203842d38d1701121d0408a8d3309820fd426b45a7807a1c540f685eb04ea453c0dd837c8007215c2a6854f23e237942d58d8105b2152c62385070ad2159c38a81ed0702355c04482811b920d6c13c826900061ea43cb887685030bfc97941f58a9a153c9b941118016215c2a6854f03ea16b42d5937310ae07d42d68cd70b56351c2d485a70ad215ac2d28567050230fc2a5803d188e141c38f811103761dec69691b906bb005405f41118b22085c17a938d0e2a07b429f837f24e20c745ee8d331a5a345c69191b9011209e4175804500b62fe411380270f2e1e7c3ce874d0f521d64426811102264724133807106ba0324101878d0e0a1a3c326471f807a215c2d685ab1a8e16942c885eb0e3e023c696827523720dac022805b1a462fe4175802704561e7c3ac807101c202ea0facc3f05ea046c66b800b0e2a1c340fa8c8d007a04e40dd86f30bf907d612381f48ef730fc18e933922611c7e18e91310b0620e222dc7a30ea507d661f82f503ea30fc3bd8cd708b61c7a3bdccd7187e002c42b870d0a92153438d854b1b9a4e0c3568c7b0d2238ac896471f82361c5438681ed007a04e40dd837f0de621fc161445b987e046c0f281ed0bd64a4c138827306d6003c5f341f5850230fc17a811b271a335c005871f0e2a07d4386854b053609749c9845b189634cc697803d027206ec69d86f31a46141417586dd1599116e14388570502164461f82f519ae1c3438d845b0d221ab42e5884f0f464dd411b445b850230fc66b800b10ae31ec17a811b271a0ce438a870d007a04e40dd86f308b618a4725445b8b22116c6e986dd1cb9116e71a82170a9215342a5845b05d6) (ReplayFast.packedGroup 6 0x1b041b24d1b869a346a8bec34d069626f28bdc3a3123934a61aa8d289a07340c34d515d89fa1cc42ae5155814e244a8a7d1a10aad450e9008556a26b054419b4dd3a3da156a6dfc04b25ce36fc0384d779ba635da763cead05b23b1a896c1dd0a3135066a08b8109fe2f4a57ac34d06822bd288ec2b32541263e0a0898ea1e308041c992169de314b45d54ee78e7246ca26ec67109b93abe39a855c9cdf17147374853a55e13f44294e95876a1bca6abd0f11aad39c621b84311ff539be27c8e289cc700d41fb4e53822e054a71fc5c514e5186e5a8861b15bd38be27d84fd165538ae2e28a569c531cd48f2855c8f031e040b34e23869a26b2206c5af081938660138bd10862012c3f84e1382a20cd2707d31b0f2d34ce00b807c8fab1f544324a259a6628926a1c1211a85221e0ff83a3110d380e41687d89be300b48bd92fe8f1705d43c5927a9bbb04a40b14dd39d2a3a6c16b8ec883930dac18541ab835607240d6416d8062449a0b4c16d039605a26e7c1d1034d373617785c897932f4c2788bc89b930d2c5aa4da9840a48e265ec731197936960c683809b03012464d4d779d2a3aba3e4c733040a1f226afc20510f70f5c43d869c9aaf3bc47738ee09a8f3bac77b84291dc91d463a887489a870db41614d4189f613f45c34d3989fa28b269bc6730282212269ac731040e13f42ae4d3389fa13dc5104a25945e13c451240b9807a02e23d5c7ab047134be27b922e8fc708343f14c45801e3112696ca07069a27b23e4d2af0f920f5a694c70b0e32198c2ea86ae8c371cbc30d4d1b840a346a691c40109b9347e0b381d10345346e27e87e29a2f046c1604cf38f522202674c11702711f8e39c92570fc5337e8a18070817306ec05c813899b7012468c4cbd89f234e42ae4cbb847a0cd264dc02919351126224805b26a5326e03891ad1105324e8f3855c8c3719cc30d869d10ea217a646c7ed1581321e643839d070a27aa643c9dd072227ea625c08f0175311600a807c88b700a421b80491aea116c0384c2380b6107a43cc62f10f1305e27b8d3498230b9c97a4571810a15c2605c4f326c50ca616c935880c301841944ad784062b5a3bec3950ef9301e1e8915488e300c42384c01805e4e725fcc5ad1a812fd6017938697cf033c932417982f248ea105c20b23612b562cb8ad48f8705343e14bdd873e489a5e8c02722912c3601a8b0c86cf0e5c1b34bc183fe48b2447c6d7111d22361ee888c9103086c440487d842e21f23f1c7390fc52dde2a5913495ab00d41f94ac18b1e2dda2e4c5970b9128ae2c992ce93231a1c93745b18b6216cc391498f8ce60c62244c55b24ea1222457c4b3115b060c28c486980c6107241cc1e703be06fa409c5b9083d017e02f81f68f87090419a47bb8f763e3c1688f788f770ba41698fd88ae315c462f47918c760b0a3bdc20502cd12c627784b08eeb11cc28285bf0a7620d440c474f870a0e2449c474385460bc2347c60701961f7c3ee876b1022218491a80ea8d1b183c2c445df8e7244722eec7290c41172601a939a8b53023c13a45a78e761ab22b6c6650d6512c639892a4814718ac157405983ca07b42a585c3014612fc6b2805918f6392c0058127037e39740ce84b10ad74dbc71a44b18a0a11dc4bd40598b86028c02c85a3098a30fc0ac93111859016602c8d65014615242a681e503da152c25884d5098a06fc26c8507172e149c5de45078a9a152c2968523172913662a4854d0a9625e44c5851f131912c66b280a3097e168c2e18c7500164c440ac8c228147170c0518cd683eb0bdc16040a383ea092405180591abe163c01983f50fde1e843ba812707fe170c22884d9099215342a583eb235e12c46c68d0105ae08aa258c54b0c6a153425e810707d646bc2a4815b02b2301c6008bf505ae04ac0cf84b118160c0455444d99cba056461640a39bee136405181591821028e26c81f51bee056c05144d99bee01646af81f507fe170c0058c3f18c6130c6f884d51bfa1364124845089b315342a58b710a0a4e5c6f544838c6e19b2240c03122ba08aa238c2e30455102e148826e83eb07d469b424f8a92153c24e41f580b2170c216848103ea34a4205824f08e1102e2a6854b0a9e002c61f8c4b09824e5c6998d2f09aa2da45b8845516b907d62408059085a000c386871b0b86163c2838483001630fc6258cdb042e102c69984c30d5a07d42e4440b87be153426a88ad115e0fd43f2913f102a13642058793008a18a43178d431a360bf43a744839a76016421684810a9215342a5848316e22dcc28f8b5c8907141c02c842d0b1e0fd43f78775024e0fb424085490a9a152c26a8d3307d646bc68d84d1090612c627891d1025219945554483821616a2240c059085a0ffc001854d0a96170c2408d2f090634a4228858f09620fac8d78d1b0a0e0fd43f5884d0ad630fc65e8d430c6a34ec25e84730ada163c27b8ad48adb34ec1fa87ef0eea1f9489f840b000e15b42d38c4b0a2206442d4c12b05ae336a2d3c5490a9a07940f6809f033a06fc4c6899109fa19744c7456d9a7615340f281ed01f2312c0df936a8ad7130c6a181f51925141e01a8cda8963120c2e184b11896002c09384c88963016424183ff0b8611442a4854f01f21282241c4811a5e0164386871b0b86113424184c1098a34cc35681f509aa)) (q (ReplayFast.packedGroup 6 0x18fa8f0c5b9091e18624efd1e113bd484e76b92f48c3b484c30e5223a6ea488a953d2a723a13a2674484291d1d4ed621b842b221d302e1028c0aa6eb484c9ba4bc781122f1a9d9c95113ed3f267e4827d1e113c5613f82791e29414e7a68ff304f6414a73fc2791cfd4ec67f784751fe14ebe8fa8ddea75b11e42e453a784f63d6a74ec27d1d394e8e2d091d091bf31c42cb803511bd4e862c9901ca73b0c3c18e830ca7370bfc26853978c56193a9cac6290c9d2d9627e8b64a71f01243f853699ef2055c7f347f1804e1fc411552fd810209ec97e52cf8b2e37c24efc9df12bd25264a4895513da0e4c57b520d840a483290cc7372432489a4efcaff072627d24a4c949073e0e244ef494992260e1c4a4528f87620dfa4a2c34d1289495e27e8a14a42f08141a68af0a41b081c96749e187120e7c4f050f187262be24a8d217123e0e1c4a84f5d84be497a74ac5c50c452bce1a68af29a5316446f84af18e6e0f6a45dc4f7168d214e23a87138b2e18fa334c4ed2341186e1a08af0834b495c8c24111853a17942fd92a7091e125c24c85990b4219a469480ff02060444389870b1d2a180c878871904c2069412d822f0c36081c398920d10a622ec9328ae08c3727d45a78b3512be2c9c05585c51d1e3d642abc42b1eb90696878826106720d3c30d82070e62483459b89f712c2155c45d80ab076206928aec21f04b543c65aa8b51040e38bc3124d5f826a0c3a45dcb3713ee25842ab8b01015643c2312c7352419155e59b852d12c1098627e84ff164d069630d82070aae1cc4420886104c218841508961061a049c0d242618c36081c2ab8731107e21043e58861131e1884570411182220ed42f285fb0cd2373a088c26101fe4da414e85e50bf634a408843e7841a1ce42ae9187251d04462f286030e3208141f3811124ca09c431288bb0fbe210c8ae48bb8e6622ea312c7330c4a188443387e111770d341ed4625974a266c5168a71163202ac1a6825f1e4104461f3834d022109869b4829d06720d541a78111840a179416386030bf6162c953849707ce1ccc1ed87db0fbe1f643ee87cb10ea210c3d888610c4245743998ba515e2266c5168a71117602ac339839f050635043e4898f04c20a146af869b04be16b4315811087cf081430187190c4a0f9a8f0d1e1129e0e1c48e461d8e6e18729c5c65f0d5d4e1e2d68daaa707197c358537f89f6281a9bdc7370c3a4dde9099222a42f0e7c1c489e6a3c30e7c1c489e49be309ec6f84ef1a3d6485c8f049a184f6404a312c7dd10c218949bb87390c423bc44d043e7840a0f9c19c937b24ca1ebc947922317a54dee4a28af3251e0e7c4ec46258fbe1f7442188610c4a4dde5e993758e6e18821f3c3d307b61cdc1f34b0f961e097c531537389fa25ba9b8c4fd25594da614e85e50bf6126495343e793420e7c51943e587ce0f942284125824a133258fc6bf02ea14a4287494586822512579c34115e5254e58f838b0746254a58fc9a507122c7a649c59f090512c639884ef192612c29b1c4ff1aad45be09a81c4a29f1c9c27e916e99e313dc678514383be157a0d6c129035923ae7c9907905ae3f7a0d2c2070aae06948a148e38566453c1be440d80a61032470c8e3069a0d1447048e391d60d0447144898e56122268fc1fb0252347a536c4f114d929ae27e84f714d54d6608e84c6a6ab1044033535186962a52243c547090d3d8623984791ec14cae39983d6a643148c59950dd9e9a437423a90d4a6370e2c4a44bc9979213f427b8bc2a62b16e421153138c6e0b0249dc93b15422c041c78960a5f71cc43998b4e90f71ccc43d40d381a6019a57acaf525f5357e3998d5ea5ff2ca41a68b86932b14b428f8994856b1f0c15a4edba2020b648444ed79db610cc21c8ed69db7436421a8edaa5eb439c86a84371db14bae4c891a090971cd44254dc99b922a82972c2130abd4aa6069814d00cd4a9e2ba92a88033006400a800d0482052403351d38ff610ea5c1c34d1705468695391d287d70fac8d052cf83f6257a678c14319e14b262c78c9a86930d2457352398e661cdc5c35109a21216e422841ad873648e449e81ac8c372d3c59385c50c354aa62bb8618962f05d40b98b16951f14c42948b9c92774aa449d8389151d4aa61cd838512a10236046808b03ed17be2f78272a54b0a8c91e526f812e07da932c2b32542453e0f38332a1e3453c878435d801a0d72928c4371d19074639384fd0a5615620d2c83d03a21e140d2523b90421f7a91cc1ff07360f5a416c5810b0618620bcc54702f21b1c4165235868e030a916d22d12160e244dd522d87360e144875217831209ca900c4b509d547ee0f39150a3f30d5433292c0a3db103c27351e7807a04e28f2c5e50bf1475e0c083af05660df28eac21f04460cc26e7c7130e161bca425c1fb0ab220fc41e87770f0a373c0b3482d905a212a8e8c5e50bf51a36309868ca38f1c2c38c85d70d59470e48f83a3146946e61d4891099e3081467842b7869e08f415b51b3847a0d4c7094cf182520e6c67842b7856e0cc28d8c4eb09ce053c20f43eb87d60f9c27349d9903e27628d7c22307d619042c451ad8bae1ad28d5c2db1fb133ce67987e4a34f402c2159002a3431804276448788aa121a8cac09304e536a65b084ff174d20360bc880d17cd1b060a18da886cb) (ReplayFast.packedGroup 6 0xefe10e8e750b2a320404183e1088200b405b82170a92153c89384a30f2e1e7c6fe87410eb2496c666800b0b3a18fc07083be8c7f01c42129176843b110410e44a3816e165c26792f4888315342a78049009630ca10ecc81043a4dbc71d84751bfa131466681591cb9087664084a31c764e4c6b38081043a37f425f8e4f07c61102251cc8107c2020c10e8dfd0883110492d840a888300b405b82170a92153c3a687490f3e1d7c5e880af01c2215c1dfc44b0945087605b8597099e18fa05bc217016e11046fe83dd006a165c445821d185a246c71d8d6519020efc005808308ea496c4419211009201641258d3a923702dc9c98d6712364d0a10ec54f043a38742a693a4843b087405b8ab300b2014c42b8003111611046fe859719422b545fb87e50fce1e8c3a3823b0b960cfc1298db499434e4c71d84751902023e04791829567113c2a4854f077e320407c84a2877f02dc2cd83be911711046fe8425099e30b46e28e1d0852095c42b44cf884a15342a784370856215ca0f8e1c877f09ec13f8d67077e3762220c0b70b46397498884c5185a0564666440b898a333205bc0b7043b359c13d9424816f39d42ca93931c76509c05b803105de08746408083081637f49208c00881717ac177803124b650842ca821715664e4c71d83e10f7a1d04205888b1a76014c0248ca088170d641b582b11b21087673a80b705de496ca1393931c760f84a108595011e133ca148d9128561ef410e82b10b4a11041ac840b1a7550ae17780310b2a2acaa14c08f05de00c49c98e3b07c250842ca821706d609d413785db0afe0a4469d84410f262aca220c54d0a9e000c2d788571c3a110420d44cf811e02dc09394291b224e342675429816e39d492d942105de00c42ca88a906b21e9415840b7a84e02dc42b859925a502de66685c30016320404781bb01fe02daa13cdd904fe50966b28c80a84716642fc491b84f2246a92dc10d0216496aa10c62b0c52496e6c8938d1c9d1eae2d093068acf165c21a863e8ac30204133c5670ac615843d582668acf449c70787970ace1ea41334cc98b222f4492d8cc89c1f383c8935187a572461c5784e91830608440e04e819d023a4416c8e7ca43b080490e541f8b6a106a0c3c18b030d507636883e90a352b761a6834515b9506e27f94198b8a3982a0bc59f0bed5056368858908ca146aa06c5430a8a0d345a246d58a8a25e2319c6330c6a22b20d6c3470359186e30d8b4e87d30fa42cf940c830f061c00f451d831a1472368c6d10daa16229cac5950dba0bac9ca54138b262fd270dce1b080d47362c991cca82311740ce8805106e14d2a07c5e70bd21452a06c5e90b11502e017845d0ffe0fcaa04c5470a8602242f18462a80f1cfc9f05169a2d2118a9a2c5450a824d1205fc03d017d5016048803d0175500e04880baa6cf4d9c1fa540185de4c5a9b3d3670a0111762a3854308b90ab631582d9055947361fa91cd27ff18a42a1854509554fde40d93f6a7fb386c9fb53fb904e1fda698c5470a8a34c222ec08308b94fe60ce8534a7ef150c2a2810d095920ce22e914110654fd608e801ea7e744fc97352818096101a05fc1bb017d05de3d4808704d205dc3a051a7804601c25b7c5ad0fca2dbc3d192809dcf08347735155879e19f43914d938136364a7c6c06527e5017602e82449eef3ddc17782d91f19416e82d906108623ad27ebc0a922a93cd678782d91e6939c67eb8e71234d4fce2e0841e9faf3ab475284291d4d3dde7bb82db1fad4b6e2ca92da8c7b18f431c8722a7e316841fe53ef8c6618c439153ed8d9e0e029f5c3a107b136be096813301ad36b66d78dad03ed069639c820d0349465e33c86770b111db639b882f0eda465a9f4c3db03aa1f6c3bb927c95af08241a08abf15ad4f9e55f8166a7cb19ec96145a98bd616a20d4c20903511a7633884f70d394f8633d86ac835306a407544dd828613dc26e527d840649f2905d20b15e117362e693e0a337466c0d152b98e6a4ae29f1c46709254f862e9919ea30b0d348c253df841e06fa9eec6530b4d4f6e83e90cd05b23f9a3f4c7e90a7521b62c9886d0c5647da9ecc5bd0e454f5e067828ea7ab16c42ec53d3a3b20a6a9e8c20924454f3e10483d88f6f082439b868f07b10a3e30486210f6e0a3a74ac72f1d294f361518318a797181c9114d238ce213cc69153c98c0e2212544c57515114d064dd93411399497e32e85a68f73497c93188110f71016602c8856910b1cdc44283d4a70b085c0248d2b9a56089297dc7352709442e88c843122154a3e39a872b16ad018608f8060a51b1b3c94752018cfe480291bc72f25f50ade34082b6a36719f48d9498f868a263a306c60d246d28ae0148a2a9c271a1c709510987664a321f2c3e52211204e335830e891f123c40953c7860e1bc4185511197022dec291897097432e845d550fda1fa3d9423a9110974313f45d245098a122e829e2c9ef13c224529e1d0d517ee3fca9e0c40f13214efe7fb8f5104f6415a9dec16b1f93482c1e94fbb83ce146241ac5330fd320d43f445138132144c0c74bf78b2e00d45fb4f039e0609f47dd4f239f9209e413f8f22a7634ec47835301806a4c0205fc091017d4eee0ff93748c3b187457853b989e22cc245dc8bb16a147a639a91e90c414dd69ba8af0a76f0acc8f552f588ea))) (q (q (ReplayFast.packedGroup 6 0x374405f8e591c624d8423982768bef0f449498d610b02362c31582d9006a165c43b879d109a33ec72c45c9879a4bca2e3c27b0b9211e472c4581879a0f3c2e38e650b020b1c17792711985160698585c707da0f341e7858124e213322c0d30b1c8e171c732862907da021401a85970e1e1c742fb8d8305ea0be42c086b11ba209fc98092db084a4b8466c45f7a6164ea42e3c3ed010a165c1e683cf0c8634fc31b8cc3057e390417d871f1ba115c626188791c8d14fe17782d9198649c46c542a3854641e2267c54d24cd12be31d82c4894702ac4e5444982a21a1c11e833688831394211440b891610fc6ef800f27e1100e2cb8bf4839b043438f82e90aca1dba076c03927e9039e07381cd01d90f8e39787db25621f721dfc3c902821e321b4c1e706f90d9e1c4922702e60da21b0c1d501d109be024858f086e3462049c26f012649ba1afc65f0d650ca633e86b4860713ec2ae42bd8e6a471495c42af869a48d20b4c169055b081455f42ab8b22089a154c5e908dd0a9e56d833d152d0a962e785d50b110a062b88c408477394c0fb421d8b1e4e820aac02d045a1e6c056410f8b0e15f42fb40cd8afe15dc2ec40a38cfa0cca027c7450471001e67583cf0502013c00393311bc200b40878cad014635e499382ef054a26e2051c0a1079e0b5c05180cd1371043e6759331005a378402780070502028410c83cd079e49c46bc80a3019a227c4dc82a70596368c12a82531bfe30340248745199d033610c82a9054608c444e8d2a81470f3c1e889a7054626a2027c2ad2661001e163828119d62f7c05083c3079e0f441558d79057a26a44e8800718be116497681271a9a0d6c1af82891b820c140dd8e05121a165431581ff044e068c3cb87830f7a1dfc08782ae800f0b1c675802d044a0aac6bc87970f46013c003810b195a087415e82ab1af20a04050835b1b820bfc11d85ad1bfe095c6068da302c237ca027c7970f7a33ac0168de1079e0af44e8889f07a226a41558d79058e0a04050821917be0f0c15793850e82028c2b285690d8618b460680cd009e381412982571b4637fc97b8d4d06b605546e08305195905563cc874706be0a2c40f85c702aa1cdc42442bd855635e4163828119d62f7c05083c307a20aa41898da3057a370417f8301195a116470280311bc221f43cb830306520f8444d8de7192a35341aa835f06c20a2c14488a7040a1ccc69b432999d602849c2825318190c0e050821907a2228c4d682310e810af6140835b04390aae163828119d6028410c83cd079e0f4498480851bda00b41f182ab195a0bd417c8d8305fa368c6e086270b0638141388595044a35343cb879d109a0af4181916713590c0e1c583430c910af616383cf13a20e2c40f864885570f3c1e693091bda0f8c6758085005a378416380a1021a4e1460682531b4627641e783cd261237b41f18ceb0142021401682c71bc204349c28c0d054a094c12b89d105021c3c38e86af05f6197c6e0838b13b50a961e783cd261237b41f18ceb014202140168de1021a4e14606821907a208943cb8741046226b412983411b450a0667580a104320f341e783d105560a0465684590062378415689ab114208c415282c7044a1e5c3a0810b021a35e49848dec854b0a0422c82ad195a33ac1e689bb05ae35ba140c2ab19d6028410c83cd079e0f4415e89ab114208c41408de1005a0c0c93889bb1af20a9416587411b461e5c12a8ae9224d0c0e15583cd057a27741a082ab01420f441e682bd135608c41408de1043233ac01688a1058e08943cb8741028a27740938da304aa0d541818dff13d2381410287330d224f9a140c3cd05560af40508ceb0e2e1c3c62f80851af20c4c6d182811b820b444dd83031c0a37e437986dd13d50a061e68280857b02841e68367055a370462f8085037635e41db831305fe368a155c3cd079e273c156808508b20aac6bc42ad99d6027c97b932285570ab41e783cd139e0d9c6e08ceb01420af41638305055638143df832922720004013823b181a16b412b8dfe857b0f3c1e689cf06ce37046758a7705960b646d1935b1c090ab61e783cd139e0d9c6e08ceb057a35e408a810b055a37b46568da305fe29dc16c84c31c090af608383cd079e4c2415e82f91bda043465642ad99d600141e683cf02160b2c6568a77060a38142ca87a505590d9e6758279043b4bdc6a6421b891611220c9c3cd079e0bd415e40b78b5a0c4c2e5884f0f461ef411d8007055d014610d80810e81000e6838d650005013668684c68007000c616854b0a9e08746fe804d1c7611a42bb9310809b000c616821d1bfa01342c892d710ad01366408083000630b410e8dfd273e387401680b7042e449c02883bf009a39d2028d2d700150136a1080b7005a449c3ce884d0f3e1dcc3cb88150f52020c1ef821717c6152429f854f24b60bbc3a6871f0256193c96d805300a201346ec81fb03261dfc3c781db10761f443e6914f255e0ca46c88367271a47247278d67095e0dac2018b12877f1e7c9cf8e1d07be102c92d874d00a601641288d3a843b320401680b70b2e449c3cf87ed18024dbc71d4003990200b405b821d1cea1654a1083bf1c76449c3cf87ed000637f426783f4800702dc01691270f2e085c2a5854f08d24e6423585db0aee393c00783e307fa1e4c225800310ad) (ReplayFast.packedGroup 6 0x165c10e44718b2211c26a6c67727b934ee39c928e9a6f0ec49db41938236064a06bc57b131e035a695c2011ba5347601692fc99e30d3467841ad840a06b268cc4311b7d341e0fd914e99ff03749aa47c986821f2267dc4550f7133ae33d925e907f13f469a834502ce20fa670c527101933360708ccc99b30b6431592da999b0a1c14f42a3870a0cec1514cc38446087c1a987ac995b19743594ca1a7da0eda64ac135037d320625e84ca8d1f082439b868e98ef08245784c5f84124f2a620c38b279d263e2be85870bf51bd6303820d24451b8629486e08dcf14b492446e58e521b7a308c61105351a6e10881be8ce71b9c37a86e482cf19cc0a087770f9621d40b3898f0d36049c95a45cd8af6197438885cd0b4d2e165c2896f0a522de2619c5ad0b22172a616c7190e161ab2612c39d1305303629785de8dc714bc37141cd83360732600c20507a51a3e3478af097c70814905877a97c31cd49634bdf886242b25b7cecf08523b4a589c42b086e42f2570c865248d222639d92e4905f1cec9c54765905e1d944444abf886e419a35dc73f2359156639585588ae71af435d8572956742bc7a14a838e221bca251d1031eb211dc87c43c782ea149c1cf84a282f30f1c397817893d73d242398f4a93d3081457841798c0e05e24edcf151e051d2e2c6874b10a1074610381d0890f05d424349cb893a12944e2c0d5092526ee2eb86b28c1b1cb40d44401880218324d5c47521c526a67f6904f04f63d1a0d3c1ff02ea069a370c6bf0e5a1b824d3d0951e6e11d4845492f814a272a48dc1ed0e4516fe01a859708e624bc2df47ad8cfa0cc2158c11506b60ac43d691c8919f45043f28c00914f165c60048a385ba31c2450c59726991d763ae91412659227687e889d21ee11dc7ab489fa0fa0b648664561805a158244ec47308f23d7a1b4c2b306620cbc388836891372dbc560488b8e221c1c35848838e764e0a43ec5051a39161630486248af715ec2c285fa832b18248f4417b832a05ea43cce851cfe39f243bcf351ed921c630386249093079c0ef81c090574a8436782fd0de5207e06f914481470acc05147d185d63f620e4c1c9061d1efe2cf85fa8f7b1ef4175817a8f7b1ef47bd82d51ee11ef616982ed1fb91e9623a90e08f3713ec4df478f89fe13f4555478d8916377a3c5c5bd0d0e34823c1c1730a5a0e4c055921c8eff16f433d8d208ee711e423a8e368ee317942f387228c93165c324476f9f6a3de416c8f8e8e9b13442c084c88e931bb426847458cfa4b0a38fc73b0d691b7692b8a108d8b15dc670462d8c5a0d0419e8aa08d870b8c2b8464f8ca6196c2c44649806a384231fd0150d26405a31ac14b09d518b6541834715c117de2de867b084517d634890388b93020c05745c79fd61a447f645818c6a0fa22b8c597265d143e29691e883a720ac0e9850e816f18ac16780b68a7f1a1c89a4481a68e4b9a18ac5c1048e45d412242779fae233a131c48b1f1908ce04d85f504e508c6025842f09aa386c256422788fe35120cac2d905d60bbc7c5417b82f60b5c174908682f73ebc1688f9082ef2bc43ee8861021b1cdc923410986824dd205fc5290f15014e67f81091ba2014c96e8e65021a02fc0298177138102fe72c8e65021a165497b8d6100a6028410c83cd0e1e078c1e7855f017e05dc4e389bb113a26e428f82630466271411392790f2e49646c541779cca04342ca81091ba205dc2b88cc3099612049858e0a817f014c0f1870f0abe02fc00385a10e2e07ac1e88a3f0a3e28f48c8851a82ef04246e88053079a4cea086c053079a0f3c29f410983c607ac1c1810919860704086819f1cb104360868053079a24c44998387269104360848cc305d233fa084c3cd00a60f3c9388d8b0212399416a83830e2e1c3c0f181eb1cb21bcc36e8a93154a0d6c1c48d61127e4bb40e14109817e13140034053858e014c6c5930b1c8e39640848dd1021a330c17e8cff1cca4e542ca88710f4209dc113410d99fe014c6c5930b1c8e39640848dd1033e0434163803102561dc43ce8277259504260298d8b26160bec17c84ca80a7014c67f40b18106068423b80b080a717dc0298dd104ee0b1c050821917c207c41e681f30786078c0f583cf07a20d6c45089dd1356273c144828b062a0c5c18982311b5a094c12a8355184a397c4f48027040a21cc399879707b61f6c3ef87d70eee076c3ca8167010e05dc0ca81090d8a05ea13bc2790bed014e67f81e303d607c40f9805305fe36b41828e650b2a0b1c13b8571a5ee358405f8007014209ec63b81bb1ada02f421280e101ee4e3c61242778e3a1c3c35883cf13b1014e05f800700a60f7c1f08e15081638c2029d31f18ee33fc97b8d6104f6020405f80070b42330c0858031058e028410c9385184a00ec13b83011cca21f43cb874100a6385422183fc84ef0a840f881f303c607ac1e78dad061619944ec40bf87da02fc13b857118ee116418285c88ae309dc05f86f10ae20b1c9784571a5ee35842e38cfe84ef374413b8cff0b02362c6e880bf006a165c1f683d118ee11649498d6106b609e42b842779cb233fc2c08d8b05a209fc9d640bf99fe399413b80be8bef4bdc6b042778b2e39942c08d8b05b200d497b8d6104f608b43cf87ed17ea396205fccff0b02362c16c80350b2e0fb463b84590bee)) (q (ReplayFast.packedGroup 6 0x146a26bc59509ad158e28285630aca4cb489d84aa98df180427445c9805a1722634d3fb0a012b0e33d91b089df13bc06144f98c760b021dec3b9192a0ef2279d16d0dee4de2277c4ef09f213cc56140f181e207da631c76f05de0b5c84d4c559e0a3fa40ce8f72987f14bc290896c983b06240c2801e95471394551446f813211ba576c341069a2bb25f6c4fb03492f761c383e69747381469a417b82f637fc7ba436b86d645b25c6c5971cc5035e06b829a96fb163416c87f09647164c8ff487d88e621f2568c1ff068e377215ac34f05692aae236846b0be21462554c1f71b8221ba507c67b0d69017e02f8a0f02c205647b94a0f9d42056c749405fa6d23aa2001c00300bd26660018de68b73000c2dc486f800633a23b8c0030ee108ee001823a8127000c04944af800612ba3c8c0030f2121b600193d4811b000c046463d800618f242bc00327dd0176001805c8fd3000c8aa45b1800616c231dc0030c751dd600192968e83000c6da472380062b4202bc00300ad16ee00185ba8e37000c8db47158006456208bc003022d1c36001872283ef000c0fb46e39dda3b7c23c8e8a8c5f0ed43358d5e8b7f36fc35845af800606bc67444d5933213522b5c02d00563dca0aac19b04fe0552277caab09de2aa22a7c5af0f2515363cc87472349152e2788b228a9313bc061453b86224ba2283c01b04e9136600691ba896309b41bf400b80722e6a001c00b000512a6117825a88af0cf456f4403807204e2158c4a916f9093e2ca82d9272d083616d886c83cb1b8c4ba41a3885215c20ccd3610b2e48fc73140598c5e01620afc59310de398a02cc279056101369908956804b0abc59c834b152d002e026819100b2066409380250a92152c0af8a11173a2e940ba860703f62cd45ee839f0fbe1e240d1820d0015057e0268191004a152c283852304022e7c50784f11d5e211c3f08bdd166501362fe86db03ca06640128135009a093c0af84c31a0237dc72580350b2e0fdc3f588370a7614142b5415f804a06640f28135009a093c09686db0e2a1c342a5854f0de64db499c838303760ecc0af8d0d0586100c67e8ce319de1dd467c440388060b6472b8e090b7e3912201cc551b1236146be84030a0a1fa2127c12d0e2a1c3426286f31cd2340499c83830766057c16182d91b1901360cc8133004a15242a6871b1a7a497c32e9339226e0132106c5c326f507b60a192c683cb00944bf80250a9225f439a84d900b213c4103855d108221840868956833300940f281ed1aca06fc42b819912fe1c543a0870d00b2181c12786f307060094106922312ad0836012820d12ad093e01285070e82190c335865d049e2604103834b096106660f681e51aca06fc02c854b004a215c2918b9f0c0e115c0cf819924462cca42bc1ed03ca35940df845700b200942a48ba512fa181c0cf819924462cd23a0c0250a92152c26a8ba9173a14a44be44d587c2260c290897a88af17f461f80250a9215342a7849d0896331c268865d1a790f86291852f1745093e01285490a962ad20afc5490a9e2ae455b8ab10dea2a5a02cc0250a92152c2a78b8d171e148c4bb402580b24dbc63780250896093a02cc5490a9e1274239847700b23594631404d809a134202cc44b004b4dbc60e847702be4dbc60e8477004a15242a7849d087e35946344025a6de307423b85490a9e009424e844d1aca2fb2012d36f183a11dc42b84d500b2335c01282190862012c1f085490a9e128407080710ea644fc6a284570e8235949be44d5a6de307423b88570e1a152438d854f1bd630fc26086ad0942038463d8d13004e34646b284d518e9344e2a6854b1a2633f434885051b0d37ae9b78c1d08ee056463dcd6518f5307660e8c6f9bd611e46b28c6e983b15242a7849d089a307471a8d6518de05640054c1f801a307a283c50709b11f3640887cc93b714ac2ef475d93b6408478c827b1f791b8e98d89548cff1ca41d586e2835b1cb429880a70359198e2958ee68caf198c32b85888163178c3ae80b085e70b1416082f326b9052e33f814b09d1394e34884332316393e3f587e7109a1d1c89e4e478c124dea720c3550ad938ee29592489c6f3c147a382d91e5938c61778f889c3b19ec3584e1b999e38461888e108d8313dc36048878a52221a70ac4b309d1384697485ca80bf018c02f4e0b814e4632702c8470fc246126ffcff905b63f5206ec0dd003d37f61cf92489bf312cc8fd9284910f05d48e08e03110d19fe27389910cfe0b026f9c5a1232137b6069801e9bcf0d3c674450f8402143a6f0c55f03be4a126ecc52b23d1374e101806f23be3a522dcc5b927b1193e125829a8af715ec32740ed8af603b2152c57b054937462bd941c9b8b15eca0a46d18af61b420c3c57b030d36be2bd8dae957715ec55d4dc18af6481a6dfc57b232d00662bd8018856b15ec15a468d8af61a32333c57b0ccd03462bd80d09b6b15ec8c046158af618526d6c57b22c1368e2bd919e829315ec0a446018af6180200fc57b003d16262bd85889b3f0e448bf4d919b3e030a6c5c223043e0d443d64d83840a4ef21f8c02f07e1246e0f5891a9af31a2c9b84d6f84120f6a620c72d18811b861d186e08f7b0e0c3de4303840e0c0a18ac0650629359e23a940a9ac308348c34cf18e6633c2051c351014511062de8440843b) (ReplayFast.packedGroup 6 0xf3c33e8770a27317f439d90010d5940d68578f3aa06340c481a84771e3544de37d8aae941328244f651358e761bca32bc3cf0cad44562e388df216a1a4485b4fb39eca066c7d951078222479287bc37121ed42ee38887070d59403e50a89ef1746284257bc3a315ed38a67148b34a003167c3768ffd8ee217ea787c2190b111b0639986c09e1704447224d399a7228ca73bce771e16400423b8f089e1711cc23a8f0e9cef3c2c7fe8479201d270e4e384f1138528ae21b8a2a82ab0ba40aa41ed89e207b2360c34d0d8102c613e80b082130814084456184f61582498c931245927ee73b89fa92630e6449843e18a5a0f82327c6170c9d42ce1d5920e83eb18dc0fa4d51889a35f2220c063088116ee03c8075131e007a10cc22f0b75013e10c804e82131824084492f840a3542415c39f125d07361d8882a806300c40e64e858a5a4bea1a4c2e905d63e8219fcb3b0a5e255a19dc33f06760d220d1cfe9216642ec0d190ce95e72bcc742445788ae0d041a38a80a1ff0d1c96f4d5b824207da4a7c01b0312356a3a7c94f0e9e2a7c1c78afe8e9f1d3c1cd8a8c929f257c3a7894e927b24f40d547bb8f763ea47f982d7210943f627a8b46a1f313d44c650f789ea2e5a877c60109d53bbe88a9013220e38647774b0b87122c2a4b2c52b0a5a2592871c0070ee611621b8c4fb06e142268be923513f10406517834d13e903c608080f0970b27b48448b84899f133c3865077939a41dc4de5055990e4d024fdd055237227ea833d06713e942f650181a513d942b618583b10589278644e8a1513de24544f08df688d702642354abb816602d400f4a21829e2aea500ca21140142ae19c81a4a1531ce4181508992260e6c4df507985663bc283bc3a3121535e60d28a2e944335e427a8a20a0cf45ec518505b87162792504ca090746244a82ac39d0736248a6bcc4fb1401338e50883e713dd280650184f11401328665083c0987f35e49bf92ac8b7702842dd4549938e15244e14b8593da1f8c50141b3836633a25bfcce30771290650684f114211b7e39686df14824a6a4bacb85187e25d42918b7e98eb07ac63a505384f63aca7e7cf0f04fa3f3a794c27f04f23ca2827d0a51fce09fc7a0493f83ce02740a449339cee24cc1d0893e9a974bdc6a55041872624ca81fc387073e252a6d0cda11a9209e46724931870e0e7c49850399e723f7c13d903e9ff70dfc0c284f906f53d3e82a8f4f04f63fd2140c28108b13f661e78149003e07dc09083369e4f414c7ec8f2704f23c327ecc27d04fe3f327ebd0a51e8209f48244d4b99ce317413d8d4a9f1f0c3494e82c49f131cac8da4d838282360a58dc59f26b62c6a7bccdad0d592c6e58d8e629ecf149c2918b60934341cc4d08f649ebf410479d827b1fc13a4e1e681f69d13165c6c04373882a007a1b8c4f116b909c606184fd156d024e04983cf06e60dc47494093879e09c404985f31d113d565b08b6712ce14bc7a5cb6124922c827a2c1510d0e0acc19b4e7787320e941d3896496371bac2f385fe94e72f345dd8b1b101a29ca583cb5f14b62d84590921f160d2b9e73b8341069a2b9a130c26116a12b6e59081a516c1101656d84049cf7137c2644e699cf639a279ac5990bf53c665358a729e2b350c0fb4f038122124a776c59925c22a2437786eb10d93b4e38c870b0d611b4e36986d705493b3e38e81f109d93b2e097801e9d6f0bfc1ab4e4b9c96024a334c71d03e219a40294da58ee217e255dc0b315750dce2f983728db31b646d246c58b3e1b142fc4381830a07dc08f83809d2707dc744c3270e190dce1b98270811b33a4046818e8d0316ec02e46578d021c321a8c3510cae1aba16dcfed1fa60b6c7b945579d263a2421b8556905f19f41a8882e8fd31cec3f44e939eaa3d642188e868297071c0a5445788ae2a7a267c4cf0d061622631d1012162422487f80b720651dbe3b78c632356405a745ce8b1ff610b48014e8b8866109c8054e8595be0d145a84e7f84d6007a15dc2bb07021b5c2c44e7ba39e39ec0ad8e8c9ceb3d6c3498f589cd3473c7414aed9e821a447a24adb95da0d1456d4e65876e0f0437784f927d91a0634286810b11061e0c3851a8be317c438647318e5e1cc45c04e638d421a9c3864e5fa02a3ffc21490069cbb3aa480a84371ffd3966344870c9caf17ac2c44e4f86e2025c4544e4b86e207da2a5c54b164d391637586ef0e190cfe56c833f165537ae0b08dea9547018c5514e359d96428c21a90a49c1325841c98b009bef37dc70490ef0d2a439a704c6930d3243a2524c341149104ae8fb812a957f416c7048abf1d6d3826214842b1d7938162ff86c90b11230605580a9118137fe7b392511ead37de85590a90d22429205bc6930b1a02da6f5c1571f5118ee11780a10c760cac3b885889bcf08bc05081f7029201726eed06320e211cc83b4db583d207840e04d8d8e221c1c3574d0d9b1a34344aa4d8d87420e7c4ba4d898d0e1dc26c3c03f1895361685582ef1f2535f62d093049acb1bb442b4d5f89261282689c5a10bf528ae3488e4f145534361d58b2c9a0301242d6932499fb0b9c7fc4a5f949e0d3452f4cf9811a02ea677c5bb048933a607d80ef03ed338e1078181037d2b363328acc8f1f1e3c0614cd7802e12f2663c09d003d3256368851498f74c241854c758e2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c621f89909d3f263c21f8e9f09412eae8858ef291f323e459c8bab18be2e424a9c43f1abd07964a981e49a6706dc0d88056965b0044699421d965a0874802858d2005269e016925485d70bac16889a695530f3c0a88aa8a1d3250c4ab897f0212249a78cd36301852ea626390d30979254e27f89529677192459d4b2592aa149c5924a6d9752149c5e74a6b9e3229ac53650df818613f446e50d788e63a1a436c6e90dda21b2869d35909a120fe103883ea0c7435c23a90de93571cbc31047a593561a447a887a521b12ac65588ab911b6317c54b49ab9356436a830d0630d224182132c35b04c942d63488ee499e719241fa900d19e63f326b0c58515412bde55c88db152e358455b451190fe2a242cf83e923ca124a07dd1e701f614424b2d22922be345219fc965067d2a6e0f68a9a951b147c296896c89231244228491b8c0e29821cbcd0d08a10de618f832106f2246c0fb41e583ca2a3457b8359072e0792841cb2917120e8c4b84f31892a3cc280bc4fb21f13dae89781c709913cbe9d88f2f1ed611d44d582d921053a7e06c8492957b177c27e8abc81bb405c38640d981b20372686c77123c21c3216acd0d05aa3f6c5158e9e845b2c342ca822d25b2093a842c51f149707b45a24a3f834a2b3c7aa8a3e92773c1c3248f488e9f24ec3a781a50c4a182451b8a4b071e2492541c7091505420624f92e50939419e9d7936ca07f12bc1758e70a06f182444249ab93563d4a80bc2190c3140461378fee8c0302743004561809215827f9c08101c205527f8c691270d331e25084110922122c6634d0d9a1a3c4a2fac5f5206d28e651c8aad152a042453d4fc79b461bca7b5cfef21020b6486d4a81953e2a0451f8109159d0de60fb837909e531c61f189e8965b08742ca859122092c7673b8b0d18e208b42c884a2961748ec26e4a8d96162cb21c8c47708f2434a1c2ca8d07220e741c28b1c95232a445784a8d951a2a7a7aac60926e93c0e8818f6b08ea444a766d18309413a4e86083370a2707148ed8caa8247048c2894e4b814e039a6ffcefd08ea3e9a6a3cff1178e3f1a686c4752021327635091548fa3327468682d50fa1343684d82d1202d3276874908505b23fca5efc7110e321c74267446f8bd211ba5b7ce9305812d9e2dc858896272d9c7aa4a9981860d3454c434b946e0d2c52b4b0f836a33e2283c9c106962852257cd47276a43d4218910486ef17cc1bb8507095d2b6681f90f112ad23b6476906691ab2354053891c91db23b45a983ab12bd23b61d0839f133d00ce01980291d310cee19d80c314f60d0c54a47238e4645fa2f6d1951c9509de13b88ec883b0f3496285ec8837106c20e857f193928266ff8a091d1e10cc7434a09886a10e47ac48c19a1a28223a5cb0f16262dba13bc8c104ed0cf696f90ff067a2b62314c6290e952e0e1a0890c946328c45a98387163923364fa834113a9232e46588cc96570abc595496381163c0a4a2cb83164d25064a28941068a258a595d35116552c3e85a8bdf1d9924fe0f7893e812b02540fb4af9a1fa0d2c1a38b5094a329441f38b0e94a3294412f8af8a36f069402649f393e226b45f389f288d747749ae846aa1fb030c1a68a9e8a97152c27d90fca36b2ce427e8b34a15b42b418745118a22479a31ac2c5261218d28d8c4370c913f8629185de9aa741ec7f082d9216d13361848d53061d12d625a84cca18b43e44b750a3a1621c4c7f34b59a1461c4c7ef495392a62d62861d0c30d2243128d6c4b309be17b28d5c2c302f5467e56580bc9f1b1cf42fe48699f1a21a28cbc64921450f961f291969dbb10e476e51978ca21142551caa30925463630b881f01be4f4a434ce13083621a42de8334a30f4b4c8e8829a991b35d422d87a7015232328c1c6172301401e7548431200d460606f829aa2ff493c2c44b6596ca2d828bed3090995194638685b90d1117be2f78450822f09f47e240fb81de03ec08b418f86ea063a325c6510aca192a765c1371d952bb65768f46a1ef0fec00f4f31a3e2114276dc40f094117be24b8422852b0a542f74e858c123a12548ca910fb90af61d092488473009c61980490b5a213c42a87a30eb208e415e807086ff04841bf4d859b0a3f7a279cd5b058509867178260846713cc119935c86e33b6c1b844f989f2071c08d84ca95a72bc41ed923717a52a36546838b15a52d668be8b03072e2d6276dc42521ed0eee96283ba984b06944fb4b6796ce2c841d18966969b45fc7f7439195fe0e445a94b439db63ffa59dcf3105b23d6a55ecb4314ae2d344068b0292531824303892887530ea454b893507462af23dec31f06da07da0bdc7bd02f50ea66128b3b0752255a612c39b1849437686e93c2a2ff414468e8f48a2fb254c4b146578dda1ba432b42bb9c2a46820c2c185057545ee1118dc0a2cf1c7438786ac9c1315d48fe482d858620b43c84d5b823e356a4a8c9511c124eca745d0010bf90c8e10f83231551397e7458e5e86531cfc19450af8cfa1ab2357c71d0e1e1aba81ac18327bd2ace8578ab3206a11cc79e51618b3e1dc437485f8a2b3164492e9126a2ab1dc42f845ed8bda11a28a7c37115b53a4e090811f1d260afa1ddc8ad077517c632e94168bdb17b42f84d8f986616446c7514587560e7c552437186e22d8208ec11d0805049608d8124a277) (ReplayFast.packedGroup 6 0x11aa00ec01d03090e9e1d38c8688271a0c20949e18e7e283a327c72d27d50d1606f864e8443088472b41678d66278207ec34502cd023607e808c86a319f41a84d61843e379a31dc2230c7516be0ee85ae93330f3c4cc4cff8b3e374236fc3b120f10e761ce86de99f30d046c142eb99f23d4a14ac29505d521be4378f4899f3416413d8ff898cb030c27e89c6984b1a6434a8f6f04fe4072524ca4914ad2c763038a6891bb23747e78f4e8c03079c0f78600833f237c0d0819f1df52c1674e8ea2953730945164947935a06944d8438d874a24c41c68946953332ec547c1ef2531282e1239183053d27be0078c64874f0e641c683a71609240e54e812d826604b400f437f85820dfc15f48df9f26429c0ce8f3891a323441d2839b13e9234648e839912bd1f4657c8a8f10e22a62248cad92789045e81c827f022d09ae293891c813709fc791827908e63c92005c5fd0016263c8c991530b32026c87a84a08137111401cc81f053d002e04d85fd0072307c24a936d131e454c135873d1cfe002c1638425053e0a1c2488253048e02f439e86f30d9e1f443918ad921ba21bc7f7902f21b2436c5868ff090df15c47838ea31f7a32347fb4723843a39dc44e8b0d045615c439147d1817a1f444f793c51426234462f8a0a8fa339dc58e889d11be1c8e3cb8799094640c43d187471aea42d46194491853e1cf4184811b0de6494c38880db03be32ea04dc5fd26ca00e6135800b013600e21b0c58d1ca5026e0208d13274604bc2f48e9e80731284135800b007201d4223809a842b17ac77892248137263c04d8eca807300e439184a104d6002c2288491081e104499c8215131e0a7c1e8823b06c2460c04b8eca86c3263c12384cd03123b2a01cc4a104d6002c4c78cff069e0d841848039088e046c04d801e8e4709ac09a800a81370a7c124881f0c2e026c8c0437793a206944ea4361869e358218ad2a31f1d09ae2fe826b22a6263c26885a121e909ae18a826b00160d3c18685a10bf617a496991d1001617f44a981e9251a45f2191ce55017a2b1416243158942002c186826b069e454c2fe9339053e0954129824707a2460c30b8451081e1a243a482eb86ee1c3216ac29f048e3b32135c30f001501e639e86f2801733e4135800b017a454c99c85fd131e01e439e92530de643d460f84951cfe077c54190d3098e1b3c2cc936d097a32ac16a835708920a7a16ac0c3066637dc571893115662a5a03cc00b19f209ac0618127241a331c91b807906720d5c57b8faf1b220b5203cc00b0186331c13580bd084a01e45718af7209e437c0548aed08960a4a16ac36115362a7a03cc26b053e08f41e78215267217f42378a8325a617ac198859900f1002e67c826b22a64ce42fe898f05aa1cf437990f5183e39fc26390d30d9e1664005811d097a32ac228835708920c5429f42d599f209ac005825304d633e400583570bfa0a7c12382d50b4201048c38b9b150649fa16ac26b19f2002c1238255053e0d5c1e78215017a17f436d845109424f042489183091621bc2f5800f11520c8c3e889031a7a28940548f2f05d60b547844323863e0c8a005d3390bfa447c655811b1a2e002c6b0859925a61c8c8ee870903ce32ec14f4fafa782128273fc5a11f8d368616082bf0242477267cccf909a1358612d8d5f847a0a7a391d2d323a2454c99c898f058618ec39181e91ac133e62d085fb0bd247448a985fd131e43d414f84a101be254a625c931150e41044de4c1f8e7a47ba4e0c0a5138122fe05488be85273cec2b88f0480f3263c12d807500f20a7c1498d5b1cfe13ca237cecd053d0c8e1e786cf06ea4a240fb409588de0254154426b8bfa09ac7d781b5007a395492994031b9e3a7c1358faf007a312ca0193390bfa0c8c0da803d24a602ec0458dcf183e263c6638fed1552131c1ab8ae31b4233e42708d5e9fdb22ac72a84bd098d0c8e1358faf007a4ce42fe8c4b158a32ac88f81b5007a395405d808b1b9e307c1ab83cf0646035c14f4faf8bfa4d941358e5509a216846f9803f23a23a7a794c5a109a1331e7d780c291bb3ca47a7426b8bfa4d9414f81c50bfa4ce44c78cc706ae091c89590c11b9e2a0c14d83371956046c13584a119fe04cc00f4361834a0f6c46e87db0fbe02a43bb876b06c21dea7d7c9c7174626f2663c29f038a4ce42fe912b2182373c5418cbb1a2e2b8c884911f15ee331c14d918723b216845594cc7825a04cc4c78249049608fc1488dc1003e2a742f485fb0b42331a6c2c23d1c2535868c3829e95ef09c457b4ab99572030a67ecff505ca43b251fca3f146e358454f42ed85da0d267d7834919fa3dd21a4c2e105be3dea176cd8506923fb41768f7297bf1c245ef499d933a149c5e65103a51a0b1267fc0750482053467f4fdfa32e3f7a87fd129214d265e296851f132d3ebe17182dd05ca3eba663c98f198e114287ec24b23e6091287cd11507dd4346198832f219f1c248a150c588a2125421150c3a18642fa80bd0d121921a448674ac98496384a55cc34d06952a3e1a68aa094db2a3c53644138826139a51dca7d152e28ec0848ab8953b05fc04e4a7f879e0c843b84937956a147c2968936947b2b2454e8a7f021228f27ecd017218a13c44b5495392a61292443c4a7110d019e927914b03ba07a40c4832100ce3f6287ac73d1f8d)) (q (ReplayFast.packedGroup 6 0x17a450d81e71c2a483432689c713a6289c51b8abd14e6281c5a08aff02f22d2a51bc937249246d2513d20d144e43a449b91b527764914291860714cd271e4d089c70726289e0ff8929244625724e3d1b7126d1936906864d201e48dc4e3855c943707dc1fd8600940f4f24911860914d127f68a993390bfa3c2c34481110dd61bbc24e883113e7344c2f489c5180e132a4f6ce710bf9279619c834f01f927564ea820716a2171459349d593aa17145938585149d275652b858516a120fe9f08a00905b24741f389108fab2dfc1e04487890e2f844fa44878e6e24ba21dc5c51d2a1f5421d43d589fe27f21e4c39f16690dde1bb84fd13f20f542ef4377943627544d8891d144e181c06783c90282121a07ec377133a48dc41f80fd040a27d207ec99d246e20fc07e89f50fb62b4a15cc31f1ab620b415c8f14832b2a042ef8a37040e06522aec80d07ce157493a89f293a72e8429e83931579271e80784fd101b26c450d8a2704d620344f2499d9af227e24cac49b194d1f2650389d30f9227b24acc67b0b4d25368e189f68f3726f44e3879b0349149e1ea899c8727360c4ca852685330a641c9894d070e25621c9c393073e2bea498c52d04d50e3e498838d071e312a0ffc52d03fd212e77393b88fc71f8c026884b12ae04a454b4e8f892e11448a984228c73137c2de86390d113a365168a331a3627da425c7e312ae212c59b4cdf99be172a4d7c913140a26bc92289ec9ce31cf49724e598b721082727c43508663ab26f3c53f257e108a251cf031ec2128a4f8c6e90dda19421c4c6ef0711278e59483e7170111b604c846c871308bc050877101b90a664f889170712278a06ec6ef0dd6391414c80dc9bbb1cd469549fb931e368c89a437592de0f9c4aa4097812e0dd48b184f2926727ec4994daf80ba096a679d291194130b675a91c91dbd13be6ab869709dd24ce4999076957f312c81f89488aaf39c455f827b0aad27767a589671ece2d7a1c7c9dd071e2442137c87904de3d22398ceb304de4142158cb0705622a3439888f8980f137c6864bab9d4a10e4801422d85b208b25c7c6d917512b3e07a81f6956b1c443839160871b0e346254697956a1a5a363d22904b50d9e36383668beb16342fa4ab5985a36bc2178cf28d2f2eac34b8c0720291a5e34b82d91d8610c48464aa19542177c567426b944e09ac5084937966a2e949e48b8e88cf24dc2338ab4831f025c0c74daf9d8e3bda679d00b221e0b648484c2d885a10e434b8ec105b23baa603c2d921312bde80c911b05b24272558d08f20120b648864aa9a12e445c16c9012932f17141f149038b4217ec8e8915327e217a4006928691f325bc59383c716f114f629e8ba4905316843e3c5fd22a63f1a3d3c5fd26724b4c88147238b424b4a34bd007087210b4753464d93f2248450a86e7145d143e304850e8beb1a443234561943627d49e48a2c8a4f149c5e5453d97a62d3c5168bcb133648dc1e344679206149c56341ff8a4e2d2c5da81ff27950f562a889970a110dae2a8804d0a5a2572188c4b30da23962119d379046645b2178c01b096e43ba0a5c991029508de23388aa846b094c00141b79e3609ec8114003a5f2095412384510bfa000c2cf86ed0dd219642dc8221053e461c8c18de6800717f412a8451048e263c14f80030e7630b46a688630b9a4f848d4829b261e44d472792151751000e2fe84c709a20a7c1e8828704aa11441238ef10672263c00593390dde2ac41ab8235115606c40998daf036e2ea40018aa8846b0c44268800b0c9a02e41c1933921a6131c093821d0db6114421283b702721bdc0108ba909a614fc343840f05420dac72284a10c06154411b823505e223e42fa906107aa1a448018f590ac23b8a1ead0fb1eb63b94802808304f6012413342f19dc2417c7ff8f570ac240ca11ad18b0fca1fac3d18827046a14f41788500846b0f54389869704f640a411a8ebc8d2f3a3c11a8f1e87ab3f047568235809208d2178c53d06c21a5c17887c70f8a21843ed862107aa2cda29ed18b0fd620dc3f287a319e61c8c3d3853d105209ec05290271d123aea414cf1d1aea3a323d3cf6504f641ca391cfbf1aea3aa211bc21d113a39dc39184a3206216b411b87a70f4620a43cb8501224e418434893a68e470fd432487eb104e140439186911ec23c0a391cddd04f63db42398f628c9b0e0c21280b90e461932558c3d10bd2122c987878d235a301c00a93148c9b2bdc24a8ab08ad3462c5fb87eb0fce21343a38569203a4b547ed45698b9615a42d6864d1f8524ce8a289329deb1bbc99c91d10bf64b4c25e85e911563aac1db4ef18bfa19ac1aa939b00152c3e1d08aae955702f401e8b0e8a2f2aac28b4b678ee22d9a766c1b102713b161d58f888a9326f42a487e3138d3aae36c832122f11f3652a8aff15be2d1c5a092a50f9a498a74ed115018539fe0ce89409caf3aac77a82d91d89394e7798ec305b23aa26ffcf691e660b647864bb18a8215142a38bb09bcf12844cfc1e124a524e610c8244920724dc49c44d5a256240a1f0c3e109aa25f44cf85251325374627888ba99fb1cfc35a42e1a1fe33f417082dd2035362e30084e89b0726544cd495d92be147c4ae4c87a1923d0423c90b094db37fc7d143519b160d422d7c1eb0b5d11ae94a82ec87c30f845364185a29a) (ReplayFast.packedGroup 6 0x9ce15c921284df01049f841898bd64894139818900b908e643c8b0504fe414a0ccd37312e505ee1ea8a1482f327bc679401d809a05e400e85fd00c742ec89a401d809a05e42fe86ef27c20ce40cc8127009a0d540bc838301f617f4377915306a60074107829d036203d40fb813b24421bac1d9805d0eea05ec1378239244a4ce468b80630aae44e43378a39229e0a642a5820507a61f6c3e582eb206e2b949e68b0885d7293452292a514b90a666ff8aa908f22d0a137c20f036207dc24b845108820e5a11cc79b107e0a620bdc13b244a4ce468b85fd0d16049c07084c11a26010491093e116ee17a49f88063084a125c0bd817d047209bc17583150a3e154c2aa8a4b07ae1f5c8d1831d176e2c547ae8a6e863b4f24442860914cd0bae18e82eb16322ee45e58a7104be33ea18ecb4b0f9a11545a042eb840a281a137cdff155211dc835827b201908e649b823910964ee42aa83d30fba21841378b11173e487c532426f910a04343048a60847306947298a51166e3f34813823920e905f60be8a3b1502147c51e417b81c205ec2b0826f05320bac18ac87715ee2ac472b802309e23462175c5530a3e421450c93c914510a662438a9a84df270c0a9417b9482338a0bcc5d50d461aac7fe401d809a0d540cc89ef06a617f499c9153076e1bbc68b93e1003a0a749488b8e803b344c02085a10bd6007409c40fb837603ea0a9ca3f027f081c1028a9e809b09540264099931e04b2026c099267217f407f835705320134107824715063a4a026c199013204141ab80f51332010410e8021048e27bc14e9291053227b499c85fd01fe049c19c80e11b9e2a0c0a9831f06f213cc392835926ba025418a875d11ba013473b84a301360e44137404d91ba119c10e850902f2109409f88d10732013209fd3bf05d61a4409f417991ba119c070849d02f211fc1fb87e5228205ec46883991c5e46da0bdc75d02f64efc137827b1a8d0c56070900f1cee128c89387970f520c542128649206230e46164315987e2e1454d85c51339054e07083370a7e47ac09d81530eba0e349df873104de09ec8088ea282a74834512874f02a50a6604c835713da066499c85fd01fe049c19c83830dde1bac07a829d020a0a640d883b303ee32ac09d8151064e391468693a3254e123424b921525d6054c44e84ef160d0a660cc809906ae041414e80f5048e4ce44f783b713324a443de86d9008214fc5d4413fa41a04fa0a9ce8d090e152209fc7e3027d036e386832519dd02660cc813503320bfc14c85fd05ea03fc14e8215048e1d7408291eb13da04bc4c7813701a20d3c16380e11506237418a821d07020c7406d82b1092e11441bb878d01324db400a81f71bf2054a1bbc8dd094639dc2d68b0d01361e946d542b1a34237e4158431d9dae282479184790921036e56c80da862b0bfc17a85fd042a47ac1a7833909824fc46898381281e125c4e98a2705e7277c27e87ae857312444a887af0b8a128a14cc19905fe17f44f6829d241a0d3c19c8a83053227948078497144a34e46fc8376853330fc4f2428d92a20a6443889de836f06dc77f8fb2836f3ea47a6819d21c9066612a8066832b1bfc65e41698c12488a09fc0e112fa2cd45d288b914c60f4c09487370c121f6c3ef87d702d224bc3bb87892346075409f813d1a3e0a3403880510ea505ee810873120ad03f679380fc81b72d3406d875d19b63a8a06dc0db17ee06dc68e938f1d69036e5fb81b7271e3a1a031c06302a5024e239819880cf134406d8093131e27b419c83ed0b42344c9d1933925a6179c2f4817b06fe0d4c18e8a7f063e0a7439280f501fe04140e284f30dee05e421f83fb00cd05e624e89c507fe05e461f82610f1e23741cc82b882f3483451f819511ba05e49df88d107320daa0cacb85128e2a6c4ce8609087505ee2d092d301b6024c4f6817b032a0d4c12380ff198e14fc6c88f26832b454c2fe85a113f60d5a0bec1951541036e04985fd01ea04140be834f061a356c06d87490de505f62fe811101260c341a7898f13da168499c92d3048e03d414e80ff020a0c546ad82c50f4e0bcc0f3818902fa10fc06990f682fb12740be890287030d5479389e482fb344c2f4849d138a0ffc90685e70b424b4c1f68355069e0ce44f9872502fa30fc13088dd07b61f7443082b9073e43a41c985270702187a15cd3bf05720e4c29383818b8a2a3447c42b98a1227742e28ba082fb48341aa834f0672279446e8179277e05f41c9852707c6187c578885f23a62c920bed0e9236e0f220bcc1790726149c4ea85c5034a23e20bccadb236e14242e2853c8127041407a8247053a27b42fe9339131e1bbc3758179069e193424b92a705723914049853f064e07dc4a78381076e060c0be926c870314fc1c08eab24d9253e2fe8497254e391419381f70dde024c1a785a1087e00644a783fb1b81253e2fe86eb076e0e0477a84ca8c9b17f4377849d1062344c6c4890282f317f44c7810501ea091c07f829d13da05e41ab864d092e4a9c722867b09a24ce42fe86eb0b4210fc969894f27be060c0be8c80929f0fec4a7464d8bfa1bbc1ab849d0c9a20c24a7c3b716de32841c0894f03ce37b2326d3e1120505e62fe898f22a64ce408280f501fe0a741c189ed06720d541da83b11e1619bc34489fd09a2125c9128d13087e))) (q (q (ReplayFast.packedGroup 6 0x45d407a810303ee053412d85ef245246842778b2b07dd0c66107857502060ade14e8dae854716842cf8599079e001c8b392f715c60d5c1e483f684eb03fc0b5426d8e321e2c249416b8b4205ac11a8314836f434c2dd416b8b3e166435985a10af217f49b284a50942002c37586ef02d6096c22892f9053e08fc2078177847a0f920b5c5fd0b3e16643599365094a002c1d984a100560924085d18d053d035e14f8e5501ad04260e281b70005021e12d801d053d00ae22384a48007000c48e8207010e248c395891f02d622f4084892102ee0d4c0158eaf04da211c11e87e112224f3c6208383021624ca015c109124205dc1a9802b1226000c48e808709e226ec48c89110cca466449992ab249105de084892112222e0c0bb426d80062474103891f1d5e2104430808712461cac8df890882ef244401589130bae021c4918003123a24543318e41126505ae48f80871246000c48e8207122a3764304829d1211051e1ff84e68057051c015890a828f000c48e808712461cac18188470fc24a6c488402b8006247404389230e56247c18188470fc224444f483390006247404389230e560c0c42387e109f6224c488882d00562e0c1c1838b124219f4487812b86d2238c36b82430e0e044e369835082170da4487410992220d34001891d09fa0692043c003123a021c27e84f109f6248448c89130bae33aa043c9110006247404381a481cf18ac085812a810f0c9c449834d17060d1c49087e91216013e36486cb054a20ba015c9110006461448e40039222021c0158919009e190c0358921040a000c48486650cba242c49192cd0fba2184899891e818b050c27a927c810f00ac48c804f0c8601ac49083470cca242a035c20509ee19c41a6933e809f000c484802b1232050c027891309ea01ac45e8203019201bc043892101d61d9c3bb87fb103a49f40b28339024e1acc96085c30cde10f49d584da810f00ac48c8c0b122101ae0018909005624640a1806d124201ac691880f080101b639f92e480d7126448b404f893622f403585d7009e2482035c0031212247c02789210e7e42bc48681091221013e001891f121200ac48c8895112224441a6872f0ce213dc30480c904060f2c0a18545242e4a2c3ed87df0fae1ddc40e81db0f2a05ac95b80870a16044c1b1806b00da1d42001c911009e000c2b0891e80070314027829d117a244401589191126248439f85d701ce0d4c1aa890d1216094c48f89e90fb61f2c91e82a1028e4a94356890f00060e0c24a8c5f122d000e4478dbf0b42000a0a3c04f12420314488891f13d21f5c39b802b1232039c1a9890d0cea0f141e88545064e398c35c87950c0e1932073c04f1242175c39f802b12321aec4dd8329239619dc33c8665121a244410283d11126242c5668dad0cba248c073814704da243a073c90b121a0c9c1bf8ffb0546243a062c04f12220ce41a68b83124219f435d404f853a24441e883271126013c19c834d068e2e0c490890b047a19f439f82b70f5a1c3454c82b30be609d41528c4504b5013e0158919122613d414e88bd1222050c93e87770fb631dc48f402b923e183c490802b1226126c45e8495122e181c101867b12221aec19c9374805700ac45e891f0932245c2128911040a05dc19c8b8310d22642015c06f123e244439b802b121218240648765035208bc19c8e13170500ae48f89110e6e183c490820300de225414391b3121a2e0c0a081a907b64dd406280c70fb61f7c37f86050eee1f2c3b5831902c60c6c073810b0056013a307c91f1222183c4898561892a245c30386a30ac1183e27f891f0b8a24441a68c708aab080c03784ff0e660d349f481a8864f247c19389210c4a244c2e28603122208141a6861c864f155448e870b25ca183c7698339064e170c48f8603117a080c30e89108c1f0c9c2e1891f0aaa247438586030cca197448589230e52188c9728867117a24443f083471add0c9e48f8555123a1894489870b0e32184c3078327122d184e3558613122e247c2aa891d0c4a244c3858719064f1ad419c92e5064d1aae385871911263de2351c2030d55189648f86a30c4a180c24d88bd04062444355c34d26e91a8e49085d7123e2484312849b117a080c38c8cfd0672180c9ba89108c9b125448b46258aaa24722b0c49b1179155648f82070c0615542b0892109f6244c8e3865d1246376448a4561840e180c3124555974624422a9c5e90f7d152622293528a7b42dc66c907a890f081c1028b3488770f5c4fb43f7800e315c67292cf1a910f8e2ca8597216d0f5e1a089d687ab42c44508fe68793315c23c8db087032cf45298afd168a33844ad437986820d1c53e4377a1622fdc7f34359896637842af871122590d3e0169126842b4be410a43378b8a1eba10ac25504290c9e488868f117908561298e5104290c7e20b84ec85d710d4175431d817a0c562fe82f5a6ca1292175c4271dd1085610a823505d6128468985e9087e00e2175c215057308d468985fd0e7a17ac9d182990abd08562528215093e0ae42fe873d2746344c2f4877124a6132c0f0890309be124a15cc4d1042b085409a80bc842b0d5410a82ff0016129210ac2ff042a17f49298dcf053307845d9421586aa0bfc17a82c70bfa0854143824726ca307c39e800b04de364c37986cf04e6252413b886f1275) (ReplayFast.packedGroup 6 0x2467ee80350b220fcc3f387470fca1e8c0db902b0b5a226c6678e1120fd022e7ee808b1e6e09ec391903c81173f7407f803f1b0e02f405d903d0122022c13c908703724e8c2fe925312a501567ee85911b364d3c5e882ab22920d3c0b6908b1d920b1c0108f371f22113402a916a81cb16a405e91090bf9038e025842b234d01fe5e88797227e009c10b804b1c3233246a292e701ca038c397867109ee050c570882103b601fc26d41c38b222f44218854c836f06dc123907f02c2426a0dbc2491d91015e0ce909e80ab136402a800d0b5e06d402b41a383463bdc77284331de5068e0d18435086e44620d1d105087244020bfcab9068e0d2a0bbc51f09fa49aa00fc01f04820b120b9c5450a862e52091c23f053d047614f829704b502660e1817f013104268a992e081bb263c51090c0812b1c6439090011b9d01ee0f78aa280e7042406e807b04a6091c04a85a1046a085419c8073017a167c2cc858b0aea049c26c89ef0bfa1b6c252849f0e7a494c8c190d303f2097445481390d9e008437983832712047409183570892108434b8f1882471a2ca0384210d2e397c2578e1f0c95047613b811d05061ed43d987890ed61f7460089552336239a08ec9bf16763a046ff8f111e1228ac78940dd80f60a7c06e807b093e048c08e807300f602f430b85fd02e6167c2cc86b315c60fbc39e83d10b42157c0ee84d121a613e4201825b05224fb4732846b189638d481c8e9c82e7048c06e807b00e616842cc857d0aea08f46c2825b165a3484201874d103d048e2fe807b023a0a7c97c80dd00e602f42cf873d093e157c30b81dd024609246229183115207340e44123858e167c2cc86b30b4215e42ba825b047a0a4494684cd1c8a1a2409184c709be155c4ec874a824709dc5738292823b037403d84a48213167c79440ed9e4e042206ec07b053e05dc2fe859900f6125403980bd0b42048c06e845100ea167c2d085990d661cf400583830abe15dc234845100d2131c0f081dd084a15f42bc84d11752049c08e80ed13220b1c1d8809d04ba05cc559889d0946250447089d90d322c5c15841738d66101414981730346255c4bf897718be230a0d1c0a511d2239447a836711ed05ce35982a3142903760bb84950aee17f439e859f0b321acc03d855f03c6002c2d0844704b63cc490d80dc824705dc2fe873d0b3e1664359807b0abe078c0ee800b092a15dc2ba9151242a377c00a8123088e108c12d84df01b9048e0bb84950bfa1cf42cf85990d6601ec2af81dd242a45346ef81e303c2077c00580730b4215e42ba84d11c2a049c4f782f90246391494c86888247167c2cc86b300f605dc00585fd076216842288069092a453439e855f03c6077c1c1842500e602f42bb87190c060ccc06e82c70d66162c09181a31282238457a89d9056248c40b98b0283470b1c14981a3036e1f0423c8568836f0a4c2b8802d1ebe14f2091c6b3036e048c2b882bb1ebe445215dc94113b210140558e74836f0fbc31f857118c505de2cf85990d6601ec2d08579012a17f4250800b0c2e037c37586ef02ee114415d93e3036d0aee40f8d93056b09248c1417789420f440158411081e05dc12d42b183fa02943c342a38d66276487c4275a3e2096a119c27b2099048e2e386990d2a407204ac29f00f701cc2d0859f0b3215dc2ba807b020608cc35980ff01ea041414e825b045e028404a849b092e114487e85fd23e21b7c0a8868722be48940fb8f0b024605bc9ce812702ce46640c48003201e34e440689311566128c39a8273998234aa0c4c1670d6623740798df7184a2acc24841679e4e059a04ac1050bfa494c03d85fd0b32040c119825b045e028414e810501fe167c35980730b4215dc24e80950312328c68a92290dbe1a1c7858272812b04442cc825b045e028414e859f0d6615d413a82b71a2a2b9c0f389c507de0aec04a42758b3e166435985770dbe48944a489af04ea468434382b11e16237213ad20d07de278c1ba8a5f248a161459341898b32096c11780a10b3e1acc2d085751aae30fc97581890aad08ce11985fc849b280411dc37101563f6211bc9f5166a02ac4af42338206167c00e870f0e2e1bcc2cf807b0b424e6a0c0c01d01e30f3c8b3835680f7038403985a10b3e16642bc857501fe03d408281030546134426384d913de01ec14e825b048a4a4407883c1076e1bac37780611752301c4c84061831a1b6403081f681e301cc2d0859f09a227bc08180ff020a01ec14e929109b2038415180f50b3215e42ba81311266494c54180f11bf24d742f78421157d03c62cf85990d66168415480f102fa23741708c6482fb119c468836b02d70e6c1cc800282631acc26884d9098e37dc06182e1223e13cc119935d02962654079c5270a1101ee07080ff00f503c61f7889d004901ce03985fc80f7167c151807782060072039c5a10b3e13449b2827502d6083c2cf85990afa15e403981e703d605fc0c08183020606c454185a7009a0a7403b8513223e0ccc571817c80ef04c415a84cc80e74d9413a816b041e03842d0859f0b3215f42bc81c307660ed43778cab05460c6403990af009a01ec03b824d01e212740a4853f046e2ea2039c3570b4e19ec00e807301e608ea18cc16b01c209d410781c3076a0a8c1d9857919564d942d0859f0b321acc10785750632)) (q (ReplayFast.packedGroup 6 0x1aca0ffc19d1fb107e601b80f7280507262458c22838717f4252936504ed021e04384d082fb17f499c8e551ae602f2043c08704ae05f474d41b7897237120bec17d1f69021e0438d511d35021e7dc808702c23ed2043c0871f4102e607f80b8810f091c043418f8096009c89390b91992070c10187970e5e305c9f940879ef63dfc2c8818f004e16b40248e0f050e170c0348cd5010d063e7bf818f036e3c0413d8f870bd6344c7d88437191a333474441b78b8601a40c5418f8b8601a40c58f0104f63e1c3918fb708f23ec20c5c5fd01fe4d5c05c9365094a08d412d4189859601520c2c48b19e905f612a81611f4105be0f9872109250306001826b126203020a7d1750c76384a09ccd3d02ee2af209bc597086a30e2098c7290e6e0eb208cc59f10d903f61d380fd154a27341c38a9281fb1b6c82a839507422a1a069c29104b5025e6d484fb16c9018e08c8ecc803f007c0c28096803f007c08193330039007e99c80d3131e040c187825b023604dc03181cd031a062c00f4063826203fc5418139092e4db48b7849b01a6018c8a9898f0206038403984c70f8e4b4c6d1843f053a1c940a788e301fa23740b3ca251ddd03f607981f901fa430c57684771a79053e0a788dd1e4e03cc1798df6827306dc2734131892e4db407f916f0936034c03193331506263c0819379096e07240c7807302de079c3e384ed0e4a105421f84d1024e007409b8c1d053a06240b38003201e20344988ab304e6128a04bc49b01a6018c999933922a603fc08181cd03ba07a409084f316de144c04b86f702724de4878801d053a04c40be82e111ba331a09cd15f0996040c09c84d907f63a3a0c2c5e9092e11b49b69067030a12ec8b241f995e625042918adc839b07240c380d301fe01cc99c85fb0bd248545d483fb020601cc2fd85e925a6263c8a99333020a03d40fb893f003a0ada0e4c1872666034c541898f01fe125c6fc807326da4b4c0e483fb0c020bc406884ed013a0dca0e4c103098e114427081c8836f10fc2634187a2a6040c06981870dde1bac07f829d020a03d403992d30bf617a404e825b036e0fec6b041c9820a2b3a0dcced505b23afa0c3c33909360e0c07f80d3020601cc2fd92d30b0e17a400e8497242a0f4438e81f3079a014c8b38181013a0ed417f883107f610fc1f58bc914d634f481b8dd10701053e906900f144a0a342ae40e3a0723f7a069c1b90e121c1c387873b0e7a4ce48c9859925a603fc081898f084a111422584d1009a0384125810501ea038c0a781e7066a13b40698ae3175204dc0c3414f89a2146c04e81f71752053c7098ecb15c506e608180ff0bae4ce48c981f9009a3cd43b8859923a2092c14e8587092e1f1c2f392d322a6126c2e180e1084a11142258831098e049c08280f501c606e4455851b0dee0c440c583b725523b2a0dcc4c707062ea470984e315c607dc1da816f0399038e559900f03723d7c1f881c90fde3a847f1875b01c50736906840515e62bd44a081cd1bb907e663a844508963b3c5d441cd87260734494937b12b907360ff83928393228413d83e31d62360480f41b99d063c5c7828e891e7506de14e822f01420864081839723e63a3c34390fc82db065c3c0415b8c560b64348815e81cb0bb4061408b9b8230741db407f898e45dc265407d8bce381202dc52f1d89011e7e5804700b6091c8124047a08a011c7c2815b20d5011e822804720ba040c75c807f20d5011e023906500fa10ac072407d81ca011c832804b01fe3c942cb80e100fa326a023c047088e3ae4835805b204a05841239044808f022c02d90250b8201944ca859701c205b45b18b610e6a040c75c8c9b008e0a741478a5a82db03fc03e8f248117039402d9025086e092c837407d88f241b202dc1031d72022c75c8027009203840b6805b00e21d4c89f87a300fa41740db844b087e41bc8328d750f72351203ec0270092038403887550f321d4c3d19361058e095414e906f00fa14ec66741b784de3e140ac906a80b7109402d906f0b361aa42ec85b520ca10bc835416d9ab20072072c1031d7101fe26290710d2a3f2c172815700fe16547c2879d098221346589068812310d42b8408ba08a0584835407f8b2a009c6de407d8b5a164401380490b96215414f875901c201c202dc43920d5015e02d844300f9015602a879f0ec21d643cb81b720563f74048808b0b4235449698ec9207a009c024807f01c203fc0388f37084a020413780ad00ae3e4203fcd511d921684969903d228202e479b807f093e11fc0729093081642545e38477213d03960db902b227e1024217909a80ff022c7ee8d9d1b3210fc2259093214201fc0e140b9a6ae17f401f8d6d1be639549d193651d3d02460db80b901223cda05cd08b00aa1e7c3f68fdd0b2e2fd484f405580aa42847ee80e51e6e00b40b6934f044a422c225826f1f220b8c05c416d80aa42847ee80e51e6e166413d92d3207903960db80908173095483f409181fe4d5c2fe80e526ca11ba02ac1b71fba170c02a808b21164d84163816d1e6e06e405c8ec904b603fc048909f08e6425467a80e5141502e607f8253058e3f7483f911f08e202e47c8416d80aa022c845816d037310cc84d416d80aa022c8458fdd213e11e49b082c7006a06dc815859107e61f9c3a380911d92094c83f8bf92135) (ReplayFast.packedGroup 6 0x4d9425040ad858e500c62380112672154c9ae91aa80673a6456087ef0f4200cc43982c70fce1d1c3f287a3086e163c2d68e1a803b001c00e40a18bd201cc2fd409b931e19f4095409380822e6a029c2dd05920b7c7b84051868e04a449e8c00807f39dc46e809b062227aa01dc203241649f2003c093015a00fc0288007014208bc0f883cd0e1e078c0f583cf0e3a014c2af866923424804275863504b612fc260830b00761e3c07b93df076e11aa049c03f015a4b8a01fc03f000e01442d1915701fa024c01f800703c613140f581bf0e3a07c425f84eb01fa094c38781e30abe014c0288bef03fe30a207ec03f000e014426281f10e1e078c38e84bf1a4a157c275805323420d5432e80ad00a20f340f181eb077203f46ea81c11bb610e44ba40b7855a1dea01fc03f00a24fc4003403f807e1c3c0f1855e807f001c020803f015a01440f181eb00a6459c0df80b701e332dc0cc40b7800e00fc02980ad22ce1c740f881e3008201448d084eb096607ac0df80b7187e01440558096816f02b463e8c8919061a4407940ad83d602b497c80b727be04c4078805103e21c3c0f1871d00a6157c275824c8263001c2ce80510e1e078c38e84bf0abe095435885d90b6a19a2078c0ad01e202dc61d40f1815a095c5f4825502ae315a05bc0070b3a01448bb40ada406001a042c59100e309ec1a74051800e02e402880710e3a001c22581eb079e497c1ab866b039a4be2028c051079a078c0f583bc80e3001c225844d06a10146003844b089a0284117825b000e02e4029843f0896113421281e303d601440388085037a0ce4003871d087e07c42768053079a0f446f985fd25f205bc63a849b13be197409c4085800e113422580a1045e096c03880f1061a085400f85fc80e3001c4c7870f098a20a2028c339000e376c6738d4b1812371c03885911992049c262805080e3306405085ad229245643cb913f09ee451c6598c1280a31a446878c35031e3892003c08504a602dc056808500e201440038bf317de07c40f183d105264d6c5fd8c3504f6373423c8c28816f02b404f808500e201440f881e307a20d2c12982ff17e62ff414992f126b62fec36d8c3504f608b2056c08500e24c7c049c25317d102160c9836280e3001c0148051012602841e78071010a0a045ec8459263e320c6448c51086e0b6405b938718ae1a2c75b407181262ba40508049000e00a40348051045e0f3c056843725f2038418280710d161d6c3f7825b06ae0b1c17f83010fe2323c5918d0e815b342499480ad1be235fa056c4791cd5014604980a1045e04c4034825b01264bdc09880a10092001c0148ae907ba1c840f983c3067209940ae814517ca376c6b48d0901020d3c13387970f3e0a240288761176603840aa8137015a07ec09e816c828b4bdc132815d012604c40508049000e00a457483dd0e4207cc1e1843723622f6c6738cdd01022ecc070807108b60c1468087530eae0a2414587a300a21d7c4d58ccf028a02b443281fb032e076a132c093026202840248007010a0a045ec931f19063224628843726522df2098d2f704fa04c4601819382064be2098c09325ee09f4189800701420f341e183cf04a646746048bf317ae2fec13c91490f2e1e743d487d3064e4c7c0c98be917fa0204168835b04ca273c134828b062e17844f3813110b50c9e5f98c0925ee2fec0498ae908b22fbc7f992f8862730bc1298db684fb4ca4049827d02ba0c4c193436381260d4625480a0864f0f3c465431386720284117810304b509f619c83cf05021abc042830915c5057604f815d04f90c1602480290b1e16b421b8cde85034c7c1404093860a024c98f80a1079a0f3c1938281191231740428c5105b2095462b8309062629e453b838713710c9e12a8327000e024c12b8c09180609fc451879f0fda165c5fa8c28864f0954003931f0126057402981610792159a0aec27f1a95024e12a8257000e4c7c1938093060a165c01a91270f2e1ea41a583830b8602840f881e3079e0f442cc829325f246441a88be918a2313462b8c6b062610ec440815d1c8e27421a8c0e10b2e00d4893879f0ec21dcc6f885c9008d0c1612b830486970f341e782f924e10c165f9825519ca05840294093864e4c7c003825725f203840498bf30b32464473b834b1a1e1bc418292f08697028402485930696326a049c257263e4be40708255000e07c40f183d10b320a4c8c883510502322462b8c7d18d60b940494351814209ec3b98bfb1d120d2e21a8052864f07c40f183d104aa095c22c834b064e09ec1498c9717f6055c6a4434b84ae2fcc12a8ce502ae323a193c459000e07c40f183d10b2e0d3c3cf87610b320a4c97c80e12322438c6f885c91ab10c7e2d886b486330be46a143118722418a179c3df0a9d0bc62ee872923790b8661f867b1401052605981af029233a2027c04f0fd10b161aa86b285770bec9c842b7a63e2aaa0e4d31f0e81015e22381c8807700ec02b407b8e3201ea158c683063d043e08785108557167c32b42a3852e452c8f585f8852f01cc969419fa246162412182c0809b013412d419b833e237c7a1819b1f390a4e2f592f70bd90a362cf92d284fb352c5ec827d19b909de7888fd104fa4efa139c5e50c3108ce1198fea84d713ac27485bd083d08fe102839b1f922b42112c6610ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x1fd440192d32326353ca048de880e337d40108c6100be00542a38e010d2201c424d8495159608d43598a1f131202ac5c8407180be150403882350d6628bc48380a9174d01c602f85470a82125c2fe8bb112b22eea02fc1f900be008400a807300e2164c04f8c7f01f311cc07c8b8d188503e62a185410fca1fac8a08837281203e4299407180e6150c2a08c611bf611dc22e8807100a1e8441b85330db633b42ca930300e2353a0fcc05f0142008400a8c6d01ce37a20e0c45d08ee37ea0c2c5430a8211dc9fc40f9989e1b6c98140e78bfa1b6c0738e3880bf005401080f90142061409385a127464c440fc8d0b1e6a03342f381c100bd07e617784d70f3a21343cb91410b42344c2fe92d30db6192c34580cd1c7a50246b54185830a09bc61e41858b42151c2a1917719a232e46488f350106165496985db1932118c13d89a7100d03e6050802104de03e465c8c91187a061423b8cca830b117440387a1010a1c8c64c40f9802a008405085a12622150c2a080f9041a061467b81f91a0908362a18541183630ac0fcc477282106161779401030a056471941858a861e5c3ce884d2282151c041845d08c611dc2b7930d1cb503e66368c4317d650043cb914128124b4c62740e78a861504a0984791069027e23a88cf08b900b639f8e1c804303fc010802b813e4d5c2fe87030a86073c0ec86f90a824d944558bcb23122412010c297002a17a46f98cf503f25014a0191930bf6004401085fd267202f42c586db03224d9414f9183047a091c19190ad00563ddc65780e71af500ae00a802d005633441068d94805b00542a08d77180a2fc45ff8c11153d00ae2a18541086e22343f587e7109a20dc3a38537227a1a4c6d94015805a005416f8c8a802b06142a3802d005603e47218259002a389c61b854108562d845ad81c38932070a00ac40b0f1a122c00a935303462d6a12cc259030b0614703425988f239ca0c2c02b186e00b4137808702b2399a07cc30d005a03e47038d1104de021c2d0802b186e008c22e880725a61d8c6b8827b25a2067473940f9805630dc23a845d100e45043d087e5158239e42cc92d31a2208a46b8402b80560614645402b85fe03e4175802a830b00b417f82591cf206147218d511c0e344418884331ccd0bae07c919e84b316d408182eb25c209643bf92c0830b344417f8d511c0e086c98781851cf235c464580850f3e399c3f6843325650bfe68882ff1c4e354470384291a6244fc3f292b2805b00b40508e42805b00b47038d11084a0a5c6b8940922821f9456a84731ce500b601680b9191500b668884250a8a00b41888e071aa210fc2258c371c4e39e46988d190ff21fd43d0880317a202a422e43118b2e359a186c4771ce50c162a38545009610ac20342ff84ae39e20cac70305fe2cda0b2c06f032a490c0b242ff8a8e2cbc2a08b350a8a2cc424a8b210a862ccc0ec830511d2374c17f8b38860b151c597854109322cd217fc73f06b10bae22784a4808f0204041804685bf03fc18e42db9aae0b6c21982ea85b70b6c217842d1dc50b6e76e90f285af129c58f40db848609046d180da85a3263c14f861517650b2e13d888082930b6c0a4808705ae01520a4c2d91c61001e00381488593001c18f404d800e013208cc00702310ab60038d3281f7001c07d4061800e018206ec00701b9019e00380668557001c72c40db800e036a153c00713e10a560038b668527001c14a4291800e3272146c0070ca10a2e0038d5a8513001c55a4281800e44e213ec00722a909a60038e8a84cb001c722425d800e3c2a129c007099d06ce00381b2811b001c046424d800e3bb2116c0070d0108660038e62842b001c6b241ff800e33a20fbc0070b7107ce003877083e3001c3c841eb800e18f20f1c00710ad0176003805c83b7001c2d841c1800e1c6a0dec0070e29067e003870c8333001c0fb4197a50a12cc7dd4195840649320c9c4330d8505be10381fb12f905b673785c5032905761a6932a82ab09741b24077800e01da0a2c379054d04f690284a0827319ec94241378e761974003867b00ee1ac2098c48b083504ae2cf821f0c6e324c2c486e90dda0862094c0070b321a9434f85cf0ee215ec6d2410b9a2a457c8f840fd89f60f9a019c0331d3235440198e99011e02b40508a6c815b00cc74c80fd1dfa02b47d6810b1afa3e8c08181c308663ea2085c0ad1f5a00cc74c8f7502163e4c07e8efd005a10941248f7d025209ec7c187231f462fdc1468348825310946c786991f51042e01982531d3103f60198e99011f03dc2fe80bd063a023c9b28249158a111c08584a0806700cc77e80b900663bf403480ad01fa091c0c540fd9f263e8c0568fad086e00cc77e806901fe17f499c8f750316357c6f283231f160b2c2b840339eea02b47d680330b4246443918fa71f0609ec04287970f5222041438fab08ee369c6944033815a3eb47d184370b2201a44c78fab08f21c4c5fb803304f63a2464d8f831efa012c2f582911f4a091c8f08d1505da0aaca0b40ad84ae3a6412a8deb1f2500ce7ba8e99015a3df444d80331f2502b674c8f7515aa1fbc3d09317058e263c0568efd04f63e0c8ad82910bd6005400d8247244a3e4c17682cb0b3e067c7c540ad9d323dd456a87ef0f424c5c3f291411bca3e0c07080ad1f4e2f1c23f85fd017a) (ReplayFast.packedGroup 6 0x42d1865d0cca0ff400984bf098a190c37e85430a8236b46df82c90e7e027c058cbcf16960e74563409f8a8a150496288ad032e0eec1c2898d015a0674019405f8012109402b805f000217a43d585f1023100c62a1803080bf095c02f800100ae131400285431df212fc39180ad013e00c665c8dcb19ee00c471640ad8a8634146658dd70062393204fc02108ee326405680b1197d017e00484250002365c2c381290199015e0048425000a00046fd80571c02166c1258d2701d637a423b81c3100a200441b87f300be378c2da85d90d4a1a7c04f81f3284503ae0008425131e166c2f4821b260e1a946d686e903b5015e00480051bea10e46078dfb084a00042a2842d1bc6015c6f4847708ba00844038caf0f42130c6f7856319da03e41a740578bd2122c02b8131093a11a42de835901cf1c1c0cb409f8002150c2a086db0de214e40d08dc2802b150c2a2898b02e6029c47f40098012027c07380eb131e001400a8183195e00046fd883922e60ac4318802107d237a2075c185000a005400480e7030632bc2a381cf03b21be42a081bf11fa07141c18b41279e1f7c3b580eb02b237d20dfc005002a002407381830a8615040c28547206a2ed20c2c005002a00240738acb030732bc2a38183092a126c0df818512ed06fe2a381bf015223120dfc5470156029c46941838a8e15040c18185130d060e2a0818312fa06160ce8dfa8307125c2a08183118e02a605480028307125c2a080ab11a9027e07380050a8a150404f8183131a2ec424b8b97014e24020c1c5470a8a126c24a89851716029c47d409f81ce0054565809e81cf005400285470a8615142a080e716e22dcc5b4849916ba23bc053896b020f060c34d40e7802a002465780050002151c2a185450a82039c6fd819d12d225bc4b6889712ce126423b8de908ca167c98386ed0d9a0612073c0010a8e150c2a080e7020e2de45b688b10c66060c20b8cfe820f00246fd8015000a151c2a18211037e060c5b5848b16be11dc6f440e7802a00042a3854301ce4d9410881bf03d2060c0878b6a81cf005441c80010a8e150c2a08b7916da22c431981830b3e0ac46e2409f838a0e0c38185450a822ec424b8bc312024f445a34009802a00240e293190001002600085a3000a4c4404f843f0896041c25f80e717e2305461093fd0011039e0e080e702b2385a073c0e702b21fdc9fb8e48838300042d185430a8a15046628cb519a2332c65f80e7090204543fb8627193e209c41b81610a0214dc652868b0db60bdc3364107800a027c00085a32622001421f80010a8e150c2a28541097e07045f88ccb197e331465a81a1022a08c40198c9f020e0bec15d814b258a2ef424a8bae813f00042d193110a8615141fe84bf0022004c04f81c117e2332c65f8cc5034200cc08a8c9f05f618dc15d82c1258a457c5b841158a8e150c08a934b0462206465a8803081632e40e1c47708b907060ce8e5b02b230aa04fc0010b46151c2a185450a8225a44b7896b12da027c20b840b1929005600a8005000213142a3854119da03e450181c313fd03e61288000802b000400280f9098a070400a8ced04a309fc13d8dc31b76353a00ac001098a111c607801517a233b20e0c001098a1e5c8a081c11bd2122c000859f0f1a4c1c9b684c323e903e600080f9098a378a07cc00101f2094c2cd825105de37a498386e90dda263c0ed858107d2419c246821484a3017c0738d2704a2303a129c0f91c0234c43fb883705de094c6f442ef8fea200c0e042538002167c2a18541260e1b6c3788dfb1b86068429b4185894a127c9b2848d04a625aa07cc4c50001002669880e71861001600080f9187a00142628c60800b03e461e80010a86001463382ef18e631fc0c2800905fa310c6298cd3256500260028c6718fe06141778c7307da03e461e80010a8e150c2a28c4325661f948a08815269612ac2568c530ade002469f8f6b08c64b148af8c6d09162eba002c2ff227e1f943fb881b18f2109c07c8c3d0002150c2a284c318e612ac2568565000a0fd217fcc79084e017c1828d3118922fac1288c84830b31e42198435190a06145f542ef81f230f4261800081f303e463682eb8aa6000210dc5e90232508a07ccc7f0002086c630859f01f1086e00085a318f24c440ac8bea83f3382497041858002166c10d80f918d9039e2a385452501027e94f870906b101c627490cf09cd017e2a385450819008604185470a8611dc4198184802b10fc2228e0080030054010805f084a027c038859301ce00040178d67239a02847164001884a151c2a28c73239a4ffc0008029102e2fac3f98447080e319a073c0150042017c04f80e7084a07e411a8c590a8a1504039829718f217ec62786950bd214046368823228250220fcc5470a8615040fc40e78142039a0fcc49b092e2ed42598bb081cf005404f80710b26017c2128d6701cd027e2d0805f084a008400a843f089607e48c8809e83f3112c21f85a1084a151c2a185450a8207e470b8c671c42020c3488501104620948a0886b2812118c6aa856f2606096636d85f483f3168498885470a8a07e46988407009630c20fcc7f70fea209c401940903f24d1414b8d6a83f30a5c6b1409f8a8a150471e8e0d1c661a446348d3080e3017c21285470a8a01cc038844f088a303c6f1804b080e)) (q (ReplayFast.packedGroup 6 0xf8435f8607257a12240e9883a803726044be806d12fe26044be89570e6e230c00d896700760ce44f487dd10c212549238976807726044bf88c30036259c2eb8cad0bf9006e4ab87370e7e226401d80b10166249c05d8ad712860ca433e85cf0baa1ac46d1801a817713d49f28978816300ec0378957040a1cdc39f889906720d4c4f4868f0352250c3ed897703aa032456b8777124e13d40b1861712f2049c929865d0cf6077c26886ad033e0ac42ce8da2807701bc4ab873f1132260c01d833906aa0d4c4f4860d0d1e24d41d489430fae1f64064897719f21f3c42c89270c2e13d44bc867b06b2067c4bd86b91b3e252c37286d30c861ab201dc98312ae1cdc39f80b3124e00ec4a1834115ae27a434784f50fb225dc4bc88590c2e19ec70e819f23f2190c35c83a90dc900ee4ab91b30cfa32ec0588979027624d427a8347007502ce03789570e6e03243b681a90b860d04194894281630d4c4ab823d0f5a0a84159894b092231043db87d712ee1f3c0aa9182815f24d42eb812706720d4c4a18957028208144f48be30fb61ddc3e287cb02c601a40588983075202bc00e849b0c861a8426186a712fa1d0c62d894b12f6125c20e851c8163250c0a084d90672226432e8d4d24be173439d93e110c644c43378979063613c4117897d24a601e486281dd03c20fe48c38178815f255c093833913d2230c3ee886113de0ea40578495021a25da057c73712fa07b4105897907c219ec94284b323da079c28b40ada7b60dda023c0e1008e02ba04fc3e7166d01d6104935e80bf131c0f58ba880b3393c5d5403d8e2219ec15540378896096a00dc65b0ca618543f4401985ee1bc431b80370e761a8400c82c11b42006c149403785ee0d5c00cc32104d1005637686e90b3e001c8e8819e801327648514007800e1bc40e2829709864304004865d26ca154c02f8015013e13a200ac4c50aa6049c37886431e4e227450a8a13141a28443978207182e19ac28340078c621bc44c7865d002a06d40d7803d003203bc0ff800701ba454c3444019802a00f43188719131e167c37486ed0cba4d9418e84a11caa02ec06c803712c5005600c8c470c62005407f8e55097a137c01c401581fe167c96986f1109236d400c8c47001218c432e829f05a2461c11e801506462b8c83e90a51fce412485f87bb00b2431a00cc59f232222aa004c6310de2263c2cf865d26ca4b4c00c85bd07d200240e284c500be01d404fc419082a127203aca25007e34f202fc1c5131e135201bd365053e461c11e8edb0519005615b8323060d0026318859f0cba263c9698719006e0b7c07f80150012017c0c58d5f054d017e26f84e5082a132409680b3056d00e69b280ff0072128200cc5530b3e4b4c32e93650de2454c00c86ed01fe0a7c40f813c806f03dc124803701ad0066318898f038a44ac54e84c3026604b46378689234201d400c4057917613c427e8b48800300041df402b80021c12010cd8d2269005621f91568013166c2da9334800b166c8e89153051206f49704001800a000407f855300550016175800500be015c22e91410fca00840048b8d002a324202bc05f0042002400285430a8238e465c819d0a6a20dc3f58b8d19ed008601082eb0002130c14485148043150c2a0802105d6017c5ce402185d6049c00480010a86130c02f809f092a12640ca802102e62e7c5af915f00ae0d0457540218a8a1bdc28a80310e0e2d745cc802111e5027e175805f0a8e151404f80311715027e00084c30a8e150c2a28baf167e457c04f834115dd027e2a38543167e1c0c0e79375176d017e004800508ea11e471c40578e06073c0eb8be308661872018c3590e12039a010c54516621c0c0e781d703b2481436a8491243210cc0b240159a0a008467b400980be000402b85a3001210940028541097e4c1400a80b10062027c8d0915f015a2bcc6dc40ad8002131421c842d17e23054205820c813f00242128057000213142d193050062001402f80b1002a12fc04f80f922be02b421c8c2b17e239fc60240ad9cda334473f8db8813f00242128057000213142d193050062001402f80b1002a12fc2a18545240a041c41c870909d603ac5df940d1b7100c6002800900ae017c05880150002131404f803126ca071418086c48063109400085a307fa004498284bf098a03e48af81f5022a1c24388855f03ba077c2748357081619ac18080ad00620df401081e5195104568af800109ce0d5c2058301015a00c40108bf1197e045464f40f9884a15140758c311cda3344217936b1c4204c471e40eb884a10e42168bf1182a04c410640b18002168c2129305098a33146138e5b1cc200842188e330816385a04fc0150012109402f85450a82027c5e28bc32342506204fc339002a015c00085a3001210941fe8013001a12fc02f809f0e222f7c05885190a2a079c232826a8163150c2a08bcd28362f2a04fc01500ae00042d18009084a0ff4009800f097e131400286430e02150c0e781d70df2150427584e703ce20e404f8bcd132613fc681819d1cb5027e28c8517082e1b4200ac0570012109402f8005002a00043538290802b00042d1865d0caa19941fe8013097e472c04f857f0162278495d922104261cfc84081dd1b8a0052058c57f016232542328ac3176102c600086430dfa150c2a080b0813f) (ReplayFast.packedGroup 6 0x10407f809f0036403c0128f2701c603061d28270813f00fc8448ab2801317f402085fd1506040c04c84510bae01cc2fd85e9052e10940e680ff003e079c07783331e4e22740044099852e01c401b82d5006e091c01b83391a26179c2c385fd052e10fc9d18d511be601c405c80f50536007437880150432131425f920d01da0fec6c580d0806f17f49d18d511be6112c0388099006e0374020c66b003e0c2201bc44b0bfa02641af80c11aa202e401b822f2672454c14b8d13087e4e8c6f9807300e20e0c1da80eb0982010409780e7281e3a7c4d0920d092e0a74079923701ee0e4c04f8ba481ef03dc07c83e7020f2c7491140f986d6295207bc5850c120a3c91180cf168103ae1d882650de21bbc9e3863b215a4c24344811f09d1039e2fe83b5070602e46898587052e10fc9d18df300e21304020812f1b163a7c906805717920a74911860914d502662258d51274637cc038809901b902d61728188813303042258d51017200dc99c85fd052e4e8c0388497020a03d414e80e70de209944dd80eb016a02643b7813f01861f440a940b58de2010403181cc813302640268149016a030c348823315d902661c183b71942063404c81490186119c80b409995f22b8c01286870131039e6a880f5020a17f406080b9006e344c2f38297087e4e8c039807104723c9c07382a301de0054262838d0066055c81c40ef80e226ec541911f1b2213b40f381cc81cf4ce42fe851306fe052c07580930fd2364413482ec8183354405c80371a26161c99c85fd052e10fc9d18df30182039c08280f501de02e403880f9003e03da07cc44b002a1314001819b195a422207bc9bb223e331a077c0710de209944dd8cc7211203ac9ed8149144a13040208d8a81d70cac5b740e7889635449d18df300e20372060cd512672454c2fe82971a264e8c6f9844b00e2030406ec11d12a50306225835f1aa202e401b8587087e4e8c039807101c2041407a80dd09820104a078d8b026a03040b340dda78e0a2c409866b0dde18ec85640d9a7ae295206bc43f0846136426440d194d6015c7aa8bc88177096c14e80ba80e3126c038829f049201cc2fe899f230d01c624d898f01ae01cc14b85fd01a247448c89153267217ec39e81f301b21bc42af829f03ba078404e82d12532461c35981230d12037421f8071096e43da06ec6b308a218e426340d98bfa1cf424d80730bf607cc99c9153232203445658297131e035c06c87c70e7a157c0ee91dd092a109412d8d5f0246037426284510bee039c559849101c5039e202803f13b1037606e84511cf6431206ec43f0cba1a2425f807081b3126c15c40d78b323e3424d92d31e6a157c0f0829f0496184205dd1f109be042a05ac0b51aa23b5205ac03502b2433201acf9d01ae3bec01a8f9508f202ec4508f72806b035c77d80bb006a15ac7b98f9d052e3e0405a8f9f23263e64023834f0b2a001404340478f3e1d843cb914108a6011a05ac03527e2003c7c080b51d2e035c77d856b1ee63e745e887970f3e44fc8a0876101b23e64023c477178e011c35b40d9816a3a5c2058ddf044e3e5a05dc0bb1ee500d67b980d71df602d474b80d91f2a112c7cf8591017600d206cc4251ee6035c77d8f9d08f202ec3894035884a112c21f8f9f1f2e3e6c01a818e81af02e42fe84d1002a4d5a068c49b233d02d67b982571f3e16446a882971f2a3e0405a82df1df608a43cf87ed17ea3e72064c6ed033d02ee13d82971f0102d67b9842500e60a5c04791911f023bec7cc827b10a500d63488cc8805300bc01480351cf902ce0cd801a8163384c121814e815f013419c865d0d6602bc2eb804c815f02bc05885c3076a013439d93651e6a44ec22b862d067a1cd430f886510860c0a058c04d0cba0ce435940af809a0ce4010804d0cba173c2ea89fa80431974010404d867202c41da804d076602bc14f8d5f01662ddc455916d23b20cc41978719151d02ce19c804d015e005414f8d851abe4ce49b28ba9094a113401b40b1809a02bc19c829f012a02c4003c007150502c63e18cbb1532077c0f790c10392212204cc05702ee4922026c0af0672005499c8297158a02641da804d002202d409982c3206a45d4640404d867202bc00a8099076a1bbc14b8ac52672454c0588719009a005c0a6824103e20cba026c0af0672454c99c8015013202c4059804d03ce45ec197404d830e0424081804c8167083c10f832d1b8206cc0cc927301a102c614e801501324754132827300e61a3204cca830f86083c934898f157602640e240af867218bc571409b94920d34521403b87b602dc32187db024e207495b84a70995006e4ab801b069a1ccc10283db0076259c27f899712fd00ee00d809b007625f204dc957040a006c399834d07b61f74430849512ee491c4bf403b9746255a00dc9810036026c27889790cf613ec4b3803b067225fc2a8889906aa175c4ab80af24be177c058866107f2134204dc03b0672006c0d289568077026c4ab897f003600ec4a1834113d21f7c42190a912ce15440b787351302226427889790cf60894961855b01630f840cb84b308261b4204dc957003600ec4a18341034900ee01d89810036255c0d283e7068e0e0c248809b126900ee00d855102de25fc4c084f109f625e44b3899122be46649e0874507fe129c4bd89771306))) (q (q (ReplayFast.packedGroup 6 0xc48af88871451020e0188a2880cb457c16b8a28805b000c04180a313ee272432f873b005a28b40328e1d14520ce47f0402d9392197c1aa802c814728cc0488a2d1ce201c44fb88d70aaa2812048ca331a6a021e42387e1230a27da041c083145a000c4fb834702d6177c2918a2900ca346c5194083800607ec738807113ee235c502834702d60f4c03787df01221dac93040798cd601e2040c9f702d627244a8894d06720204041911d13ae0d0c519865f1375020e0f3834d010502064fb8a050102079c6058083868228cc05189d6810327dc88e83d6809301240528a12808f011c040808280ab052402a82e5010d025e09383831d2101d60fe8cf1018e032c1a680970ce213dc36087db0fbe01d443d806f103a03a431484dc81ef2f04701920881e7129c5bb40e990421dac26d81d5039603a2077c0b5113d02c633c82c8812f08140ae4091868e08fa02dc20100b5016602c8e5c810f0b3c1738f7080ab021c02a82cd029102260f183e88107270446d4081808e012405588c880cf44dc91140658cf637e2026c127099500f62d08013007a01c48ab9177009a488400d80650d660ca42b68145159a066a032c03d009a168439191d10bfa494c4448298809b00f40388723009a17f439e8e7114164202026cd51007a004c12d804d080a17f47388d5e809b168401e80710e46455c013802f02f500f604c804d007a1c24134403d809a16841fe800d093a45dc8ab84a5052e035401e80970bfa1bc4076403d8cba09f401e810e809b16841fe800d22ee004c6a884a500ca123c0408083053a019c02680b11a29020e009870901060a0404b4083852e16848bb91570bfa1bbc0764081893a129406a890280cb127425280d5002601943598097004e10144c8890280cb004c6a885a10302441c8c889c480670b8c16e803280830abc6e440298e7e17540de85be804700a45868ea500463c2201bc097004d00be04481170112024401b8f5f010209ec825802f1352167c6cb84c32322176c8239045114e1ffc996402f812200dc7af8089010209ec82584790b2e00bca0987e52282010411980650bb6160c2f4904501064cb423090470a064e0401384d308661a440794065a8261f9c3a387eb109a11e413d802700e6056c219869101de17e481d8c330dd61bbc1118f0f203d01062cc9191208a020ca0987eb109a1f948a084790082411c99685db1e6901062cc9191208a450407b85db0b06118422f80650a0611fc3159381008240ea07bc59928461b6c37586ef049e076c8d7903a80cb16648c890452282165c10b83dd08c2117c3c9850308fe1694032868b0bb21114125904305e6407a032c59702be191c16c86db207621fc9bc804185f201040a58e1300ca1522079d3670a420d82077c62704b221fa040cfe90112024401b8f5f08f23f1404085fd0de226a4a0987e5228201cc2fe86ef232217ec7f285db08be11fc840800900e2128201bc5a1006e45da048c089006a02446a880131be64e8c2fe93390de209940778fe918aa3a847f2847700360ed41d9936501e6052415f832b04b503ce54b8a8b156e05645ee40ef8112354413d80ef1d61024698c84d081133c840798f3b01ee3d0c03991911e7a2acc04485e309a203e43f287eb109a4504230809110fa140c111811b1e7e3c14320937904f23ce417c80410586052c343836f052a1bbc2fe40919e5a38dc79d8f470b264b545768257012103e679d8b8d1e0903de782827926323ce2079cd511d0603be013809902b209bc01a40eb853a26b2073c01d11ad03969df827704f209fc79540078bfa005400385a7001503261878df70d66039205cc03311d60b8c1668fd481530a5c79340858dd20322024c0a70151011e00d88bf000500e6019803500a6312a013c0271da2023c7a080271da235447f38c87052e412413d83d4804f009c16f8046804f009c86580472326002405e8445007217f2023c0272196011c7f38f4100460fbc125902d00920a5c8c89049217e02041338287002642c423a829720923f9c85885971b4e37c2023cfe71e8209ec14b9048804f3f9c01380e71fce0fbc14b91910172412485f80991e8209ec04280472191039e7f383ef216210dc14b9191209242fc8c790a306ee09ec13c82c71e82429407f93570bfa05f40dd86f10291037624192ef1b461bc425840919d063c1479d80911e8103460dc8ea08177388c4da401384aa17f499c844b0b3a00141fe80130022042439d92c31c3a16cc03f9081097a240c0f481b6809b007412d404185f2345a00fc5fb094217a440f40098206125c2fe8009088a010414e801e808302ec38f401f813217f400480ff088a01cc2fd85e9020647448a9849700e2010413a8ab3009a02b40a791750dda1bbc00f40ad8136250457a850f15e501060388103092e17f403991d100121114020900f0bf617a42c38297015a07148958a9d009a3f5c69e8415025902b6807829700363c9c2438ba1236a0e7c922891b2445010605d8264801301cc2fd85e9020617f499c8497013201c421284510b86175c00483830de213440e680ff03ce0c640d8829d241a092c1978041003610140568ba1236a486448d8e470c1246d471440419566250404d8af51d0a2bca004c09900e617ec2f485fd00820022059cab30165010600a810308a2175c14b8071084a) (ReplayFast.packedGroup 6 0xe041800300360e842958066810714bc1d1806680df34ec4f6920d067e156c8f4883d0df6182442c806f010619fc0754083853a2492037c29d14b1016e69d801d13da4834163802d0106109405184fb060601bc41e89610f0a1ec44048859075614bc02d927b0d7a0eac59b849d015605c423e90b308fe11ec8b49360810700b400e82c7010625845ab924b0a5e20f459b87b1101202ac057c47d0ae242ca041c02d01060e84924852f0a56006a041c9a301061b9c5d640a3810603f45ab406f87420f9c92484fb0a5e25c200ec06f0206031c180801c80df01bc05785fc814327b405080a30165031e07f916e818b27b401681691361028e51883a120b502860508b4e80df0a5c107808d13da03fc0178027001201bc1708c3f026a1994162929d096a028c31a830a817b03fc04689ed005a338c55988cd07ce16144d640b381420814054c169020d02864fa8b5314aa1df457f408d8012023204ac0d91681023600c803d00260a744f685fd195a02340168c3f004e4224696810101762764057803b24ca182490680031cde14b44fc87af23c5023600985fd195a040c082829d04b627b404691a104de028425f809481432594273915f09d21a0c0f3805c812b32b44f6826101fe0a5c01780af007603c4059839f0191023600985fd195a17f401380ff015200ec0594087865219f404a92c080f701cc2fe91d1232201ec1324037804a00da041c02d13460e7c5ab406b933a42f40b689f515e2265c4ce404b81422aca015c777103a21d40438d2f00961cb41e2869d09ba01ac338858d234a16ac322884f0e8e44fc3c9857310a2182c015407781ee2c7c2828a84800f001c05e40458dee48ac1db40198106031425280d7019601dc04a859f052e0024062849d053a035406380e1131e17f48a9855304d202348e886ed003247ac24986a1071e0d5c3c580db0a7e4684481842121aa3b64873889d2426011496440d7818e4d5a065ce5100ed031e2fe801500ed031603989ed01064b4c505849e8107026404140b3a74609942fe40ad8d961b241528d8c814b17f400a80bc812b3944048c091014a02540fc40a5823202564c781288123175c00486c5053e263c33385d700121b1414f85d10b3608541108071068a1282046c6f10bfe179418086f116361b12043c20516164cf2041c009046901265969277055a100a004c0490011015e0e280b28093040c00e82970bfa006437886e906f600540418103092e02648a982690aa61144220804906ba021c21184df263901260818099010611442fe86e90de2025410c855304d20a5c00c837b09360054046931d09be0a74261866b01da0e3c02b8a6b00922f22046c49704d2040c04c808308a211042fe86e90de2025410c9339003219ac1ab808d064a1a1c66b8de6811b040c04c808308a217f437486f1012a086424b9153002a0d5c8af80d6810f4cdc046408384aa0022040c98f1f8d01be013802f140101b612d8013099101962cc81b680a316cc9704049840a05a2020cb010f062cda01dc0410e124b9401d8a830e32093408186c700e646444e540418e1219ac01d92e5234202bc020920d15f20a742c2817e807739c434380af053a02b4202402d805a00ec0248a32807700b419c803b0322284c4fb8347068227244eb86650cfa4b040324049869a27da016c02d14460204024805111ae126c4448a0500da28ca028c03b142600b4511805100e22812028c06f018a1de43b48e4a809300ec0c8808311ae012405e802d1446014451984f7142628d42988f648107014424d8a33005a288c502806d981627da028ca3500a219944e4806d0076284c46b81ad13ed014651a8083010e01445024087807607ec0168a2309ea48bc3bb87db178227da041c02d144601a40288a0509ea01bc073802680a3284c01d8a350a62064424d89bb11ae0d5402489c9126601444fb4081807606445098065945a14b4032403b93ee00ec51980031426020c0578a35010e14ac04040878006020c0578a350e5a0814452803b14660ce41a389c90682275c04389e707160f643ef8843005a288c9108a2d09e21562043c3af06d20acc8eb8243224a1b5c0894083807628cc0018087010628d2043c003005a288c9b28a2d09e20692041c08301034884516403b800600b4511814309ee02045169365146a1c9c4fb820500d60d3401d408193ee020451a80af142600b451191850bbe1f6c28f881d145203cc95b40819426021c0e8406593ee00b451184f123c602042ef404d8a62382a016c04d145a02440268a2d005a281427d89f72156013401689f7014a01945168bed14090296026802d145a27dc50284fb034a0f5c051c255159100b62eb867b005a283c19c925f146a013451689f70107276c509402d8cf6497c51a804d145a00b438388af13ee28a429085df067201961a3856d1391013601689f7040a48840188a3314520d3499e87df0ffa20440268a050aaa235c24c8a13143a2f9c14e89b2809b4d9451a803114521afc9028709092a126c50e88d71426115406585250a1a12142538146805b000c0168a3513ee253403289d706823034516808317821f6442c87df0ffa1e2429486e1163e069c32184a7009901960168a35000627dc5e087df0ffa05440518a3302720192051c02d146a000c4fb8bc10fbe210c683834d145a)) (q (ReplayFast.packedGroup 6 0xf42af8035008a0784342806104da096a012c4c70126132a00fc019010e00649708051019a16dc19a81df24a6508a009c01900ba096a005c5fd004a0064009829700e626ec00586ef0026454c02991d1267200ec015801f01be4a64207828c804b004c00dc5fd0cba17f43788015006210942cf92d3003219ac01280270132012c01b801b01821b72012c0250bfa19ac378859f0062154c9698033098a00fc844403381da026401f8e7700663192012c5fd0cd6009201ac98f00690006000804880c3263c0444029931e00a2023c001008d017e4c780dc803f000400f405d8002357a02dc00124ed014e4c7807c809f0004091400b8002002a026c98f1d9501164c7868c8087000446c40418002232201ec001093d00ee00084a0806f40e45ac40358b3e4a0c346808480630004052402b80020a7a00ec4c524250026004800105ea00aa004c009170200745bd8b890a422ca415e8a0480570004478800917022ca439c801d16f625c48888175105600b2009c001094900265b18009165248e400e8b7b159625c41e3802c80134884594801300122e22009c73f003a006432e8cad2586387400986771751007645a803500562e24366873d003a4aec32e801903ba1acc84080b100c900765948b63003a00d40158b8926ca25c405386cd00622dd45c3923919e22ab403c838300ea48ca015c03500622dd400e803724422ca45c384f70e4e050c1a6802b012e02da01bc009165100ae5c38727040622cc45b8b2925fe4f3c3ed87e1005500d65948035006e2e241d0802c806f00d41c18b810d9a21145d18b86806b00745c080e1006a2e2417a89710dce2d8a01acb811c762d8a004c971040a1cb436d908307b21f7c00088f1009a2d8a003cff7000e00d48758009006e4362003c00705bd002601d8f511ada001e0048006807700f423b8df321c100de450864908f2109416f8f50806b0a5c072401d800223c2007c001006a02646b68019001e0c2c00e8d7d0032011c734403581320c52007c099001b17f432c865d0dda005437486f100324f1c25f8001131e35b400e85a1052e4fc4252849f23d6003400792530d1a07740f085190552124c0fb8421008e0e3c8ba8ae31e71007600c803500aa007498c80b8806b0264137402181720076029803505d20b4c7e940039aa610d40684001803217f4000800301221664004808d09a2131c084933922a6263c8c98137015a4e0402289fa800717f400c800301fe0a5c0048001011a27b4010801900e6464404f8036800717f437881030032096c0018241020a03fc14e915d01ea0a5c000808d0dde00ec0cc801d0086022a01dc009065a01ec1c4401d83ce06c41db806106da45d4199871900bd000e081801904b6041407f829d000200743788002803b2a243ea83c103620172001c1030032096c082829d0002023437786eb127208b4006806309a1000614b8009003a27b49068001053a0064001802d0076010403581010b0a02ea020c9ed0002002400c803b053a00749068111009e197c4418073150646441c180bc807730fc17088828007006414e80ff001200744f6920d00020234081802f000601041308d4101e20e7c01d806f02d209742e1921314bd010600c80ff005e000c14e8009003a27b490680010082016c0338af51a6e2542033ceaf0b0a210404d8a5f10c234dc19b861e80b72bcc69b89de8083006407f802f00060a74004801d13da4834000805b00ce010403b85851c56297a03bc9450b8a2d42033c9ed07ce251403381691c7d016e00c80ff005e000c00e89ed241a016c1f3806f00cf0d345e9405b803203fc0178003000200744f6805b0083258457a8b4f16aa34dc91b804080b7006407f802f00060a7400e89ed241a000430f886510ba210c3d88eaf15e6295469b8aff04be08dc14140038002006414e80ff003a27b49068111011a013c32f8003110601cc2e18a8323220e0c02d889d00ce2cdc30f886510863abc59a406793da0f9c037861a80b7000432f888315060e0c00185c30e763874088804f001200744f6920d011a040c7ec854b00ce016a037d3770c3d019e39d8e1d02c20dc411d90d70dc5016e4f68dfd0c360d047238a46809f330c027400386be000600e89ed241a0b1c0018001005a2f544cd8b4f0c9e1f7c3ec880b0f62016c2128ba5015614c4057405b93da0b1c00e920d000623b4000802d17aa266c5a7849d0c9e1f7c3fe80770fb21ec4405878913da11fc5d280ab0a6242cc557817108f611f49b086bd22d100064f6801d000623b4906800108fe016c4af89f516a608dc59a8729017e14c4033862105e2219442e86bd0f12202c3d8885902e206ac23d82850ce645a426b40678c120a7452a405b93da488c0b486fb053a03145318a75125614c4587400193da007400188ed241a0b1c000842500b6257c4fa8b53168208dc59a87290c0e14c4310886510ba202c3d880ae800327b400e800311da4834033895f16a62c9c5a087290c0e1884432886710220a740508a55012a033c9318401045e114c5a38f4515be00040ba86f71695019e4f6805b853a02a2001c01d00b601bc4f6920d0006019c0418a170a5a47a4304829d136d020e4f6839f0dea0f9c37384fb1626125c5c94067803a27b4906805b00de000c5d189a506aa199414e892d0b0a05a427d89bb1181) (q (ReplayFast.packedGroup 4 0x1400880190066000c003911f00020152003c297000a006435980330006001c0048a951656010c104806915e21f7c3b59171056a2a9a003c00500321acc0618003000e023c017802d137a01042e282091521001e00280190d66002c008800721a22b8a003c249000700cc143800500321acc0088007043a096c069823d001a068c16d805905be098c0118a090006030c11587970f522b8c01390c30d220b2c8264003816a000c077400d8032096c11780050d660044004833b001a447c890805501f600bc3e4400d8d660cec0618a95008629ec1048af10fb61f2c9574007802209bc0074005800a01c400d4005802217f4378800d0dd200542cf8019000e4b4c002803106f613641c78cad00b6004c00b8ae301c5001e00880190bfa1bc4010800d0dd200542cf92d30aa60014018804706f6015c076838f0072001c78381931e910036262800c802f004400e800d24250046005801f00220b0443f801f00224c4c0e393650049004601a824b00e600d400f801925a6004435991cb0c6e4c641bf4011801601c400893f10242005c01b857f048a017c09240378256049201ac11b003200cc6ae801f038e01b200fc01f006701c4005401f80ba17f400593650066006400f825b1afa357420184d08067002c00c801f0652167c31b92830e7a) (ReplayFast.packedGroup 2 0x2c2fe8003000200141d8801900564d949ab873d0abe00cc14b807300fe07740f0803d230646448e8809d2532013c0268c7a800b454c39e80730101000e3358001801600040028071049600ac084801911163b4c01485eb0c22078495d40018056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30274 : (runProg 6 (evenMask 217) (s30274,get4 s30274 0) p30274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h12 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h118
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R (R Z7253 u82 82) u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R Z5376 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1770,Z5980,Z1770,Z1770⟩,⟨(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),Z6559,(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3874,Z7578,(R u1 Z200 1)⟩,⟨(R (R Z1099 u24 24) u54 54),Z5517,(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z1989,(R Z6088 u110 110),Z1989,Z1989⟩,⟨(R u127 Z3057 127),Z6718,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4890,(R Z7762 u108 108),(R u104 Z397 104)⟩,⟨Z1327,(R (R Z5660 u96 96) u120 120),Z1327,Z1327⟩,⟨(R Z2263 u42 42),(R (R Z6216 u82 82) u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3242 63),Z6900,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5163 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R Z5783 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6416,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3445,Z7070,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7296,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5404 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1815,Z6007,Z1815,Z1815⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6591,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z251,(R Z4267 u86 86),Z7631,Z251⟩,⟨Z1235,(R (R Z5539 u96 96) u120 120),Z1235,Z1235⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6120,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨Z3101,(R Z6752 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z449 65),(R Z5086 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R (R Z5708 u96 96) u102 102),Z1371,Z1371⟩,⟨Z2351,Z6250,Z2351,Z2351⟩,⟨(R u127 Z3261 127),Z6934,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z691,(R Z5190 u120 120),Z691,Z691⟩,⟨Z1515,(R Z5809 u102 102),Z1515,Z1515⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6450,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3496,Z7117,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7424,(R u65 Z70 65)⟩,⟨(R u84 Z951 84),Z5429,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1847,(R Z6034 u82 82),Z1847,Z1847⟩,⟨(R u113 Z2958 113),Z6626,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4758,(R Z7663 u110 110),(R (R Z299 u86 86) u102 102)⟩,⟨Z1285,Z5565,Z1285,Z1285⟩,⟨(R u106 Z2171 106),Z6148,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3128 63),Z6809,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z5116 u96 96),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1400 12),(R Z5728 u96 96),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6290,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R Z6977 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5331 u86 86) u102 102),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5856,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),Z6494,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,(R Z7185 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7450,(R u65 Z128 65)⟩,⟨Z1027,(R Z5473 u102 102),Z1027,Z1027⟩,⟨Z1896,Z6063,Z1896,Z1896⟩,⟨(R u106 Z3005 106),(R Z6679 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z353,(R Z4827 u96 96),Z7709,Z353⟩,⟨Z1301,(R (R Z5605 u96 96) u120 120),Z1301,Z1301⟩,⟨Z2230,(R Z6182 u82 82),Z2230,Z2230⟩,⟨Z3200,(R Z6843 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5145 u96 96) u120 120),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1465,(R Z5757 u102 102),Z1465,Z1465⟩,⟨(R u49 Z2509 49),(R Z6330 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,Z7013,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5354 u86 86) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5935 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2718 49),Z6534,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3619,(R Z7228 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R (R Z7261 u82 82) u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z5381 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨(R u63 Z2815 63),Z6568,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R Z7592 u108 108),(R u1 Z213 1)⟩,⟨Z1141,Z5522,Z1141,Z1141⟩,⟨(R Z2002 u40 40),Z6098,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3068,Z6722,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z411 1),(R Z5073 u86 86),(R Z7788 u108 108),(R u1 Z411 1)⟩,⟨(R Z1336 u82 82),(R Z5669 u120 120),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2304,(R Z6222 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3249 127),(R Z6907 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5170,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,(R Z5787 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z6428,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z7095,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,Z7304,(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R (R Z5409 u86 86) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1821,(R Z6014 u110 110),Z1821,Z1821⟩,⟨(R u49 Z2920 49),Z6600,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z263,Z4413,Z7640,Z263⟩,⟨Z1247,Z5545,Z1247,Z1247⟩,⟨Z2096,Z6127,Z2096,Z2096⟩,⟨Z3112,(R (R Z6759 u82 82) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u12 Z471 12),Z5094,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1381,(R (R Z5714 u96 96) u120 120),Z1381,Z1381⟩,⟨Z2358,Z6256,Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R Z6942 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z695,(R Z5314 u86 86),Z695,Z695⟩,⟨Z1519,(R Z5813 u102 102),Z1519,Z1519⟩,⟨(R u49 Z2596 49),Z6460,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3517,(R Z7123 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z7429 u108 108),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5441,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1854,Z6039,Z1854,Z1854⟩,⟨Z2987,(R Z6655 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z308 15),(R Z4785 u86 86),(R (R Z7678 u108 108) u110 110),(R u15 Z308 15)⟩,⟨Z1289,(R Z5578 u120 120),Z1289,Z1289⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6154 u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3151 127),Z6817,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5128,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1407,(R Z5741 u96 96),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6302,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3321,Z6982,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5337 u86 86) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5860 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2670 u20 20),Z6500,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3572,(R Z7192 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z7462,Z141⟩,⟨Z1048,Z5484,Z1048,Z1048⟩,⟨(R Z1918 u102 102),Z6068,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3009,(R Z6688 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4850 u96 96) u102 102),(R Z7726 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1305,(R Z5619 u102 102),Z1305,Z1305⟩,⟨(R Z2237 u108 108),(R Z6192 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u118 Z3208 118),Z6853,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u12 Z589 12),Z5149,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1471,Z5762,Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z6338,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R Z7030 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),(R Z5361 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5954,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6539,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3635,(R (R Z7234 u82 82) u110 110),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R Z7271 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R (R Z5386 u86 86) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1798,Z5992,Z1798,Z1798⟩,⟨(R u127 Z2847 127),Z6578,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4125 u86 86),Z7602,(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),Z5530,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2010 104),(R Z6103 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3085,Z6730,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5077 u86 86) u96 96),(R (R Z7808 u108 108) u110 110),(R u1 Z421 1)⟩,⟨Z1341,(R (R Z5677 u102 102) u120 120),Z1341,Z1341⟩,⟨Z2319,(R Z6231 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R Z6914 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z5182,Z671,Z671⟩,⟨Z1507,(R Z5794 u102 102),Z1507,Z1507⟩,⟨(R u49 Z2545 49),(R Z6436 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3463,Z7106,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z7354,(R u1 Z43 1)⟩,⟨Z934,(R Z5414 u86 86),Z934,Z934⟩,⟨Z1828,Z6019,Z1828,Z1828⟩,⟨(R u113 Z2940 113),(R Z6610 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z272,Z4574,(R Z7647 u108 108),Z272⟩,⟨Z1260,(R Z5551 u102 102),Z1260,Z1260⟩,⟨(R Z2108 u42 42),Z6132,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3120 u108 108),Z6781,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z502,Z5103,Z502,Z502⟩,⟨Z1389,(R (R Z5719 u96 96) u102 102),Z1389,Z1389⟩,⟨Z2368,Z6270,Z2368,Z2368⟩,⟨(R u63 Z3270 63),Z6961,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z703,(R Z5323 u86 86),Z703,Z703⟩,⟨Z1533,Z5824,Z1533,Z1533⟩,⟨(R u113 Z2621 113),(R Z6478 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3528,Z7136,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,Z7434,(R u1 Z103 1)⟩,⟨(R u84 Z1006 84),(R (R Z5455 u96 96) u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1868 u108 108),Z6050,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2991 u42 42),Z6662,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4790 u86 86) u102 102),(R Z7684 u110 110),(R u79 Z328 79)⟩,⟨Z1293,Z5582,Z1293,Z1293⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6159,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3162 127),(R Z6824 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5135 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1424,(R Z5748 u96 96),Z1424,Z1424⟩,⟨Z2454,Z6312,Z2454,Z2454⟩,⟨Z3327,Z6989,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5341 u86 86) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5868,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2683 84),(R Z6514 u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3591,(R Z7199 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3849,Z7467,(R Z164 u20 20)⟩,⟨(R Z1071 u86 86),(R Z5503 u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1923,Z6078,Z1923,Z1923⟩,⟨(R u63 Z3024 63),(R Z6698 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4865 u120 120),(R Z7736 u108 108),(R u88 Z385 88)⟩,⟨Z1311,(R Z5647 u120 120),Z1311,Z1311⟩,⟨(R u12 Z2249 12),(R Z6198 u82 82),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u118 Z3221 118),(R Z6875 u108 108),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z620 15),(R Z5154 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1481,Z5774,Z1481,Z1481⟩,⟨(R u49 Z2521 49),Z6347,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3417,(R Z7040 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5365 u86 86) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1734 u42 42),Z5959,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2743 113),Z6548,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R Z7240 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3701,(R (R Z7287 u82 82) u110 110),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5392 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,Z5998,Z1809,Z1809⟩,⟨(R Z2855 u120 120),(R Z6584 u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4154 u102 102),(R Z7624 u108 108),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z5534 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2065 104),Z6111,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3091,Z6737,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z437 65),(R Z5082 u86 86),(R Z7847 u108 108),(R u65 Z437 65)⟩,⟨Z1364,(R Z5702 u120 120),Z1364,Z1364⟩,⟨(R Z2344 u110 110),Z6242,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3257 127),Z6921,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z684,Z5186,Z684,Z684⟩,⟨Z1511,(R (R Z5804 u102 102) u120 120),Z1511,Z1511⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6445,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3489,Z7110,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7361,(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z5421,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1838,Z6028,Z1838,Z1838⟩,⟨(R u113 Z2952 113),(R Z6615 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4607 u102 102),(R Z7655 u108 108),(R Z295 u102 102)⟩,⟨Z1274,(R (R Z5556 u102 102) u120 120),Z1274,Z1274⟩,⟨(R u106 Z2115 106),Z6139,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3124,Z6785,Z3124,Z3124⟩⟩,⟨⟨(R Z506 u76 76),Z5111,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1394,(R (R Z5723 u96 96) u102 102),Z1394,Z1394⟩,⟨Z2372,(R Z6278 u110 110),Z2372,Z2372⟩,⟨(R u63 Z3274 63),Z6971,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z711,(R Z5327 u86 86),Z711,Z711⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5832 u120 120),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),Z6483,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,Z7171,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,Z7443,(R u65 Z117 65)⟩,⟨(R u84 Z1016 84),(R Z5463 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1879,Z6055,Z1879,Z1879⟩,⟨(R u106 Z2997 106),(R (R Z6674 u108 108) u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4816,Z7694,(R u79 Z341 79)⟩,⟨Z1297,(R Z5598 u96 96),Z1297,Z1297⟩,⟨Z2198,(R Z6170 u82 82),Z2198,Z2198⟩,⟨(R u127 Z3166 127),(R Z6834 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u12 Z580 12),(R Z5140 u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1447,(R Z5752 u96 96),Z1447,Z1447⟩,⟨Z2477,Z6318,Z2477,Z2477⟩,⟨Z3357,Z6998,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z739 15),(R Z5350 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1630 u24 24),Z5879,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2694 u120 120),(R Z6520 u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3615,(R (R Z7222 u82 82) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3863,Z7567,(R u84 Z183 84)⟩,⟨Z1081,(R Z5510 u96 96),Z1081,Z1081⟩,⟨Z1942,(R Z6083 u108 108),Z1942,Z1942⟩,⟨(R u127 Z3049 127),Z6707,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4874 u102 102),Z7745,(R u104 Z392 104)⟩,⟨Z1320,(R (R Z5654 u96 96) u102 102),Z1320,Z1320⟩,⟨Z2259,(R Z6204 u82 82),Z2259,Z2259⟩,⟨(R u63 Z3235 63),(R Z6884 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5159 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1492,Z5779,Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z6410,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3436,(R (R Z7048 u82 82) u108 108),Z3436,Z3436⟩⟩,⟨⟨Z758,(R (R Z5371 u86 86) u96 96),Z758,Z758⟩,⟨(R u106 Z1752 106),Z5968,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),(R Z6554 u110 110),(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩,⟨Z3651,(R Z7247 u82 82),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R Z7254 u82 82),(R u1 Z4 1)⟩,⟨(R u15 (R u12 Z763 12) 15),(R Z5378 u86 86),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1783,Z5982,Z1783,Z1783⟩,⟨Z2806,Z6560,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3875,Z7580,(R u1 Z201 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5518 u120 120),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1990,Z6090,Z1990,Z1990⟩,⟨(R u127 Z3061 127),Z6719,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4892,(R Z7763 u110 110),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1330,(R Z5661 u96 96),Z1330,Z1330⟩,⟨Z2295,(R (R Z6218 u82 82) u110 110),Z2295,Z2295⟩,⟨(R u63 Z3244 63),(R Z6901 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5164 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z5784,Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6418,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,Z7071,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,Z7297,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5405 u86 86) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,Z6008,Z1817,Z1817⟩,⟨(R (R Z2884 u24 24) u40 40),Z6592,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z256,(R (R Z4271 u86 86) u96 96),Z7633,Z256⟩,⟨Z1236,(R Z5540 u96 96),Z1236,Z1236⟩,⟨(R (R u104 Z2081 104) u120 120),Z6122,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3106,(R Z6753 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),(R Z5087 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R Z5711 u96 96),Z1375,Z1375⟩,⟨Z2352,Z6252,Z2352,Z2352⟩,⟨(R u127 Z3263 127),Z6936,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z692,(R Z5191 u120 120),Z692,Z692⟩,⟨Z1516,(R Z5810 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2575 113),Z6454,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,Z7118,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3762,Z7425,(R Z87 u82 82)⟩,⟨(R u84 Z952 84),(R Z5432 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1848,(R Z6035 u82 82),Z1848,Z1848⟩,⟨Z2965,Z6627,Z2965,Z2965⟩⟩,⟨⟨Z300,(R Z4759 u102 102),Z7664,Z300⟩,⟨Z1286,Z5573,Z1286,Z1286⟩,⟨(R u106 Z2172 106),(R Z6150 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3137 63),(R Z6813 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z5118 u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1401,(R Z5730 u96 96),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6292,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R Z6978 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R Z721 u110 110),(R Z5334 u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1553,(R Z5857 u120 120),Z1553,Z1553⟩,⟨Z2647,Z6495,Z2647,Z2647⟩,⟨Z3561,(R Z7187 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,Z7452,(R u65 Z129 65)⟩,⟨Z1038,(R Z5477 u102 102),Z1038,Z1038⟩,⟨Z1897,Z6064,Z1897,Z1897⟩,⟨Z3006,(R Z6680 u108 108),Z3006,Z3006⟩⟩,⟨⟨Z354,Z4836,Z7711,Z354⟩,⟨Z1302,(R Z5606 u96 96),Z1302,Z1302⟩,⟨Z2231,(R Z6184 u82 82),Z2231,Z2231⟩,⟨(R Z3201 u54 54),Z6845,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u12 Z586 12),(R Z5146 u96 96),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1467,(R (R Z5758 u102 102) u120 120),Z1467,Z1467⟩,⟨(R u49 Z2510 49),(R Z6331 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,Z7015,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z745 79),(R Z5355 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5938 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6535,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R Z7229 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R Z7262 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R (R Z5382 u86 86) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1789,Z5988,Z1789,Z1789⟩,⟨(R u63 Z2820 63),Z6570,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,Z7596,(R u65 Z221 65)⟩,⟨Z1142,(R Z5523 u102 102),Z1142,Z1142⟩,⟨(R u104 Z2004 104),Z6099,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3071,Z6723,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),(R Z5074 u86 86),(R Z7790 u108 108),(R u1 Z414 1)⟩,⟨(R Z1338 u82 82),Z5671,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2314,(R Z6223 u82 82),Z2314,Z2314⟩,⟨(R u127 Z3250 127),(R Z6909 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5178,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,(R Z5790 u102 102),Z1504,Z1504⟩,⟨Z2541,(R Z6430 u108 108),Z2541,Z2541⟩,⟨Z3458,Z7096,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7331,(R u1 Z40 1)⟩,⟨(R Z888 u20 20),(R Z5411 u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1822,(R Z6015 u110 110),Z1822,Z1822⟩,⟨(R u49 Z2921 49),Z6606,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z267,Z4415,Z7642,Z267⟩,⟨Z1256,Z5547,Z1256,Z1256⟩,⟨(R Z2104 u42 42),Z6128,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3115,(R (R Z6760 u82 82) u110 110),Z3115,Z3115⟩⟩,⟨⟨(R Z484 u42 42),Z5098,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1382,(R Z5715 u96 96),Z1382,Z1382⟩,⟨Z2362,Z6258,Z2362,Z2362⟩,⟨(R u63 Z3267 63),Z6943,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z696,(R Z5315 u86 86),Z696,Z696⟩,⟨Z1520,(R (R Z5814 u102 102) u120 120),Z1520,Z1520⟩,⟨(R u49 Z2597 49),Z6470,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3519,(R Z7124 u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R Z7430 u110 110),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5443 u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z1856 104),Z6040,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2988 u42 42),(R Z6656 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4786 u86 86),(R Z7679 u108 108),(R u15 Z309 15)⟩,⟨Z1290,Z5579,Z1290,Z1290⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6155 u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3152 127),Z6818,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5129 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u12 Z1410 12),(R Z5743 u96 96),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6306,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,Z6984,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z727 15),(R Z5338 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5863 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2671 u20 20),Z6503,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3575,(R Z7194 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3843,(R Z7463 u108 108),(R u12 Z146 12)⟩,⟨Z1063,Z5495,Z1063,Z1063⟩,⟨(R Z1919 u102 102),Z6070,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u106 Z3010 106),(R Z6690 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4857 u96 96),(R Z7727 u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨Z1306,(R Z5620 u102 102),Z1306,Z1306⟩,⟨(R Z2238 u108 108),(R Z6194 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u118 Z3212 118),Z6855,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u12 Z590 12),Z5151,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1478,Z5763,Z1478,Z1478⟩,⟨(R u49 Z2516 49),Z6339,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3397,(R Z7031 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),(R Z5362 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5955,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6540,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3637,(R Z7235 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R (R (R Z7283 u82 82) u108 108) u110 110),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),(R (R (R Z5387 u86 86) u102 102) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1799,Z5994,Z1799,Z1799⟩,⟨(R u127 Z2849 127),Z6580,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4126 u86 86),Z7604,(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),Z5531,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,(R Z6104 u82 82),Z2029,Z2029⟩,⟨Z3086,(R Z6731 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),(R Z5078 u86 86),(R Z7812 u110 110),(R u1 Z424 1)⟩,⟨Z1343,Z5683,Z1343,Z1343⟩,⟨Z2339,(R Z6232 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R Z6916 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,Z5183,Z676,Z676⟩,⟨Z1508,(R Z5795 u102 102),Z1508,Z1508⟩,⟨(R u49 Z2549 49),Z6438,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7107,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,(R Z7357 u108 108),(R u1 Z44 1)⟩,⟨Z935,(R (R Z5415 u86 86) u120 120),Z935,Z935⟩,⟨Z1832,Z6020,Z1832,Z1832⟩,⟨(R u113 Z2943 113),(R Z6611 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z275,(R Z4577 u120 120),(R Z7648 u110 110),Z275⟩,⟨Z1262,(R Z5553 u102 102),Z1262,Z1262⟩,⟨(R u106 Z2110 106),Z6134,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3121 u108 108),Z6782,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u106 Z503 106),(R Z5104 u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1390,(R (R Z5720 u96 96) u102 102),Z1390,Z1390⟩,⟨(R Z2369 u42 42),Z6272,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3271 63),(R Z6966 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z705,(R (R Z5324 u86 86) u120 120),Z705,Z705⟩,⟨Z1536,Z5826,Z1536,Z1536⟩,⟨(R u113 Z2622 113),(R Z6479 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3531,(R (R Z7163 u108 108) u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R Z7439 u108 108),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5458 u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1871,Z6051,Z1871,Z1871⟩,⟨Z2992,Z6664,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z331 79),(R Z4791 u86 86),Z7689,(R u79 Z331 79)⟩,⟨Z1294,Z5583,Z1294,Z1294⟩,⟨Z2189,Z6160,Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z6826,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z562 u76 76),Z5136,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1429 84),(R Z5749 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2466,Z6314,Z2466,Z2466⟩,⟨Z3351,Z6991,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z732 15),(R Z5342 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),(R Z5869 u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2687,(R Z6516 u108 108),Z2687,Z2687⟩,⟨Z3602,(R Z7215 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3854,(R (R Z7479 u108 108) u110 110),(R u84 Z173 84)⟩,⟨(R Z1072 u86 86),Z5504,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1929,Z6079,Z1929,Z1929⟩,⟨(R u63 Z3025 63),(R Z6699 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4870 u102 102),Z7738,(R u104 Z386 104)⟩,⟨Z1315,Z5648,Z1315,Z1315⟩,⟨Z2250,(R Z6200 u82 82),Z2250,Z2250⟩,⟨(R Z3226 u110 110),(R Z6877 u108 108),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z621 15),Z5155,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,Z5775,Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6402,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R Z7041 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5368 u86 86) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1735,(R Z5962 u82 82),Z1735,Z1735⟩,⟨(R u113 Z2744 113),(R Z6550 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,(R (R Z7243 u82 82) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R (R Z7289 u82 82) u110 110),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5393 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1812,Z5999,Z1812,Z1812⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6586 u110 110),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4255 u86 86),(R Z7626 u108 108),(R u65 Z239 65)⟩,⟨Z1181,(R Z5536 u96 96),Z1181,Z1181⟩,⟨(R u104 Z2074 104),Z6112,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3094,Z6747,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z440 65),(R Z5083 u86 86),(R Z7850 u110 110),(R u65 Z440 65)⟩,⟨Z1366,Z5703,Z1366,Z1366⟩,⟨(R Z2345 u110 110),Z6244,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3258 127),Z6922,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z688,(R Z5187 u120 120),Z688,Z688⟩,⟨Z1512,(R Z5805 u102 102),Z1512,Z1512⟩,⟨(R u113 Z2569 113),Z6446,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3491,(R Z7113 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7411,(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R Z5422 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1839 u40 40),Z6030,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6616 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4711 u120 120),(R Z7656 u110 110),(R (R Z296 u86 86) u102 102)⟩,⟨Z1280,(R Z5557 u102 102),Z1280,Z1280⟩,⟨(R u106 Z2116 106),Z6140,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3125 63),(R Z6788 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,(R Z5112 u120 120),Z512,Z512⟩,⟨Z1395,(R (R Z5724 u96 96) u102 102),Z1395,Z1395⟩,⟨(R Z2373 u42 42),(R Z6280 u110 110),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3291 127),Z6972,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z714,(R Z5328 u86 86),Z714,Z714⟩,⟨(R Z1549 u96 96),Z5833,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2633 113),Z6484,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,(R Z7173 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,Z7444,(R u65 Z118 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5464 u102 102),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨Z3002,(R (R Z6675 u108 108) u110 110),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),(R Z4817 u102 102),Z7696,(R u79 Z343 79)⟩,⟨Z1298,(R (R Z5599 u96 96) u102 102),Z1298,Z1298⟩,⟨Z2212,(R Z6172 u82 82),Z2212,Z2212⟩,⟨Z3177,Z6836,Z3177,Z3177⟩⟩,⟨⟨(R u12 Z581 12),(R Z5142 u96 96),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1452,(R Z5753 u102 102),Z1452,Z1452⟩,⟨(R Z2478 u40 40),Z6320,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3359,Z7000,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),(R Z5351 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),(R Z5887 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,Z6522,Z2700,Z2700⟩,⟨Z3616,(R Z7224 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3864,Z7568,(R u84 Z186 84)⟩,⟨Z1082,Z5511,Z1082,Z1082⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z6084 u108 108),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u127 Z3050 127),Z6713,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4877,Z7747,(R u88 Z393 88)⟩,⟨Z1321,(R Z5655 u96 96),Z1321,Z1321⟩,⟨(R u12 Z2260 12),(R Z6210 u82 82),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u63 Z3238 63),Z6889,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z643,(R Z5160 u102 102),Z643,Z643⟩,⟨Z1495,(R Z5780 u120 120),Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z6411,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,(R Z7052 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5372 u86 86) u96 96),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u106 Z1753 106),Z5970,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R Z6555 u110 110),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120)⟩,⟨Z3654,(R Z7248 u82 82),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R Z7256 u82 82),(R u1 Z5 1)⟩,⟨(R u15 (R u12 Z764 12) 15),(R (R Z5379 u86 86) u120 120),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1786,Z5983,Z1786,Z1786⟩,⟨(R u63 Z2811 63),Z6566,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3879,(R Z7583 u108 108),(R u1 Z207 1)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5519,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R Z1999 u40 40),Z6091,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3062 127),Z6720,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4894,Z7767,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1333,(R Z5662 u96 96),Z1333,Z1333⟩,⟨Z2300,(R (R Z6219 u82 82) u110 110),Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R Z6905 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5166,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1501,Z5785,Z1501,Z1501⟩,⟨(R u113 Z2535 113),Z6420,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,Z7074,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,Z7299,(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R Z5406 u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1818,(R Z6010 u108 108),Z1818,Z1818⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6598,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z261,(R (R Z4302 u86 86) u120 120),(R Z7638 u108 108),Z261⟩,⟨Z1238,(R Z5541 u96 96),Z1238,Z1238⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z6123,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨Z3108,(R Z6754 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),(R Z5091 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R Z5712 u96 96),Z1376,Z1376⟩,⟨Z2356,Z6254,Z2356,Z2356⟩,⟨Z3264,Z6938,Z3264,Z3264⟩⟩,⟨⟨Z693,Z5192,Z693,Z693⟩,⟨Z1517,(R (R Z5811 u102 102) u120 120),Z1517,Z1517⟩,⟨Z2594,Z6456,Z2594,Z2594⟩,⟨Z3500,Z7119,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z7426,Z88⟩,⟨Z969,Z5433,Z969,Z969⟩,⟨(R u104 Z1850 104),(R Z6036 u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2966,Z6628,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z302 15),Z4760,Z7666,(R u15 Z302 15)⟩,⟨Z1287,Z5575,Z1287,Z1287⟩,⟨(R u106 Z2182 106),(R Z6151 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3138 63),(R Z6814 u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z524 15),Z5125,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u12 Z1404 12),(R Z5738 u96 96),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6298,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3319,Z6979,Z3319,Z3319⟩⟩,⟨⟨(R Z722 u110 110),(R Z5335 u86 86),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5858,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2664,Z6496,Z2664,Z2664⟩,⟨Z3566,(R Z7190 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,Z7453,(R u65 Z130 65)⟩,⟨Z1044,(R (R Z5478 u102 102) u120 120),Z1044,Z1044⟩,⟨Z1911,Z6066,Z1911,Z1911⟩,⟨(R u106 Z3007 106),(R Z6686 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z364,(R Z4840 u102 102),(R (R Z7723 u108 108) u110 110),Z364⟩,⟨Z1303,(R Z5614 u120 120),Z1303,Z1303⟩,⟨Z2235,(R Z6186 u82 82),Z2235,Z2235⟩,⟨(R Z3202 u54 54),Z6847,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u12 Z587 12),(R Z5147 u96 96),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1469,(R Z5759 u102 102),Z1469,Z1469⟩,⟨(R u49 Z2511 49),(R Z6332 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R (R Z7027 u108 108) u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),(R Z5359 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5943,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6536,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3632,(R Z7230 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R (R Z7267 u82 82) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R (R Z5384 u86 86) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1791,Z5990,Z1791,Z1791⟩,⟨(R u63 Z2826 63),Z6571,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R Z7600 u108 108),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),Z5528,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2006 104),Z6100,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3079,(R Z6726 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z415 1),(R Z5075 u86 86),(R Z7793 u110 110),(R u1 Z415 1)⟩,⟨(R Z1339 u82 82),(R Z5674 u102 102),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2316,(R Z6224 u82 82),Z2316,Z2316⟩,⟨(R u127 Z3251 127),(R (R Z6912 u82 82) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5179,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,(R Z5791 u102 102),Z1505,Z1505⟩,⟨(R u49 Z2543 49),(R Z6432 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,Z7097,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7338 u108 108),(R u1 Z41 1)⟩,⟨Z889,(R (R Z5412 u86 86) u120 120),Z889,Z889⟩,⟨Z1826,(R Z6016 u110 110),Z1826,Z1826⟩,⟨(R u49 Z2927 49),Z6607,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z268,Z4566,Z7643,Z268⟩,⟨Z1257,(R Z5548 u120 120),Z1257,Z1257⟩,⟨(R Z2105 u42 42),Z6130,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3118 u108 108),(R Z6761 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u106 Z492 106),Z5101,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1387,(R Z5716 u96 96),Z1387,Z1387⟩,⟨Z2363,Z6260,Z2363,Z2363⟩,⟨(R u63 Z3268 63),Z6959,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z697,(R (R Z5316 u86 86) u96 96),Z697,Z697⟩,⟨Z1522,(R (R Z5815 u102 102) u120 120),Z1522,Z1522⟩,⟨(R u49 Z2598 49),(R Z6474 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3521,Z7125,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,Z7431,(R u1 Z101 1)⟩,⟨(R u84 Z1004 84),Z5444,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1857 104),Z6042,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2989 u42 42),(R Z6659 u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4788 u86 86) u96 96),(R Z7681 u108 108),(R u15 Z317 15)⟩,⟨Z1291,Z5580,Z1291,Z1291⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6156 u110 110),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3153 127),Z6819,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5130,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u12 Z1413 12),(R Z5745 u96 96),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6310,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R Z6987 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),(R Z5339 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5864,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2681,Z6504,Z2681,Z2681⟩,⟨Z3578,(R (R Z7197 u82 82) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3847,(R Z7464 u110 110),(R u12 Z152 12)⟩,⟨Z1064,Z5497,Z1064,Z1064⟩,⟨(R Z1920 u102 102),Z6071,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3013,(R Z6691 u110 110),Z3013,Z3013⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4859 u102 102),(R Z7729 u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨Z1307,(R Z5623 u102 102),Z1307,Z1307⟩,⟨(R Z2240 u108 108),(R Z6195 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u118 Z3214 118),(R Z6859 u110 110),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u12 Z591 12),Z5152,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1479,Z5764,Z1479,Z1479⟩,⟨(R u49 Z2517 49),Z6340,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3399,(R Z7033 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5363 u86 86) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z6546,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R Z7237 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R (R Z7284 u82 82) u108 108),(R u65 Z24 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5388 u86 86) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1800,Z5995,Z1800,Z1800⟩,⟨(R u127 Z2850 127),(R Z6582 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4127 u86 86),Z7611,(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R Z5532 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2061 104),Z6106,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3087,Z6735,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5079 u86 86) u102 102),(R (R Z7843 u108 108) u110 110),(R u1 Z426 1)⟩,⟨Z1355,(R Z5699 u120 120),Z1355,Z1355⟩,⟨(R Z2342 u110 110),Z6234,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3255 127),Z6917,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z677,(R Z5184 u120 120),Z677,Z677⟩,⟨Z1509,(R Z5802 u102 102),Z1509,Z1509⟩,⟨(R u49 Z2550 49),Z6439,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,Z7108,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,(R Z7358 u110 110),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R (R Z5416 u86 86) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1833,Z6026,Z1833,Z1833⟩,⟨(R u113 Z2946 113),(R Z6612 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z284,(R Z4578 u120 120),Z7649,Z284⟩,⟨Z1264,(R Z5554 u102 102),Z1264,Z1264⟩,⟨(R u106 Z2112 106),Z6135,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3122 u108 108),Z6783,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 Z504 106),(R Z5106 u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1392,(R (R Z5721 u96 96) u102 102),Z1392,Z1392⟩,⟨(R Z2370 u42 42),(R Z6274 u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3272 63),(R Z6967 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z708,(R Z5325 u86 86),Z708,Z708⟩,⟨Z1545,Z5828,Z1545,Z1545⟩,⟨(R u113 Z2623 113),(R Z6480 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3533,(R Z7166 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R Z7440 u110 110),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5460 u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1873,Z6052,Z1873,Z1873⟩,⟨(R u106 Z2994 106),Z6670,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4795 u86 86),(R Z7692 u108 108),(R u79 Z335 79)⟩,⟨Z1295,(R Z5584 u120 120),Z1295,Z1295⟩,⟨Z2191,Z6166,Z2191,Z2191⟩,⟨(R u127 Z3164 127),Z6828,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u12 Z577 12),(R Z5138 u96 96),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u84 Z1435 84),(R (R Z5750 u96 96) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2467,Z6315,Z2467,Z2467⟩,⟨Z3352,Z6992,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z735 15),(R Z5348 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),(R Z5870 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2688 84),(R Z6518 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3613,(R Z7216 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3860,(R Z7480 u108 108),(R u84 Z177 84)⟩,⟨(R Z1074 u86 86),Z5505,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1931,Z6080,Z1931,Z1931⟩,⟨(R u63 Z3037 63),(R Z6700 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4871 u102 102),Z7740,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1317,(R Z5650 u120 120),Z1317,Z1317⟩,⟨(R u12 Z2251 12),(R Z6202 u82 82),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 Z3232 63),(R Z6880 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5156,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,(R Z5776 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6406,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z7042 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5369 u86 86) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1736 u42 42),(R Z5964 u82 82),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2745 113),(R Z6551 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,(R (R Z7244 u82 82) u110 110),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7291 u82 82),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5394 u86 86) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1813,Z6000,Z1813,Z1813⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6588 u110 110),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z244,(R Z4259 u86 86),(R Z7627 u110 110),Z244⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5537 u96 96),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z6118,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨Z3096,(R Z6749 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z441 65),(R Z5084 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5704,Z1369,Z1369⟩,⟨Z2347,Z6246,Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z6927 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z689,Z5188,Z689,Z689⟩,⟨Z1513,(R Z5807 u102 102),Z1513,Z1513⟩,⟨(R u113 Z2570 113),Z6447,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3493,(R Z7114 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7422,(R u65 Z66 65)⟩,⟨(R u84 Z948 84),Z5426,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1844 u40 40),Z6031,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2955 113),Z6619,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4752 u86 86),Z7657,(R (R Z297 u86 86) u102 102)⟩,⟨Z1282,(R Z5558 u102 102),Z1282,Z1282⟩,⟨Z2135,Z6146,Z2135,Z2135⟩,⟨(R u63 Z3126 63),Z6790,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z5113,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1397 12),(R Z5726 u96 96),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2374 u42 42),Z6282,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3293 127),Z6974,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z718,(R (R Z5329 u86 86) u96 96),Z718,Z718⟩,⟨(R (R Z1550 u86 86) u96 96),Z5853,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),Z6490,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R Z7177 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,Z7445,(R u65 Z126 65)⟩,⟨Z1023,Z5467,Z1023,Z1023⟩,⟨Z1893,Z6058,Z1893,Z1893⟩,⟨(R u106 Z3003 106),(R (R Z6676 u108 108) u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4822,(R Z7707 u108 108),(R u79 Z344 79)⟩,⟨Z1299,(R Z5603 u96 96),Z1299,Z1299⟩,⟨Z2214,(R Z6174 u82 82),Z2214,Z2214⟩,⟨Z3196,Z6839,Z3196,Z3196⟩⟩,⟨⟨(R u12 Z582 12),(R Z5143 u96 96),(R u12 Z582 12),(R u12 Z582 12)⟩,⟨Z1456,(R Z5755 u102 102),Z1456,Z1456⟩,⟨(R Z2479 u40 40),Z6326,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3372,Z7006,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5352 u86 86) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5890,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2712 49),Z6524,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3617,(R Z7226 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3866,(R Z7573 u108 108),(R Z189 u76 76)⟩,⟨Z1084,(R Z5512 u102 102),Z1084,Z1084⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z6086 u110 110),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u127 Z3051 127),(R Z6714 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4879,(R (R Z7759 u108 108) u110 110),(R u104 Z394 104)⟩,⟨Z1324,(R Z5657 u96 96),Z1324,Z1324⟩,⟨(R u12 Z2261 12),(R Z6212 u82 82),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u63 Z3239 63),Z6890,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5161 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,Z5781,Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6412,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3439,Z7057,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5373 u86 86) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1761 u102 102),Z5978,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R Z6556 u110 110),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120)⟩,⟨Z3658,(R Z7249 u82 82),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R (R Z7260 u82 82) u108 108),(R u1 Z9 1)⟩,⟨(R u15 (R u12 Z765 12) 15),(R Z5380 u86 86),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1787,Z5984,Z1787,Z1787⟩,⟨(R u63 Z2814 63),Z6567,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3880,Z7587,(R u1 Z211 1)⟩,⟨Z1129,(R Z5521 u96 96),Z1129,Z1129⟩,⟨(R Z2001 u40 40),Z6092,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3063 127),Z6721,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4899,(R (R Z7787 u108 108) u110 110),Z406⟩,⟨(R Z1335 u82 82),(R Z5663 u102 102),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2303,(R (R Z6220 u82 82) u110 110),Z2303,Z2303⟩,⟨(R u127 Z3248 127),(R Z6906 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5168,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1502,(R Z5786 u120 120),Z1502,Z1502⟩,⟨(R u113 Z2536 113),Z6426,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,Z7081,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R Z7302 u108 108),(R u1 Z38 1)⟩,⟨(R Z886 u20 20),(R Z5408 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1820,(R Z6011 u108 108),Z1820,Z1820⟩,⟨Z2912,Z6599,Z2912,Z2912⟩⟩,⟨⟨Z262,(R Z4307 u86 86),(R Z7639 u110 110),Z262⟩,⟨Z1241,Z5543,Z1241,Z1241⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨Z3110,(R Z6755 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z459,(R Z5093 u102 102),Z459,Z459⟩,⟨Z1377,(R Z5713 u96 96),Z1377,Z1377⟩,⟨Z2357,Z6255,Z2357,Z2357⟩,⟨(R u63 Z3265 63),(R Z6941 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z694,(R Z5313 u86 86),Z694,Z694⟩,⟨Z1518,(R Z5812 u102 102),Z1518,Z1518⟩,⟨(R u49 Z2595 49),Z6458,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3505,Z7120,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,Z7428,(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5439,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z1851 104),Z6038,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2986 u42 42),(R Z6654 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),Z4764,(R Z7673 u108 108),(R u15 Z305 15)⟩,⟨Z1288,Z5577,Z1288,Z1288⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6152 u108 108),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u63 Z3140 63),Z6815,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5127 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u12 Z1406 12),(R Z5739 u96 96),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6300,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,Z6981,Z3320,Z3320⟩⟩,⟨⟨(R Z723 u110 110),(R Z5336 u86 86),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5859,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2669 u20 20),Z6498,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3568,(R Z7191 u82 82),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z139,Z3832,Z7458,Z139⟩,⟨Z1046,Z5483,Z1046,Z1046⟩,⟨Z1912,Z6067,Z1912,Z1912⟩,⟨(R u106 Z3008 106),(R Z6687 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4849 u96 96),(R Z7724 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,Z5615,Z1304,Z1304⟩,⟨(R Z2236 u108 108),(R Z6190 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3203 u54 54),(R Z6851 u108 108),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u12 Z588 12),(R Z5148 u102 102),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1470,(R Z5760 u102 102),Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R Z6336 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3394,(R Z7028 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5360 u86 86) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5950,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6538,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3633,(R (R Z7233 u82 82) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R (R Z7268 u82 82) u110 110),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R Z5385 u86 86) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1796,Z5991,Z1796,Z1796⟩,⟨(R u127 Z2846 127),Z6572,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R Z7601 u110 110),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R Z5529 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2009 104),(R Z6102 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3082,Z6728,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z420 1),(R Z5076 u86 86),Z7795,(R u1 Z420 1)⟩,⟨(R Z1340 u82 82),(R Z5676 u102 102),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2318,(R Z6230 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R (R Z6913 u82 82) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,Z5181,Z669,Z669⟩,⟨Z1506,(R Z5792 u102 102),Z1506,Z1506⟩,⟨(R u49 Z2544 49),(R Z6434 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,(R Z7102 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7343,(R u1 Z42 1)⟩,⟨Z917,(R Z5413 u86 86),Z917,Z917⟩,⟨Z1827,Z6018,Z1827,Z1827⟩,⟨(R u49 Z2932 49),Z6608,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z270,Z4568,Z7644,Z270⟩,⟨Z1259,Z5549,Z1259,Z1259⟩,⟨(R Z2107 u42 42),Z6131,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3119,(R Z6763 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u106 Z495 106),Z5102,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1388,(R (R Z5717 u96 96) u102 102),Z1388,Z1388⟩,⟨Z2364,Z6264,Z2364,Z2364⟩,⟨(R u63 Z3269 63),Z6960,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,(R Z5317 u86 86),Z702,Z702⟩,⟨Z1532,Z5823,Z1532,Z1532⟩,⟨(R u49 Z2610 49),(R Z6476 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,Z7127,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,Z7433,(R u1 Z102 1)⟩,⟨(R u84 Z1005 84),(R Z5454 u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u104 Z1863 104),Z6043,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2990 u42 42),(R Z6660 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4789 u86 86),(R Z7682 u110 110),(R u15 Z320 15)⟩,⟨Z1292,(R Z5581 u120 120),Z1292,Z1292⟩,⟨(R (R u106 Z2187 106) u110 110),Z6158,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3154 127),Z6820,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5134,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1422 84),(R (R Z5747 u96 96) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6311,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R Z6988 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z730 15),(R Z5340 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5865,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2682 84),Z6512,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3589,(R (R Z7198 u82 82) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3848,Z7465,(R u12 Z159 12)⟩,⟨(R Z1070 u86 86),(R Z5500 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1922 u102 102),Z6072,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3018,(R Z6692 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z382 88),Z4862,Z7731,(R u88 Z382 88)⟩,⟨Z1308,Z5627,Z1308,Z1308⟩,⟨Z2248,(R Z6196 u82 82),Z2248,Z2248⟩,⟨(R u118 Z3218 118),(R (R Z6874 u108 108) u110 110),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z618,Z5153,Z618,Z618⟩,⟨Z1480,Z5766,Z1480,Z1480⟩,⟨(R u49 Z2518 49),Z6346,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,Z7035,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5364 u86 86) u96 96) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1733 u42 42),Z5958,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2739 113),Z6547,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,(R Z7238 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R (R Z7286 u82 82) u108 108),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5389 u86 86) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,Z5996,Z1808,Z1808⟩,⟨(R u127 Z2852 127),(R Z6583 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4150,(R (R Z7623 u108 108) u110 110),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R (R Z5533 u96 96) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2063 104),Z6110,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3088,Z6736,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z434 65),(R Z5080 u86 86),(R (R Z7845 u108 108) u110 110),(R u65 Z434 65)⟩,⟨Z1356,Z5700,Z1356,Z1356⟩,⟨(R Z2343 u110 110),Z6236,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3256 127),Z6920,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z679,Z5185,Z679,Z679⟩,⟨Z1510,(R Z5803 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2551 49),Z6440,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,Z7109,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,Z7359,(R u65 Z62 65)⟩,⟨(R Z939 u20 20),(R Z5420 u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1834,Z6027,Z1834,Z1834⟩,⟨(R u113 Z2947 113),(R Z6614 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4579 u120 120),Z7651,(R Z294 u86 86)⟩,⟨Z1265,(R Z5555 u102 102),Z1265,Z1265⟩,⟨(R u106 Z2113 106),Z6138,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3123 u108 108),Z6784,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u106 Z505 106),Z5110,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1393,(R (R (R Z5722 u96 96) u102 102) u120 120),Z1393,Z1393⟩,⟨(R Z2371 u42 42),(R Z6276 u108 108),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3273 63),Z6970,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z709,(R Z5326 u86 86),Z709,Z709⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5829 u120 120),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2624 113),Z6482,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,(R Z7169 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,Z7441,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5462 u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1875,Z6054,Z1875,Z1875⟩,⟨Z2995,Z6672,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4796 u86 86) u120 120),(R Z7693 u110 110),(R u79 Z340 79)⟩,⟨Z1296,Z5586,Z1296,Z1296⟩,⟨Z2197,Z6168,Z2197,Z2197⟩,⟨(R u127 Z3165 127),Z6829,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5139 u96 96) u102 102),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5751 u96 96) u120 120),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2476 u40 40),Z6316,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3353,(R Z6996 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5349 u86 86) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1629,Z5875,Z1629,Z1629⟩,⟨(R u84 Z2693 84),(R Z6519 u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3614,(R Z7217 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3861,(R Z7485 u110 110),(R u84 Z179 84)⟩,⟨Z1075,Z5509,Z1075,Z1075⟩,⟨Z1933,(R Z6082 u108 108),Z1933,Z1933⟩,⟨(R u127 Z3045 127),Z6706,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4873 u102 102) u120 120),(R Z7743 u108 108),(R u88 Z391 88)⟩,⟨Z1318,(R Z5653 u96 96),Z1318,Z1318⟩,⟨(R u12 Z2252 12),(R Z6203 u82 82),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u63 Z3234 63),Z6882,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z5157 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1491,Z5777,Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z6408,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,(R Z7043 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5370 u86 86) u96 96) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1737 u42 42),Z5966,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),(R Z6552 u108 108),(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩,⟨Z3647,(R Z7245 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3721,Z7295,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5395 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1814,Z6006,Z1814,Z1814⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6590,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z247,(R Z4263 u86 86),(R Z7629 u110 110),Z247⟩,⟨(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R Z5538 u96 96),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z6119,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z3099,(R Z6751 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5085 u86 86) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5707,Z1370,Z1370⟩,⟨Z2350,Z6248,Z2350,Z2350⟩,⟨(R u127 Z3260 127),Z6929,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z690,Z5189,Z690,Z690⟩,⟨Z1514,(R (R Z5808 u102 102) u120 120),Z1514,Z1514⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6448,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3495,Z7115,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,Z7423,(R u65 Z68 65)⟩,⟨(R u84 Z949 84),Z5427,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z1845 104),Z6032,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2956 113),Z6620,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4754,(R Z7662 u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1283,Z5564,Z1283,Z1283⟩,⟨(R u106 Z2170 106),Z6147,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3127 63),Z6806,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5114,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1398,(R Z5727 u96 96),Z1398,Z1398⟩,⟨Z2401,Z6284,Z2401,Z2401⟩,⟨(R u127 Z3296 127),Z6976,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z5330 u86 86),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1551 u86 86),Z5855,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2635 113),Z6492,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3555,(R (R Z7183 u82 82) u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R Z7448 u108 108),(R u65 Z127 65)⟩,⟨Z1025,Z5471,Z1025,Z1025⟩,⟨Z1894,Z6062,Z1894,Z1894⟩,⟨Z3004,(R Z6678 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z346 79),Z4824,(R Z7708 u110 110),(R u79 Z346 79)⟩,⟨Z1300,(R Z5604 u96 96),Z1300,Z1300⟩,⟨Z2229,(R Z6176 u82 82),Z2229,Z2229⟩,⟨(R Z3199 u54 54),Z6840,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u12 Z583 12),(R Z5144 u96 96),(R u12 Z583 12),(R u12 Z583 12)⟩,⟨Z1464,(R Z5756 u102 102),Z1464,Z1464⟩,⟨(R (R Z2503 u108 108) u110 110),Z6328,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3375,(R Z7011 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z743 79),(R Z5353 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5915,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),Z6530,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3618,(R Z7227 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3868,Z7577,(R u1 Z199 1)⟩,⟨Z1093,Z5516,Z1093,Z1093⟩,⟨Z1977,(R Z6087 u110 110),Z1977,Z1977⟩,⟨(R u127 Z3056 127),Z6716,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4889,(R Z7760 u108 108),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1326,(R Z5659 u96 96),Z1326,Z1326⟩,⟨(R u12 Z2262 12),(R (R Z6214 u82 82) u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u63 Z3241 63),(R Z6896 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5162 u102 102) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,Z5782,Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6414,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3441,Z7067,Z3441,Z3441⟩⟩,⟨⟨(R u15 Z761 15),(R Z5374 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,Z5979,Z1765,Z1765⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6558,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩,⟨Z3661,(R (R Z7252 u82 82) u108 108),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30274 ok30274)
