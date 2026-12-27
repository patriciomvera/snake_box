import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s33199 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359067) (lf 7674728341350577111096) (lf 155653)) (node (lf 8486322024707295297670) (lf 9150539918246993887276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435877294091) (lf 1099000915631702052) (lf 43435877294091) (lf 43435877294091)) (node (lf 15772246187) (lf 6789167508031340363788) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 13087637548) (lf 9003056057440805912656) (lf 1138699)) (node (lf 33538393350181) (lf 116560447045686) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132995510293) (lf 882810542271004722) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028069) (lf 7674647256766074994708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312403) (lf 131951865233436) (lf 10537312403) (lf 10537312403)) (node (lf 64325524332597) (lf 1117024657037197390) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398229021) (lf 945864786217418822) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025499227422780) (lf 7305739405685070168100) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 990895282651824268) (lf 954855485617045544) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 68723570860085) (lf 1004417075508805644) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 7674593206973476683784) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 7674728333653995716650) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3285391) (lf 9002956965054864048184) (lf 1335443)) (node (lf 57728185999397) (lf 7822239238048180518958) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688525) (lf 1004418176765280294) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 6936804511016068513804) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997285959254020) (lf 1597518) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941189349415) (lf 14227767372) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416773) (lf 860290895269298232) (lf 16443416773) (lf 16443416773)) (node (lf 16712130791) (lf 8117450179329202356244) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 9298122869240100470812) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 1004392885984198664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 1004423677142073424) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 8560181053094384680996) (lf 1007727) (lf 1007727))) (node (node (lf 999903581216882830) (lf 9298113868637915480104) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1135011022429847708) (lf 122605479002132) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16443547845) (lf 8560090965708674318344) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 891816085010481200) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 8560235109484052758588) (lf 11074084997)) (node (lf 828755251310133384) (lf 100060658843700) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6510223437) (lf 891817740988891178) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 8560199054298754662412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222791) (lf 981902372551442467) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688745) (lf 123159664394326) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711868629) (lf 882810542942093372) (lf 16711868629) (lf 16711868629)) (node (lf 16712130793) (lf 6936723459416915230756) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361555) (lf 783718699239850024) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136297) (lf 909832137216704520) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 5460866824533992112136) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 7674674288259443916838) (lf 1958079) (lf 1958079))) (node (node (lf 88255274414894044026257412) (lf 94563234906156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 1004418175557320724) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424565) (lf 936859778536783920) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 981870486713819164) (lf 8560235113882099269700) (lf 11208351879)) (node (lf 129204361732267) (lf 116553870311476) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953375891) (lf 107764957872176) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 8117315071340380995604) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 783712102304301084) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620322978) (lf 1117009263874179148) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139035) (lf 909834889686761540) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 828752495148138532) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 7896026211044618059816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393267) (lf 860278797688422412) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 9002677715489687502856) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 846770192460939306) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952419553314) (lf 117659287601196) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 126457193447558) (lf 1004406082002976804) (lf 126457193447558) (lf 126457193447558)) (node (lf 1117024664621465828) (lf 666609713886167052) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162443) (lf 7674692309255023198258) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 9002893914660080746552) (lf 1106053)) (node (lf 22542605918217) (lf 8265123224305089069100) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 1004400584578973734) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980517093) (lf 7674611223571009454092) (lf 16980517093) (lf 16980517093))) (node (node (lf 9597722763) (lf 13087653934) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 136351656640566) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832804051) (lf 909832140035276850) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040563618513108) (lf 7231952420594004721684) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408773) (lf 954848888547278876) (lf 14295408773) (lf 14295408773)) (node (lf 33538661720085) (lf 9150666041026793046100) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555767837) (lf 1044943978019749958) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598973) (lf 7231970443788607258660) (lf 16980598973) (lf 16980598973))) (node (node (lf 221207) (lf 1080956277062467624) (lf 221207) (lf 221207)) (node (lf 68723570810925) (lf 1004423672578670604) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047258181) (lf 6936741458422261956616) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 8560226092389193351210) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3482023) (lf 7674728343549600366652) (lf 872488965)) (node (lf 57727649128457) (lf 11677581358) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132458639373) (lf 1044957720237375526) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 8117396131735627300876) (lf 16175194287) (lf 16175194287))) (node (node (lf 11610988683) (lf 14362894422) (lf 11610988683) (lf 11610988683)) (node (lf 61026049810471) (lf 16107044940) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330671253) (lf 891817741928415288) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 9002902902068126203924) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416376969) (lf 774711498374479912) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669479) (lf 1004396184519131144) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053717661) (lf 990907379560972370) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105591) (lf 8560226089090658467876) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 8265123222106065813544) (lf 352291) (lf 352291)) (node (lf 516143) (lf 1004403881905946644) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 7305739390291907379208) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 1098981670956531760) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 7674737355146901635140) (lf 13221601413)) (node (lf 1044936279962452104) (lf 102259682132020) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16175079633) (lf 936853737262678058) (lf 16175079633) (lf 16175079633)) (node (lf 141303419314385) (lf 9003001976861882023948) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14026907785) (lf 756690504405811228) (lf 14026907785) (lf 14026907785)) (node (lf 1369155862660481064) (lf 131956025983066) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 2040023) (lf 1004413780195098684) (lf 2040023) (lf 2040023)) (node (lf 141303956283577) (lf 8117315080136474017828) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627475) (lf 837761893560385576) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297257) (lf 945860934235734024) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695248) (lf 7231754255613330292744) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067569) (lf 7674728331454972461094) (lf 8658067569) (lf 8658067569))) (node (node (lf 774711505958748292) (lf 1008900880973856812) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115943859833552900) (lf 1044957719029415956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8121098345) (lf 9002893888271801679880) (lf 8121098345) (lf 8121098345)) (node (lf 3359035) (lf 990906273405468720) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 837761900606865448) (lf 9003056050843736145988) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 117653516173364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043744303020015894674) (lf 122609103093808) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 828743699055116308) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 85767141883932) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286643) (lf 1135024762163740748) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675162) (lf 945863686705791044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 990882084149395492) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 102265856147496) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816351084699) (lf 860285394758287372) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 6567779555349635563528) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 1044928579018031146) (lf 3293443) (lf 3293443))) (node (node (lf 96218610196615) (lf 136350985551916) (lf 96218610196615) (lf 96218610196615)) (node (lf 4765294601) (lf 1004411579561197604) (lf 4765294601) (lf 4765294601)) (node (lf 1117024664621465768) (lf 738667307924226060) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359055) (lf 7674728338052042227762) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 8117477220718175928376) (lf 1597573)) (node (lf 57727649128487) (lf 819750793317351470) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860392116362) (lf 1004406082137194534) (lf 119860392116362) (lf 119860392116362)) (node (lf 138554573144292) (lf 882782497342357516) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 11476787339) (lf 131952334995508) (lf 11476787339) (lf 11476787339)) (node (lf 12684992683) (lf 116560715481146) (lf 12684992683) (lf 12684992683)) (node (lf 134705007206611) (lf 945860937054306354) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135041812513980628) (lf 9002839851673342902292) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237139) (lf 1080949679992700956) (lf 1237139) (lf 1237139)) (node (lf 93091568025198314593337380) (lf 9298167937122211463254) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995575837) (lf 1004417079669555274) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980549853) (lf 8117414159328276348964) (lf 16980549853) (lf 16980549853))) (node (node (lf 1269903) (lf 1008898681950814248) (lf 1269903) (lf 1269903)) (node (lf 103916399599773) (lf 1099000914021089292) (lf 103916399599773) (lf 103916399599773)) (node (lf 6778560549) (lf 8560054936911655288840) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1098976173398310960) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 9002893916859104002108) (lf 1409392645)) (node (lf 128104447402149) (lf 123156980039726) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465358) (lf 860285396771553322) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 7674692288364302270476) (lf 1974385) (lf 1974385))) (node (node (lf 11611119757) (lf 15033983072) (lf 11611119757) (lf 11611119757)) (node (lf 131403384938639) (lf 15033172046) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003847) (lf 1004417078461595704) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 8560235087493820203028) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220745) (lf 774711500119310376) (lf 1220745) (lf 1220745)) (node (lf 7010591510958326464662) (lf 1004400582565707784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520860) (lf 1098993770618060882) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 846767993437683750) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 783720896652492844) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1004410478975811604) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 7305757404690416893960) (lf 16577798375) (lf 16577798375)) (node (lf 3211569) (lf 945863679390810160) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 9002902928456405270596) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 14227767348) (lf 58827831877675) (lf 58827831877675)) (node (lf 63228026216531) (lf 1004423674591936554) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 6936714443421567451156) (lf 7852679219) (lf 7852679219))) (node (node (lf 13959807112) (lf 94568469331996) (lf 13959807112) (lf 13959807112)) (node (lf 63225878470707) (lf 136355548954736) (lf 63225878470707) (lf 63225878470707)) (node (lf 2040033) (lf 990896933999181884) (lf 2040033) (lf 2040033)) (node (lf 17249018089) (lf 6936741473815424745508) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698373275) (lf 954855485616848936) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 1044940126038065160) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450596896) (lf 6051198663690790535176) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969249) (lf 8560181054193896308774) (lf 8657969249) (lf 8657969249))) (node (node (lf 1026915284114751620) (lf 7822239236948668891180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 1004393987374891044) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 9002902895471056437256) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3547567) (lf 1044950569250865200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972292462395396) (lf 954855490918711336) (lf 8560235114981610897478) (lf 1188972292462395396)) (node (lf 8633913991695749628042) (lf 981902372551442484) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 127556167467056) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 936830091722620948) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 102265050841116) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 1135026961187029068) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555817045) (lf 1044942878508122180) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 6936777502612443775012) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 116559507521576) (lf 103914386137229) (lf 103914386137229)) (node (lf 7010609527555859234970) (lf 860290892316508172) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 7305649318299359805448) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 9002839863767970807850) (lf 3211529) (lf 3211529))) (node (node (lf 127004935774343) (lf 963864884029259820) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047094341) (lf 1004417077119418404) (lf 7047094341) (lf 7047094341)) (node (lf 1958123) (lf 7305649320498383061004) (lf 1958123) (lf 1958123)) (node (lf 3490127) (lf 7231970454783723536440) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 8117504242315940200504) (lf 1597575)) (node (lf 31339370061861) (lf 954858784151732270) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132727140427) (lf 1004413778718703654) (lf 51132727140427) (lf 51132727140427)) (node (lf 138554170441900) (lf 990868890009862156) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 13624500363) (lf 13087752250) (lf 13624500363) (lf 13624500363)) (node (lf 11611185293) (lf 138550948364346) (lf 11611185293) (lf 11611185293)) (node (lf 134704470319253) (lf 1044940128856637490) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147479) (lf 9002857866071852417044) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 8265096193911231774748) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 1004379691844468744) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 1044957722653294666) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345000124) (lf 7674728330355460833316) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564823) (lf 7896161319033439420456) (lf 1564823) (lf 1564823)) (node (lf 103916332482716) (lf 1004393986301149204) (lf 103916332482716) (lf 103916332482716)) (node (lf 15638241445) (lf 891787497708060680) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 936849882931986480) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 8117477222917199183932) (lf 4630683653)) (node (lf 101716168319113) (lf 95662746730542) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412365) (lf 860290894329774122) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577380161132323012656) (lf 7305793435686459179020) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1171595) (lf 16644595832) (lf 1171595) (lf 1171595)) (node (lf 1071961176664227982) (lf 123159530176596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650887) (lf 1044940129259290680) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164280) (lf 9003056024455457079316) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 8855211866882985787432) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 882810539452432392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1098999268176199772) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 6936777503711955402790) (lf 2023663) (lf 2023663))) (node (node (lf 88253503491431971867082756) (lf 8855220876281263800364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 1004413777510744084) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 8560136001704948105224) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 909835981346619440) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4765048839) (lf 89620667072540) (lf 8117504248913009967172) (lf 4765048839)) (node (lf 90068884532267570048622626) (lf 16107044916) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120410953392339) (lf 105015306240048) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 8560027921910960783380) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 783712100559470620) (lf 5570207763) (lf 5570207763)) (node (lf 133603213631667) (lf 963886874261880908) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 1098983325056270396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 8117333094534983532580) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537050976269) (lf 1080956277062271016) (lf 33537050976269) (lf 33537050976269)) (node (lf 67623924949035) (lf 860268902083624972) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 7305577260705321746440) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 8560226090190170095654) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628540153895) (lf 7822257251347178405932) (lf 56628540153895) (lf 56628540153895)) (node (lf 6912860231) (lf 1004400584444756004) (lf 6912860231) (lf 6912860231)) (node (lf 136905372803301) (lf 9002956938666584981512) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342661) (lf 6936804531906789441586) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122437) (lf 837764099630121004) (lf 8560280153176907939914) (lf 1122437)) (node (lf 26941055131661) (lf 1135026961187029044) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135158341) (lf 860288695843356722) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187076642734132) (lf 1098959680723877908) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10182981059645553156114) (lf 116558702215196) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 64324987412517) (lf 963886874261880910) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398294605) (lf 909835989198389318) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072701) (lf 8560090981101837107236) (lf 2072701) (lf 2072701))) (node (node (lf 846763051944411276) (lf 131952670539816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227823600260169882) (lf 891817738975625228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 9002749773083725561864) (lf 1990891) (lf 1990891)) (node (lf 3260685) (lf 8560136020396645777450) (lf 3260685) (lf 3260685))) (node (node (lf 6715398561535624495238) (lf 1116987273641558060) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1477224662940811272) (lf 1004423674189283364) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16040943819) (lf 9002749775282748817420) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 8560136028093227171896) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 7748515317645549535288) (lf 155655)) (node (lf 1384489) (lf 9298113870836938735660) (lf 1384489) (lf 1384489)) (node (lf 58829979623499) (lf 860280998456541222) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980517099) (lf 6936741460621285212172) (lf 16980517099) (lf 16980517099))) (node (node (lf 2885787659) (lf 1008900885470511148) (lf 9003002015344788996178) (lf 2885787659)) (node (lf 26941055082509) (lf 117659958689846) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327672045589) (lf 1004410480989077554) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028053) (lf 8560090972305744085012) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408787) (lf 136349911810076) (lf 14295408787) (lf 14295408787)) (node (lf 31339638464533) (lf 8043744303011894837332) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605853) (lf 1004418178912763974) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025498824769596) (lf 7674674287159932289060) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270363) (lf 963862685006004264) (lf 270363) (lf 270363)) (node (lf 33539064438813) (lf 945860934504169484) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 8117315064743311228936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 8560172049193664806954) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3375473) (lf 8560280143281303289912) (lf 1597587)) (node (lf 57727112224777) (lf 9150404811357684154414) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132727140421) (lf 990896932522786854) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 7231952416195958210572) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797121270128132100) (lf 14228414548) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 14362001484) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295802005) (lf 1004406083345154104) (lf 14295802005) (lf 14295802005)) (node (lf 16712130775) (lf 8560172037099036901396) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659209) (lf 8265123215508996046876) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957927) (lf 860278797419986952) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218709) (lf 1044957723055947856) (lf 139103322218709) (lf 139103322218709)) (node (lf 974959) (lf 9002902910864219226148) (lf 974959) (lf 974959))) (node (node (lf 6509830173) (lf 8265105207707556298792) (lf 6509830173) (lf 6509830173)) (node (lf 138551150084252) (lf 860285395295158292) (lf 138551150084252) (lf 138551150084252)) (node (lf 16443547813) (lf 9002812823478508863496) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 936852081955274800) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 8560280145480326545468) (lf 13221568645)) (node (lf 1044936279962468516) (lf 954863182198259764) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7583965261) (lf 1004411579963850794) (lf 7583965261) (lf 7583965261)) (node (lf 17248952553) (lf 8560226075896518934540) (lf 17248952553) (lf 17248952553))) (node (node (lf 9597722761) (lf 6346436651858344083484) (lf 9597722761) (lf 9597722761)) (node (lf 62125695672361) (lf 131955757547606) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761493) (lf 1004410481660166204) (lf 1761493) (lf 1761493)) (node (lf 136905775456441) (lf 7231871364596804927524) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 8264925063722461151272) (lf 10537361547) (lf 10537361547)) (node (lf 66524279119913) (lf 1004413776705437704) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827035) (lf 6051162634893771505672) (lf 1827035) (lf 1827035)) (node (lf 1827007) (lf 8560118003799113007142) (lf 1827007) (lf 1827007))) (node (node (lf 95119098552453) (lf 954857684640104492) (lf 95119098552453) (lf 95119098552453)) (node (lf 5704884293) (lf 990896931314827284) (lf 5704884293) (lf 5704884293)) (node (lf 1908841) (lf 7748515291257270468616) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 990902974870536240) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 774711505823563816) (lf 9002956971651933814852) (lf 13355835527)) (node (lf 102815948431499) (lf 117653516156980) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092909203) (lf 122608700391472) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 9002758786880050085908) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 819740897712701468) (lf 14161191059) (lf 14161191059)) (node (lf 1089971177395601554) (lf 1135023662652096588) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855771) (lf 1004413780731969604) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 846766893926055972) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 8264961092519480180776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399583387) (lf 1004393985764278284) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 6125057697579801018376) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 882798990016774186) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 119858310889516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 882810541331480612) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579048063144) (lf 6936642381429482881036) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244363) (lf 8560136024794692288562) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 7674737348549831868472) (lf 1138821)) (node (lf 57727112241189) (lf 9298140892434703007788) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 860288695038050342) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175112365) (lf 8560054939110678544396) (lf 16175112365) (lf 16175112365))) (node (node (lf 10403029131) (lf 102265520603188) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 138550679928886) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916741) (lf 1004413779524010034) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982863588) (lf 7674674278363839266836) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 117108525670533) (lf 963856087936237596) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325524299813) (lf 8265123247394833252438) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057741) (lf 1044957722384859206) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050869) (lf 7305757420083579682852) (lf 17249050869) (lf 17249050869))) (node (node (lf 188431) (lf 1116985074618302504) (lf 188431) (lf 188431)) (node (lf 68723570810909) (lf 1044940126306500620) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258149) (lf 7231889363602151653384) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 9002947950159027896362) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 7748515319844572790844) (lf 1409359877)) (node (lf 57728185999369) (lf 116559910174766) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249052440094493458500) (lf 1098983323579875366) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943791) (lf 8560117989505461846028) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049483) (lf 14631067738) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943849737030778894) (lf 16643981388) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007206549) (lf 1004411580903374904) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 8117504222524730900500) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237129) (lf 6715389554328785485864) (lf 1237129) (lf 1237129)) (node (lf 100617327796375) (lf 105012487651336) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520916) (lf 1004423677276291154) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105583) (lf 9002947946860493013028) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 8855419032465845207080) (lf 417827) (lf 417827)) (node (lf 1564859) (lf 860290892853379092) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 7674674271766769500168) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 891820483057057840) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 7748524331441874059332) (lf 11074183301)) (node (lf 1400875) (lf 954865381221548084) (lf 1400875) (lf 1400875)) (node (lf 16107962577) (lf 945860936517435434) (lf 16107962577) (lf 16107962577)) (node (lf 1153054011731804368) (lf 738671705970737172) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9530605704) (lf 7822176177757792567324) (lf 9530605704) (lf 9530605704)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 1004417078730031164) (lf 16711950549) (lf 16711950549)) (node (lf 16712114409) (lf 8560036937906308562980) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111123) (lf 11274715176) (lf 14698111123) (lf 14698111123)) (node (lf 16711622839) (lf 1004418174752014344) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600452128) (lf 7305541231908302716936) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067553) (lf 7748515307749944885286) (lf 8658067553) (lf 8658067553))) (node (node (lf 1026915284316102818) (lf 1080958476085526572) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125358554259650) (lf 1098983322371915796) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528037642281) (lf 7453376393276635529224) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 1044949469739221040) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 11275624488) (lf 8117477228414757322822) (lf 7305658333200028598407)) (node (lf 8633913991695816810658) (lf 123151745400884) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929188018558074372242) (lf 114362027737136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 846758097833033748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 954848888547082268) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579237) (lf 1008926169741606988) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029609626) (lf 1004418178778546244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 1044925280483147812) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 837761894768394280) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260109995) (lf 1004400582834143244) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 6789140484234552836104) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 6936777505910978658346) (lf 3326211) (lf 3326211))) (node (node (lf 127005338443943) (lf 138550008840236) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094343) (lf 909832139095752740) (lf 7047094343) (lf 7047094343)) (node (lf 1117024664621449384) (lf 6789140486433576091660) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408207) (lf 9002893911361545863218) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 8560199078488010473528) (lf 1138823)) (node (lf 31338833174537) (lf 837765192095268910) (lf 31338833174537) (lf 31338833174537)) (node (lf 128656485138570) (lf 882810541465698342) (lf 128656485138570) (lf 128656485138570)) (node (lf 1135039063198040236) (lf 891789696731316236) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 13624270987) (lf 12215148598) (lf 13624270987) (lf 13624270987)) (node (lf 11611234445) (lf 119859250413626) (lf 11611234445) (lf 11611234445)) (node (lf 121510330785941) (lf 1004418177570586674) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982748884) (lf 7231970434992514236436) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1237127) (lf 1134992876326453276) (lf 1237127) (lf 1237127)) (node (lf 93091568025198314593337364) (lf 9150666047623862812768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718556701) (lf 1004418179181199434) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549821) (lf 8560136017098110894116) (lf 16980549821) (lf 16980549821))) (node (node (lf 1564827) (lf 1080956277062484008) (lf 1564827) (lf 1564827)) (node (lf 139100906021037) (lf 860277698713649172) (lf 139100906021037) (lf 139100906021037)) (node (lf 1908965) (lf 828737101985349640) (lf 1908965) (lf 1908965)) (node (lf 3195173) (lf 846777889042399280) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 7674737350748855124028) (lf 2483134469)) (node (lf 101716168335497) (lf 131953073193006) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929432590) (lf 1004400584847409194) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913457) (lf 7748479264659274694668) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 774704907278172292) (lf 16107462768) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 16107044942) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672278) (lf 945860937456959544) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 9002956945263654748180) (lf 2039929) (lf 2039929))) (node (node (lf 1515669) (lf 7822194198753371848744) (lf 1515669) (lf 1515669)) (node (lf 9076653869361651925158) (lf 860288693024784392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763703452) (lf 1099000918718709842) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056431) (lf 936839987327270950) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 95669054717996) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 891817739512496148) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 7674692286165279014920) (lf 15638257863) (lf 15638257863)) (node (lf 3244337) (lf 990899676335603760) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3506559) (lf 7674755369545411149892) (lf 1105927)) (node (lf 32438747488267) (lf 14362001460) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618214931) (lf 1044940128319766570) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 7231862348601457147924) (lf 7718199347) (lf 7718199347))) (node (node (lf 13959790728) (lf 774704902915325980) (lf 13959790728) (lf 13959790728)) (node (lf 92487031301390908245950482) (lf 116553870327884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136354475983060) (lf 1004423675799896124) (lf 136354475983060) (lf 136354475983060)) (node (lf 141303956185273) (lf 7231889378995314442276) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618171440365453450) (lf 963862685005807656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 1044957718224109576) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305041) (lf 6567707497755597504520) (lf 15101305041) (lf 15101305041)) (node (lf 17249050873) (lf 7674755353052736733222) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 860280998322323492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803303) (lf 8560199052099731406856) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178821) (lf 1098993765584617520) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 1008898686447255592) (lf 9003056051943247773766) (lf 1122439)) (node (lf 1417261) (lf 1008923970718318644) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 127558314950704) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389300) (lf 945837291111579668) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46732801187861) (lf 837755297698627612) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661834773) (lf 1117015860944044108) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555817037) (lf 1044957722250641476) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250171) (lf 7231925407792333471780) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 117659019165736) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150620029098) (lf 1004406080392364044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 7674584199774221926408) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 7231970447087142141994) (lf 3293449) (lf 3293449))) (node (node (lf 100617059360903) (lf 981879282807177260) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436383241) (lf 945860936114782244) (lf 5436383241) (lf 5436383241)) (node (lf 2056427) (lf 7674584201973245181964) (lf 2056427) (lf 2056427)) (node (lf 3162451) (lf 7305757431078695960632) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 8560226100085774745656) (lf 1204363)) (node (lf 26940786647049) (lf 1008901980485484590) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 936853736994242598) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573095084) (lf 1044912086343614476) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 1155085) (lf 1335372) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 981886979388571706) (lf 12684992653) (lf 12684992653)) (node (lf 14832804037) (lf 1044957721042681906) (lf 14832804037) (lf 14832804037)) (node (lf 8121147447) (lf 7305793440084505690132) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 9298113862040845713436) (lf 14429642899) (lf 14429642899)) (node (lf 30239992635415) (lf 860268901815189512) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977949) (lf 1098989372571549770) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 8560172045895129923620) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 8265096200508301541416) (lf 1826967) (lf 1826967)) (node (lf 138551150198956) (lf 860280997248581652) (lf 138551150198956) (lf 138551150198956)) (node (lf 2007269) (lf 936823494652854280) (lf 2007269) (lf 2007269)) (node (lf 3326245) (lf 1044936275599491120) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 8117504244514963456060) (lf 4630814725)) (node (lf 128105521160357) (lf 981880382318805038) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223439) (lf 1004406082405629994) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991730552880) (lf 8560172032700990390284) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1171591) (lf 16912769148) (lf 1171591) (lf 1171591)) (node (lf 8781505959233624260750) (lf 131955623329876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430036119) (lf 1044957721445335096) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259417144) (lf 6272640672762163413028) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959660571) (lf 9150359772062875484200) (lf 3959660571) (lf 3959660571)) (node (lf 1515577) (lf 1004410478170505224) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1099000919389798492) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 6936804525309719674918) (lf 2023647) (lf 2023647))) (node (node (lf 88255274414894044227608610) (lf 819749693805723692) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 936853735786283028) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 9002857859474782650376) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 936857579513495600) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597689991) (lf 837759151358033948) (lf 8560226106682844512324) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 16643981364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410819158163) (lf 105015708942384) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 9002749779680795328532) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 6862972507520915324956) (lf 5570453523) (lf 5570453523)) (node (lf 133602945163411) (lf 981901273039798348) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 1099000917242314812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 8560054952304818077732) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 1134999473396023336) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 1004384090159480844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 7748299118475156291592) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 9002947947960004640806) (lf 17248952545) (lf 17248952545))) (node (node (lf 30239724199943) (lf 11543347244) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834057990151) (lf 860288694903832612) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789388457) (lf 8560280116893024223240) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424585) (lf 7674674294856513683506) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11342520453) (lf 11543085091) (lf 9002956978249003581520) (lf 11342520453)) (node (lf 33538124898341) (lf 1080987063388209204) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734814781461) (lf 1004403883919212594) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 6936777493816350752788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981059645083369476) (lf 117658213859356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64324987412501) (lf 981902372551442510) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605909) (lf 1004413780866187334) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329235005) (lf 9002812838871671652388) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990878240020267148) (lf 136350717116456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548349) (lf 1004411577950584844) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 747672308155727880) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 9002857878166480322602) (lf 3293453) (lf 3293453))) (node (node (lf 8486322024707362447522) (lf 1008900880974069804) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1477237857751449608) (lf 1044940127917113380) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040943787) (lf 8117315066942334484492) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 9002857885863061717048) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286739) (lf 3473755) (lf 8117450199120411656248) (lf 286739)) (node (lf 26940786663461) (lf 8265105209906579554348) (lf 26940786663461) (lf 26940786663461)) (node (lf 50032947060747) (lf 105014500917286) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175161517) (lf 7231889365801174908940) (lf 16175161517) (lf 16175161517))) (node (node (lf 5033271307) (lf 1080958479508570156) (lf 9003056058540317540434) (lf 5033271307)) (node (lf 33538393350157) (lf 123157516910646) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327135043605) (lf 891817741525762098) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 9002812830075578630164) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537312389) (lf 138548935098396) (lf 10537312389) (lf 10537312389)) (node (lf 64325255864357) (lf 8265123246295321624660) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555767885) (lf 990900782491205702) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599029) (lf 8560118002699601379364) (lf 16980599029) (lf 16980599029))) (node (node (lf 270359) (lf 981877083783921704) (lf 270359) (lf 270359)) (node (lf 68723570860061) (lf 1004418175020449804) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 7674737340853250474026) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7305793462074738245692) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 7822257252446690033710) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388872717) (lf 1004423674323501094) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 7453313345080875483148) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017453136196747268) (lf 14228676692) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 61026184060967) (lf 14630469708) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443416725) (lf 882810542673657912) (lf 16443416725) (lf 16443416725)) (node (lf 16712130743) (lf 9002893894868871446548) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 9298140883638609985564) (lf 12416376981) (lf 12416376981)) (node (lf 135802102669491) (lf 1004393985495842824) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890928797) (lf 1098992671106433104) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457138689183988937637950) (lf 8560199067492894195748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 303139) (lf 9150548923247225389096) (lf 303139) (lf 303139)) (node (lf 516155) (lf 1004400583371014164) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 6936804508817045258248) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 990895278289027120) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 9003002003250161090620) (lf 10000375941)) (node (lf 1044928033423917192) (lf 1008906378532012084) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192781) (lf 909832139498405930) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175145169) (lf 9002947933666353479692) (lf 16175145169) (lf 16175145169))) (node (node (lf 14026924173) (lf 756690502795198492) (lf 14026924173) (lf 14026924173)) (node (lf 1369121227842879528) (lf 136353804124246) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711950551) (lf 891817742196850748) (lf 16711950551) (lf 16711950551)) (node (lf 16712130745) (lf 7453232293481722200100) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550643867) (lf 9297942731852075089960) (lf 12550643867) (lf 12550643867)) (node (lf 11511308765289750364200) (lf 936853734980976648) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827031) (lf 6272523563778688778248) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 8117414160427787976742) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 125905692598437) (lf 963864884029063212) (lf 125905692598437) (lf 125905692598437)) (node (lf 6778626117) (lf 1004423673115541524) (lf 6778626117) (lf 6778626117)) (node (lf 8121032807) (lf 8117450172732132589576) (lf 8121032807) (lf 8121032807)) (node (lf 3506487) (lf 1044946171204288560) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 92369915904040) (lf 8560280149878373056580) (lf 11208417415)) (node (lf 129205167038635) (lf 119852807847988) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361344659) (lf 108864469516336) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 9002776801278559600660) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 10469408796) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376418857106) (lf 981902372551442508) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675210) (lf 936856487451033668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 882795691481890852) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 9150404808059149271080) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001394393259) (lf 860280996711710732) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 6272631650169745866760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 936842186350526506) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120682653817520134) (lf 123156845821996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436399685) (lf 1004410480049553444) (lf 5436399685) (lf 5436399685)) (node (lf 1080992019110461608) (lf 6125057699778824273932) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342667) (lf 9002857882564526833714) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 8560181064089500958776) (lf 1204357)) (node (lf 31339370061863) (lf 8855446056262632734764) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291233316286277107722) (lf 1004403883113906214) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980517037) (lf 828739301008605196) (lf 16980517037) (lf 16980517037))) (node (node (lf 11476770955) (lf 1335348) (lf 11476770955) (lf 11476770955)) (node (lf 11611234469) (lf 12482871354) (lf 11611234469) (lf 11611234469)) (node (lf 16443416787) (lf 936853737799548978) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982863572) (lf 7748461254658811691028) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 954848892909928580) (lf 981870486714155036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 64325524299797) (lf 9150566962934502342742) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555702301) (lf 1098987173548294214) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050845) (lf 7453331372673524531236) (lf 17249050845) (lf 17249050845))) (node (node (lf 86441664369572614215221262) (lf 1134999473396219944) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 1044957718492545036) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 7305676339897124077576) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 846774590507466800) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3178869) (lf 8117450201319434911804) (lf 2483101701)) (node (lf 101716168335525) (lf 117659421818926) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052440094493458444) (lf 1099000915765919782) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040911023) (lf 7231970430594467725324) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246853) (lf 14631329882) (lf 10537246853) (lf 10537246853)) (node (lf 96218744414351) (lf 16912449612) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 1004413779926663224) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 9002947938064399990804) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515671) (lf 94569274638376) (lf 1515671) (lf 1515671)) (node (lf 135801968418983) (lf 122604673695752) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008927827197329564) (lf 1044950575089516626) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105567) (lf 9003056033251550101540) (lf 2105567) (lf 2105567))) (node (node (lf 1351843) (lf 8855446054063609479208) (lf 1351843) (lf 1351843)) (node (lf 1564855) (lf 1004406080929234964) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 8560117987306438590472) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 909834881834975280) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 8117459212916736180292) (lf 13221666949)) (node (lf 32438747504683) (lf 622644) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 1004418177033715754) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 6567779561946705330196) (lf 1990771) (lf 1990771))) (node (node (lf 114358739894408) (lf 8264898035527627112476) (lf 114358739894408) (lf 114358739894408)) (node (lf 32439284441139) (lf 136354475212896) (lf 32439284441139) (lf 32439284441139)) (node (lf 1843413) (lf 945860937725395004) (lf 1843413) (lf 1843413)) (node (lf 136905641238713) (lf 765702099828031524) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 92364077432872) (lf 12550627467) (lf 12550627467)) (node (lf 16711622825) (lf 990896930509520904) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695200) (lf 8117197971152999383048) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 8560172046994641551398) (lf 8658034801) (lf 8658034801))) (node (node (lf 8412490009117514285188) (lf 1135001672419278892) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 116561454579844) (lf 1099000914557960212) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584161833) (lf 7674737322161552801800) (lf 7584161833) (lf 7584161833)) (node (lf 3277117) (lf 1098992666072973360) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1122313) (lf 13087604776) (lf 8560226107782356140102) (lf 1122313)) (node (lf 8633859947400709554314) (lf 131948912164916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206032956583854226) (lf 122609505796144) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867061) (lf 882786895388868628) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 963856087936040988) (lf 14161436819) (lf 14161436819)) (node (lf 31339638579221) (lf 1080983764853276748) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 990899682979577924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 1098968476816900132) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 11274911784) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260109979) (lf 860288693293219852) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 6936714436824497684488) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 6936804527508742930474) (lf 3482023) (lf 3482023))) (node (node (lf 100616656707719) (lf 94563235102764) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436399625) (lf 1004413778584485924) (lf 5436399625) (lf 5436399625)) (node (lf 1925227) (lf 6936714439023520940044) (lf 1925227) (lf 1925227)) (node (lf 3440975) (lf 9002902918560800620594) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 9002920936257845018680) (lf 1204359)) (node (lf 57728185999399) (lf 11677368366) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173196812426) (lf 1004410480183771174) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957100675244) (lf 909804095509233676) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 11476885643) (lf 13087719478) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 123157785346106) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704470319301) (lf 990896933328093234) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 7674692292762348781588) (lf 2023543) (lf 2023543))) (node (node (lf 1499287) (lf 981870486714171420) (lf 1499287) (lf 1499287)) (node (lf 93091568025198314593222676) (lf 122609103093823) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725718491165) (lf 990902981514461258) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664395965) (lf 9002857874867945439268) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826971) (lf 1116985074618318888) (lf 1826971) (lf 1826971)) (node (lf 139100906021021) (lf 1004392886789505044) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 846751500763267080) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 882806686598234160) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 8560181066288524214332) (lf 4630618117)) (node (lf 128105521160359) (lf 136351119769646) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 860288695306485802) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 8560136003903971360780) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 16107724912) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 16643981390) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248573974) (lf 1004418177973239864) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306077753) (lf 8560280123490093989908) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1515657) (lf 7895981175048344272936) (lf 1515657) (lf 1515657)) (node (lf 9076653869361651925142) (lf 1004403881100640264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232471708) (lf 1044956072647655516) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056415) (lf 990883183661023270) (lf 2056415) (lf 2056415))) (node (node (lf 1351717) (lf 7822203208151649861676) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 1004411578487455764) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 7748479262460251439112) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 1044942872669356080) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 756694358065217564) (lf 8117477227315245695044) (lf 2617319431)) (node (lf 58827831894059) (lf 14630469684) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438002440724053245970) (lf 1098983323848310826) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 7305649324896429572116) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 8043555121041219354652) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 119852807864396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 1044940129527726140) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 7305676355290286866468) (lf 17249018041) (lf 17249018041))) (node (node (lf 1286173) (lf 981877083783725096) (lf 1286173) (lf 1286173)) (node (lf 67624059232299) (lf 1098983321566609416) (lf 67624059232299) (lf 67624059232299)) (node (lf 17248821457) (lf 6936642379230459625480) (lf 17248821457) (lf 17248821457)) (node (lf 17249050865) (lf 8117477210822571278374) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724216359) (lf 8855256905078282829868) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 105014366699556) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 8560226073697495678984) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260741) (lf 1044956066809086000) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11342520455) (lf 1134999476013858856) (lf 8117504252211544850506) (lf 11342520455)) (node (lf 26941055131685) (lf 1080981565829988404) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327672045651) (lf 134153237332016) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434528969722038816768052) (lf 990873288056373268) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182836931262867980292) (lf 10469605404) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325524299827) (lf 1135030259721961548) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057755) (lf 1098986074036666436) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 7305712384087305895972) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 119858042454056) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 882810539720867852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 8117306057544056471560) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 7305757423382114566186) (lf 3178765) (lf 3178765))) (node (node (lf 127005875364007) (lf 1008900880974053420) (lf 127005875364007) (lf 127005875364007)) (node (lf 7046995977) (lf 1004418176631062564) (lf 7046995977) (lf 7046995977)) (node (lf 1925323) (lf 8117306059743079727116) (lf 1925323) (lf 1925323)) (node (lf 3227987) (lf 7453331383668640809016) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 9002947957855609290808) (lf 1335435)) (node (lf 57727649128485) (lf 6863008546213539004462) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132458688581) (lf 1004417077253636134) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 6936777489418304241676) (lf 1957999) (lf 1957999))) (node (node (lf 42334217674763) (lf 1597516) (lf 42334217674763) (lf 42334217674763)) (node (lf 846771849111306380) (lf 8043735281518988918842) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16443482325) (lf 1098983324385181746) (lf 16443482325) (lf 16443482325)) (node (lf 7986667575) (lf 7674728321559367811092) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 8043744272225569259548) (lf 12282159239) (lf 12282159239)) (node (lf 65424633258023) (lf 1004384089891045384) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766869) (lf 1099000918181838922) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056887) (lf 9002893903664964468772) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 8855392010868080934952) (lf 1564815) (lf 1564815)) (node (lf 138551150198940) (lf 1004396185324437524) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876165) (lf 990866690986606600) (lf 1876165) (lf 1876165)) (node (lf 3162407) (lf 1098979471933243440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 8560226102284798001212) (lf 9463472261)) (node (lf 128104447385737) (lf 8043735274921919152174) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965263) (lf 882810541734133802) (lf 7583965263) (lf 7583965263)) (node (lf 16175194345) (lf 7453376395475658784780) (lf 16175194345) (lf 16175194345))) (node (node (lf 1433743) (lf 16913031292) (lf 1433743) (lf 1433743)) (node (lf 26941189365801) (lf 136353669906516) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 1098983324787834936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 747687701318516772) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107144219) (lf 783718697629237288) (lf 6107144219) (lf 6107144219)) (node (lf 31339772813353) (lf 891817738707189768) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 1099005865245966440) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 7231952430489609371686) (lf 2023615) (lf 2023615))) (node (node (lf 88255274378863047984037892) (lf 11543150636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 1004417076045676564) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 7305793433487435923464) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 990900775847247920) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 9002947964452679057476) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 16912449588) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133604958691475) (lf 122607894986800) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880275) (lf 7231871355800711905300) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 95667980976156) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 1008922871206674508) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 891820491177246788) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615731) (lf 9002776810074652622884) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569877) (lf 100066832859176) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399648939) (lf 860277698176778252) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 8117233999950018412552) (lf 942181) (lf 942181)) (node (lf 1157563659344281824) (lf 9002956955159259398182) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 56628540203047) (lf 11543363628) (lf 56628540203047) (lf 56628540203047)) (node (lf 126458200121538) (lf 1004403882979688484) (lf 126458200121538) (lf 126458200121538)) (node (lf 136904835899561) (lf 9003056017858387312648) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457353) (lf 8560118010396182773810) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11342520453) (lf 11544059948) (lf 8560280156475442823248) (lf 11342520453)) (node (lf 24741897609229) (lf 7822257256844736544822) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158293) (lf 860290894866645042) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 7231925398996240449556) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 83418980840616371454885892) (lf 119857237147676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538930286629) (lf 1008923970718318670) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398294557) (lf 936857586962661446) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227619420) (lf 6936804524210208047140) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 990895282651873428) (lf 138549740404776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 33539064504365) (lf 909832137485139980) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925283) (lf 6789149491433807593480) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 7305793452179133595690) (lf 3326221) (lf 3326221))) (node (node (lf 8486285992611741450374) (lf 1080958476085739564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033081294923) (lf 1044957720103157796) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 8560036924712169029644) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 7305793459875714990136) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 8560172056890246201400) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 8855401020266358947884) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979639883) (lf 860285396503117862) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980467885) (lf 7305676342096147333132) (lf 16980467885) (lf 16980467885))) (node (node (lf 5033517067) (lf 11678277678) (lf 5033517067) (lf 5033517067)) (node (lf 33538124849165) (lf 131953610063926) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308438262509764628) (lf 1004411580500721714) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104664461525) (lf 6936804515414115024916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295474325) (lf 85767142080540) (lf 14295474325) (lf 14295474325)) (node (lf 64325255864341) (lf 9150566961834990714964) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057749) (lf 1004423676470984774) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599005) (lf 9002839860469435924516) (lf 16980599005) (lf 16980599005))) (node (node (lf 270351) (lf 1008898681950797864) (lf 270351) (lf 270351)) (node (lf 33538661785629) (lf 990896930777956364) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852597349) (lf 765686706665242632) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 8560181056392919564330) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3457393) (lf 7453367414664683094076) (lf 1089541)) (node (lf 57728186064937) (lf 11677564974) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132727140365) (lf 1044940128051331110) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194343) (lf 7674674273965792755724) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246859) (lf 14362632278) (lf 10537246859) (lf 10537246859)) (node (lf 25841409253391) (lf 15033172044) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206597) (lf 1004410481391730744) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 8560181044298291658772) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237141) (lf 6420241649148895789096) (lf 1237141) (lf 1237141)) (node (lf 101717107859607) (lf 860280996443275272) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218653) (lf 1099000918584492112) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 8117504231320823922724) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 9298122875837170237480) (lf 319523) (lf 319523)) (node (lf 516151) (lf 860288693830090772) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 7231952413996934955016) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 1044938474622779440) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 9003056046445689634876) (lf 11074117765)) (node (lf 1044936279962468488) (lf 12482723892) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7584096337) (lf 1004413778987139114) (lf 7584096337) (lf 7584096337)) (node (lf 17248952529) (lf 8560280119092047478796) (lf 17248952529) (lf 17248952529))) (node (node (lf 14026924169) (lf 92369446043676) (lf 14026924169) (lf 14026924169)) (node (lf 11216124826914795126824) (lf 138552827412566) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1843415) (lf 1004411581171810364) (lf 1843415) (lf 1843415)) (node (lf 17249018101) (lf 7674593222366639472676) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698127515) (lf 819747494782468136) (lf 14698127515) (lf 14698127515)) (node (lf 12416639145) (lf 1004417075240370184) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 6936606350433440595976) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 9002857875967457067046) (lf 8658067577) (lf 8658067577))) (node (node (lf 125905424130181) (lf 981879282806980652) (lf 125905424130181) (lf 125905424130181)) (node (lf 5167947781) (lf 1044940126843371540) (lf 5167947781) (lf 5167947781)) (node (lf 7047274537) (lf 8560172030501967134728) (lf 7047274537) (lf 7047274537)) (node (lf 3277113) (lf 945870276460675120) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355901063) (lf 819747502097350696) (lf 9003002007648207601732) (lf 13355901063)) (node (lf 102816082649227) (lf 123151745384500) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 122608834625584) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 801722100888240148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 85767007666204) (lf 14161207443) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 1008923970718318668) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 1004417079266902084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 936838887815643172) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 9297978760649094119464) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393243) (lf 105012756086796) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 738665108900970504) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 990885382684278826) (lf 3285391) (lf 3285391))) (node (node (lf 100617059377319) (lf 131952938975276) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047012421) (lf 891817740586237988) (lf 7047012421) (lf 7047012421)) (node (lf 1117020816129425576) (lf 6272631652368769122316) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391821) (lf 7453367409167124955186) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 7674755362948341383224) (lf 1335429)) (node (lf 26940786663433) (lf 9150666019036560490540) (lf 26940786663433) (lf 26940786663433)) (node (lf 128657491845314) (lf 860290894061338662) (lf 128657491845314) (lf 128657491845314)) (node (lf 16980418733) (lf 846753699786522636) (lf 16980418733) (lf 16980418733))) (node (node (lf 13624254603) (lf 1597492) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 12482887738) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916693) (lf 1004417078058942514) (lf 14295916693) (lf 14295916693)) (node (lf 1117027414004498644) (lf 8560117993903508357140) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5838921751) (lf 1008892084881031196) (lf 5838921751) (lf 5838921751)) (node (lf 64324987297813) (lf 9298140915524447191126) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057693) (lf 1099000917913403462) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050813) (lf 7674692301558441803812) (lf 17249050813) (lf 17249050813))) (node (node (lf 1269911) (lf 954855485617061928) (lf 1269911) (lf 1269911)) (node (lf 11658900734476825231388) (lf 1098983321835044876) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7852564517) (lf 7674611221371986198536) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 1044932977064558640) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 8560172059089269456956) (lf 4630585349)) (node (lf 92919941079177) (lf 119858445107246) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139655) (lf 105014769352746) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080995317913796782) (lf 7305757406889440149516) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11610988677) (lf 15033720928) (lf 11610988677) (lf 11610988677)) (node (lf 131403384971431) (lf 14227767374) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002017000365523092) (lf 936853738202202168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 8117513229723985657876) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416360585) (lf 774711499985092648) (lf 12416360585) (lf 12416360585)) (node (lf 135801968320663) (lf 860285394489851912) (lf 135801968320663) (lf 135801968320663)) (node (lf 9298167940976811344028) (lf 1044957723190165586) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105535) (lf 828753594659766310) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 9298275998224501112872) (lf 1368227) (lf 1368227)) (node (lf 1564847) (lf 882810540257738772) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 7231970428395444469768) (lf 16040927463) (lf 16040927463)) (node (lf 3178801) (lf 936856480001851440) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 8560181070686570725444) (lf 13221798021)) (node (lf 32438613270539) (lf 639028) (lf 32438613270539) (lf 32438613270539)) (node (lf 50033618231379) (lf 990896932791222314) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 6789140490831622602772) (lf 7852679251) (lf 7852679251))) (node (node (lf 13959807116) (lf 774704901304713244) (lf 13959807116) (lf 13959807116)) (node (lf 32439284424723) (lf 138553498501216) (lf 32439284424723) (lf 32439284424723)) (node (lf 2040021) (lf 1004418178241675324) (lf 2040021) (lf 2040021)) (node (lf 16712114361) (lf 6789167521225479897124) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698111115) (lf 92364211650600) (lf 14698111115) (lf 14698111115)) (node (lf 136351858475176) (lf 1004423672310235144) (lf 136351858475176) (lf 136351858475176)) (node (lf 106390194929471084095471648) (lf 8559919828922833928200) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034785) (lf 9002893904764476096550) (lf 8658034785) (lf 8658034785))) (node (node (lf 1026913085091496068) (lf 100067101294636) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125357547602052) (lf 860278799299035172) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121032745) (lf 8560181037701221892104) (lf 8121032745) (lf 8121032745)) (node (lf 3350935) (lf 990907372917112880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751537159) (lf 92369916100648) (lf 9002947965552190685254) (lf 2751537159)) (node (lf 8633913990596238000266) (lf 981901273039798324) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206034056095482002) (lf 122610311200816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 909808493555744788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 1117012562409111628) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810525) (lf 1004423676336767044) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 6789203550022498926628) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730843) (lf 11274928168) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001260044443) (lf 1004403881369075724) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 7231862342004387381256) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 7674674290458467172394) (lf 3178761) (lf 3178761))) (node (node (lf 127005875314855) (lf 954857684640301100) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047012361) (lf 936853736860024868) (lf 7047012361) (lf 7047012361)) (node (lf 7181262891) (lf 7231862344203410636812) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 9003056040948131495986) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 7748569360841078079544) (lf 1335431)) (node (lf 57727112241161) (lf 95662612316206) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 1004411579695415334) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554573144236) (lf 936825693676109836) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 13624369291) (lf 12483584058) (lf 13624369291) (lf 13624369291)) (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (node (lf 117112149942421) (lf 1004423675128807474) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147507) (lf 8560136008302017871892) (lf 8121147507) (lf 8121147507))) (node (node (lf 1761431) (lf 8043735265026314502172) (lf 1761431) (lf 1761431)) (node (lf 1499191) (lf 860264503768612872) (lf 1499191) (lf 1499191)) (node (lf 123709890978005) (lf 1004423676739420234) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980353213) (lf 7305793448880598712356) (lf 16980353213) (lf 16980353213))) (node (node (lf 1237135) (lf 1134999473396236328) (lf 1237135) (lf 1237135)) (node (lf 139100905906333) (lf 860278798225293332) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241477) (lf 882780298319101960) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 891813885987192880) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 7674755365147364638780) (lf 2483200005)) (node (lf 128104447402121) (lf 138550143057966) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465229) (lf 1004403883382341674) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132323209296) (lf 9002857861673805905932) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301985295) (lf 16644333688) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260750) (lf 16912449614) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134471) (lf 990896933730746424) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 9003001981259928535060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101165137297544) (lf 8264916056523206393896) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076653869361651826838) (lf 1004406080123928584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1044957723861254236) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 1044926379994775590) (lf 2056383) (lf 2056383))) (node (node (lf 29140078370853) (lf 8264925065921484406828) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 909832138022010900) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 8117414143935113560072) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 1098986069003108400) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764803079) (lf 774708756574732316) (lf 8560199085085080240196) (lf 4764803079)) (node (lf 90067113590792198824411146) (lf 15033172020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102158438020455122562727954) (lf 1099000916034355242) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 7674584206371291693076) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 8264916049926136627228) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 123151745400908) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 1044957721713770556) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712016057) (lf 7674611236765148987428) (lf 16712016057) (lf 16712016057))) (node (node (lf 51129505521685) (lf 1008898681950601256) (lf 51129505521685) (lf 51129505521685)) (node (lf 32439015923739) (lf 1099000913752653832) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564942032) (lf 7231790284410349322248) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050849) (lf 8560199068592405823526) (lf 17249050849) (lf 17249050849))) (node (node (lf 30239321546759) (lf 102266124582956) (lf 30239321546759) (lf 30239321546759)) (node (lf 5839118407) (lf 860285396368900132) (lf 5839118407) (lf 5839118407)) (node (lf 136904835915945) (lf 9002947931467330224136) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293509) (lf 1098999263142838320) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11342520455) (lf 94568939159596) (lf 8560226109981379395658) (lf 11342520455)) (node (lf 33538393350187) (lf 1080983764853276724) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132995624981) (lf 134155384815664) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676543674628493180980) (lf 1044916484390125588) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981046450943836164) (lf 10469621788) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 29140480991253) (lf 1117024657037197388) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332555816989) (lf 1099000917779185732) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 7674647265562168016932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730829) (lf 123156577386536) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224227824150619963546) (lf 1004410478438940684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 8560027915313891016712) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 7674692304856976687146) (lf 3195149) (lf 3195149))) (node (node (lf 127005875298439) (lf 1080958476085723180) (lf 127005875298439) (lf 127005875298439)) (node (lf 7047094281) (lf 990896932388569124) (lf 7047094281) (lf 7047094281)) (node (lf 1925291) (lf 8560027917512914272268) (lf 1925291) (lf 1925291)) (node (lf 3342675) (lf 7674692312553558081592) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 8560235107285029503032) (lf 1597579)) (node (lf 31338833158153) (lf 100067235512366) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 945860936248999974) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 8117369110137863028748) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217805837) (lf 1335374) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 639052) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 1099000916571226162) (lf 14832803989) (lf 14832803989)) (node (lf 16712130803) (lf 7748515297854340235284) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 8265105201110486532124) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 860277697908342792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733455517) (lf 1004418179583852624) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007735) (lf 7674737337554715590692) (lf 1007735) (lf 1007735))) (node (node (lf 1826959) (lf 9150539916047970631720) (lf 1826959) (lf 1826959)) (node (lf 1135011022429847708) (lf 105013292957716) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876133) (lf 1044909887320358920) (lf 1876133) (lf 1876133)) (node (lf 3211559) (lf 882808885621522480) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 8117513251714218213436) (lf 10000343173)) (node (lf 128105521160329) (lf 12214255668) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192783) (lf 1004410480452206634) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 8560181039900245147660) (lf 16175194321) (lf 16175194321))) (node (node (lf 11745222795) (lf 117653516173347) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688749) (lf 138552693194836) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101255893) (lf 1099000916973879352) (lf 15101255893) (lf 15101255893)) (node (lf 136905775554745) (lf 6789149506826970382372) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107389979) (lf 95668786282536) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136309) (lf 1004411577682149384) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1099005867393450088) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 7305739406784581795878) (lf 1958111) (lf 1958111))) (node (node (lf 88255274414891845003001860) (lf 94563100688428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 945860935041040404) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 7453367386077380771848) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 1044943972181000240) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 8117513256112264724548) (lf 13355786375)) (node (lf 102816082665643) (lf 5235114036) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361377491) (lf 105015977410608) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 7748380189865518874644) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 783712102170083356) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 1080980466318344268) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139091) (lf 1004411581708681284) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 801730896981262372) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569869) (lf 819747496258879528) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648923) (lf 1004392886252634124) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 8559955857719852957704) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 828755793683021866) (lf 3162371) (lf 3162371))) (node (node (lf 88858040197222780681601030) (lf 116559775957036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117661100425350) (lf 860290893927120932) (lf 117661100425350) (lf 117661100425350)) (node (lf 136905372803241) (lf 6051198665889813790732) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490121) (lf 9002839868166017318962) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1384585) (lf 11543273516) (lf 9003002014245277368400) (lf 1384585)) (node (lf 33538124898317) (lf 12214435894) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045637) (lf 1004406082942500914) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576213) (lf 7305712375291212873748) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981059645553156100) (lf 123155772080156) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33538930286613) (lf 1117012562409111630) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605901) (lf 1004417079401119814) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 7231952429390097743908) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282651873420) (lf 92364211847208) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33539064504349) (lf 1004413776973873164) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 6936723444023752441864) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 7453367404769078444074) (lf 3178773) (lf 3178773))) (node (node (lf 8486322021408760414342) (lf 8043735273822407524396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829174317131) (lf 1098983323445657636) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846250155) (lf 765688905688498188) (lf 16846250155) (lf 16846250155)) (node (lf 3490135) (lf 7453367412465659838520) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p33199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef420750978366425a199c3ad06650cde1d6833686730eb419c4467877e119a1bcc3ab06f10dce1d5837286e30eac1b841ff835e07fa0fdc1af03f508060d7820084df06c413750958122425216fc1b305bd0b8e0d982e288df0efc2374469877e11a20fcc1af03f112f62a284bc86630eb41984335875a0cd2173c1b305cd0b860d982e085cb06cc1724271836209c21f1c3bb07c50f861dd83e087bb0eec1ee43df87760f7a209c3bd082510561de841488db0efc23644ed8a8613b2274c54309d1139e2a184e689d7150c27545578a82155a8b3c3bb22cd3d2e1a58f4a9cc3167c730514f877e453a8bfc5a3220544a60d69128a1c706cc87150d3875a434a857c049215d42fe0d790bea2fb0134256517b8b2a1a2a8bcc6290c9545de068917580c207f240bc025029a205a15bc1f903fe16e415b47c58f8a1ffe40a87fea2e701840d05171828a05e2731c1f903f600242b381ce9cbb3974731516f8f0620c28b6c5bd0b6a1b628b5c6030c12160a8b4c745056206828b3c0690b7e0f8a8b2c0c1017e00928b1c0110ada07327a5c3ad0d4a045419a4e5f9cea3e940ac8e1888d70efc2354e5d9cba397c2428f4a9cbb11f423c8e5ca2c30ebc05e90c4a0bf11f482f5061890a11f4830515f829e205e05c81a08fa3164c2f3478b8e9e14246ae81a3102e058426cc7d10f15113e09f86e3089e13628aec6eb06e5154629c855087a3010c1e8515b8a8a150426951598b6a179a88ac6270c4a160a841c3ad022a0cc2833c80f107320ec41c4d5d8a72068c284854c9a9b02c40c04d41a0ce35340ae815f1a8135366ae81591a99419e6aa8d4702b636da7aec5a522293d3e75b906708f6420a235c66508d502ae0a180ab02f1398e7318f5d08f63d3a7e9cbcd1a6611ec67b4f459f6e39e423d8fd288d703b42354e61808e0a640e64dfb9cc237ec0ac8f4486eb0eac1ba5157831e04da3d5c7cf0f5545560cd8136a2a745348a8c05d03fd453e2a1854508cd45362de85b90e89452e12f837285a706ac1695149877e038c23551478dd60dd28a2c3bf08d51dce4048772a287045419b5141877616cc1f0513f835e16d40fd437787560dda89ec3ab0dd60dda89dc14502fd44e63a3866d0dfd44de05880ce85730ebc15c41d1835a168c0e842578352020c12b5135856a44ce316862b0b0509760d4808304b944c61d586570cb60de2897c3ab0cae196c1b9512d8352021c12e512b835a0a5489047d790121f5a894c5a5009e073a893c0d9006e0c3c23e90cb224b431c07d478390121e0a891c0470391448602381d0a23f166c389868aa23b1c5488dc49d0d1944661d8842902b6434487091178fb21e163e78784a22b013c0e651138ae215cc37b51118ad215ac37b476d8b7e1db2887c0f302c144362c985b50dc9442e05e80cea2131b943a98744a20f0eec2a283e28da71b0c3698744a20b021c12d47b5907e1ed2881c1ad0096073a880c0ed08dd0c7e1d3831ea1ff16640e650fd804a428416d8334a1f7011c0e6408f811e10423d6c84f0f5943e640690f7908e1e1a372c6e70dca160a87ac0bd01a143ce7738f330412366a0e6c1ad039907f60d781fca1e3023c209476d835e1db2877c13d09b543b60478414a1d7164c2fa86149027205440950e9808a037401250e78dc604fc1ad50e587561bcc3128744879f01341e750e38cca03b417150e185f6121406b80fca1bf162c0df50dd829200923b8c79310821dc286dc6eb0e89436638b8616a1af087413a81bca1ab15b42b383e0a1a71abc09083348fc31f8441f87d28247048c0d050d18b1a00e424283c8a19f190c31e8744a19b198c37a82e4a197163c18781c0a19303f4863c7970f0320843c050c58c520ae2861c599039543062f086d18d821b443a250bd877a42f285fc5b5046a0c9c03281fea17b180404c841281bf1bcc1b940dd81be03740d050bb835a167c0e850b98f6a20fc41650b7875e0ada849c1b3212542d6392863b109a213c411481f907e1f82256c3b909591e9641f87a48f77045c0d047638ec6207a3b3c7670f7542ce1dc84a307991ede1dc85a5079d1e7e3cf88410f6d42c6420879e895b168425650af8772165c1e744ad895a0f42159c3af056542b63cf88410f4d42ae25190a987720f423cec83f0f39429e1dc83ce8f5320cc3d450a5835a0742851c0e3091e043230dc0ad02f5047e08d811f0049185e30d85690c2d428608e81190049427e2a180bb004a116c27484e70bfa104a84ec1130222009284dc6e9028e13a284cc5930c951db603481fe8c7320443b688270c71425e07082e28d2701d403d80248d1b1a4c2b5868c867b425c544833d12f5425e19f834312b942560d782ad04d12a4e84a8a9306fa278c27889e495272a542788a92a12b277c548c37d1521424e070865b05c542468489005083e4042848c42108523ffa0dec1a503793f660d7857305b20802777ceef21223f6270ece1d1bda0be471b5091a1223c541758fe49ddf3bbc18082e905fa3bea848c2ef060a3bc2847cee305f23e327ecceef1fb13f7e07080250afe0b92777cfdf05ea0c2c7774fdf9e0e0bc47ef4fd99dfa3f6417c8ffaa11b111c21e8ad6a1171cbc396908980c201940d043d380920f4a843c0450219377e8439089005200b46ef5089a10e35440198d40a10f00ac01880371a85) (ReplayFast.packedGroup 6 0x493e27983fd087241d2190c69d021e0c82926c50f02c51f2e91c80b28e4b1f2c392524b8f361e3a924cfbf07d23ed2923c21f1dd5491692292471e0a086c7cd52478452088c77052459b2636b410e8d6a8e47203c4088839104e1aec3918636a1d302340d890e8a47f011c12444b38d3248fc41e88130ffe15440c284b2a48713d428788d4a483048425e523f8d321ada073c0eb01ce068291ec45b0a612496285850d09e6249248dc50b0a1a141448d523b8012004c0595239875605140d052378e4e1bbc37990990b0548d613e8bd4a4673b8c707827d1ec148560879214a46302348f9c5f704d92c4e1368091011a033a580c39523e52bce5808b1308862bca580c44715ee10e4580522f828a451a89dc65b0d1d17ae293913a8bd317a42b385eaa3f705148fd522d818207cc15c522b8206042401252298b361a2a913c05503c9489614d9194a447041c0be52218bfe09ba90fc1190661439e16690e6a43b038416f521b8a9a44d689a86fea3471d2c8d15219877e0ef427352178cb6447a90ac69d063d484e33880f31d6d47468e887eca423052c0d047878a1e1e1a907c1e7056a0acc39c8197066d480e9018240a3d30eac8f4520da26a1532905c19101a1482602183cca40f02e406752058b46072a901c0d1049202ec2ea82010b061aa47ef5201808242ea401c803101946763ab919ca3ff01e40128141020205e28fec117097947ee12f913ca3f305040a180248c731d4431c854ea3ef05240d051f590061faa8f9c145227947c670c8e11083a38528f7c6a70e8947b61fe91eb8c4610c28f4c6ef06ea197e32f8744a3cf012c85247df828a1f7a8f2d1e5085210847d651e59f66107c7e151e38ebe1e440e051e18fb60fea8efc04b026d4776287874b0a9d1f7e12f87df0e660dda8edc5f704d5474e31480bd0c96474c06851d98b4242a28ebc2831c111eee2a287ba8fbb1f7440851d5820a040401251d3846e43128e8c7fd0969473e03f80d2a39b02f48d751cb80920f328e4c2b3057218ac13751c782c643dc406854aa38b01fc8d791c3832e04da8e0c4cd0d1d46fe37183fd09b546f68508336a37702dc21951b98dea13b28dbc29b01a546d63058582a36702bc0548024a3630f5c34e810f096946be03f80caa35b045419a51ab9be6382413a8e16a353003417142dd8dde0b72425c0bb01a10b760a482dd06f11f7e12f90b68e931d2428a813d0dbe0ff438087df09b5136626c884aa34f02f489b51a580ba07f28d1d1430a9d46862da81fca33f16741e5519d8a4e155a8cdc59f039546660a384eaa32f187c21847df8fbe21228cac10702f5464e0a886f509d5464605e90b6a31f01040e7518d817a45a28c5c041223146263708700a30f0f5c1fd5185902620aa8c1c0bd04be45a631490b6a2bf04d40695153852a448a8a5c5970795450e380913590422032893c2171dd51eae3d5878ea23316640e7481b8ed21e320c6c18d1035443636f882ea20b01040e450fd88f239b2877c629056943863e4835aa1bf03b433282e4a1af002400a810ca13f02e484f50cb875e45a27efc3ad21f90ade0d782b690a70eb48a14851875e44d2427c1af22a521360d98fde908f150c8af444f8a76113a422c3af229521060d7910c907f0694893483b80724462419c5ef220920be29d90ee905300dc8654815834a437a404c03921c1201e2c590d6837306940dc42598352096212dc1a904b5153e29c854e86430e9c19041e5834e07920f0c1a703c1078e0d381e283bf069c0ef440b876a102a155c3a9055506fe0d281be837706940dd41c1834a070216ac1ab05a90f261d883c888ab0edc22a44db8a76136a218c53f0861063640a818c8f1320543c447f1902a1fc23efc815100d1f3e40a87de800f1f3c003479b8f9e1e6a3bec7cf0ef91da640487688ef720243bd48279052209a3f7c8290fdd1f7641487dc8ff320ec3fc47c190761f023fec83b0ff91f6e41d87da9043211c4224803908e200a3f3c8470fcd1f2e42387ca8f7f211c3df4819909e20623b5c84f0ed5200642788008ff7213c3fd47e9909e1fa23e4c84f0f911f0e42787c2903b208441747cd90421f323e3c8210f8d1f8e41987e28f6720cc3d947b190821ec22b2c83f0ac91d7e41f875e8fe720fc3f9472590a21c9240dc8530e49206642687248acb20642b2478f903a15923c6c81b0ac906363c7818c8ed71e340c640078ed6001a3b4c769000d1d963b280068ec31d84003475f8ebe001a3c3c1a30a72153c40688470f0e04ec0b088450dc21bfc405884f0f920bec1ad453d809a12a4854435b874a0d6a259c53d096512d629e84b4886714fc219508d88864232204c3b5081110361da840c88af0edc22b454d8a7215322a4c5390a91152e29c854aa2bb0eac8ae43d187720f428a8c1af22a10f4e1dc83d2a28f0eac8a35121835a4482891c1ad224544b62f7912c811f0ef404751018cca4402876c3bd21d943461d890d0a1ab017c86a50cd83664332873c3a521cd430e0d690c2a1e30ef487843cf87720f3a862c3af2189460602490a6a157165c85540df8756037a84dc521213542ce02690b2856b0ebc15a42bb875e0aea0e7c1ad039d07260d681c8839706b40e54269836209a2136c1b104d909ae0d8826a89cb150c27243cd87720f321e5c3b9079510461de8410881f)) (q (ReplayFast.packedGroup 6 0x15c42b985b504e210541738b7d188a4acc0c9817b1a0a340495892b589ae2432959c3d707de2b5469684d71a694abe956825d251a064c1e791810796126c94f84c3099a05ec5728ae7255e242c95884f707de34d2958cb791766056c68252af80da067485780caa55b09741e592ad214d4a5606b82f725294ab6238928d07560eb41d7800900160034013804d0086013c02481f90402080c2b885730b6a09c417392ad255e34246208bb317ce32142c5827d01ae0bdc0de87990f0603f40ad849b1a094abe9578bc707de2c6a957c3ab075a0b9c1d7827108e24abc58f8b27165e09f406b82f703721e643c180fd02b6126c5a652af87560eb417383af04e24a7c20a8c4508420fbc24d8d34a55b2e2c5bc83ef162d4aae04180db255206f2622cbb719f231145a08beb19120ecc0d4827d0106015c17b80d72552496a5becb8b16b22de45b48b7d162e2d745b283b303560bdc06b8057010e2054954c7690f314a7e39b81930916126c274528d875a0ebc93dc5bf00d2080293ac03706064a52937c57100260802936c471215112a602684a9079914f62cb853ca3b7137487650bb80be0f8a855c5a1079530ae0aa86f9073d302e2d08c0a9827126c1e64c0f8aa614b2605c4a707a5301e1d583ad180b03b433282e6979f165c93c4b97809a42aa5b0c3ab075e4a6a591c04f0b4a42a2256c3ab075e476a190c0fb22de19d212ec3ab075a0c846028bcf04ba303c85d8b61005200d40188b2318262e5c11c921d1816301c17784ad185542ee6028c03179d308e0b88398981f0eac1d68a47181e308c90e8c06984709740138c05179e167c852828d052e49d212ec25d181d307e0cc8136981f30145e783ab183e303c14b839a981f30145e78c0316c22e5c0c98c0f02f2056447283ab075a42ea60fcb97180a2f3c1d583ad183e303c61190bb861a0bcc6158c07184f196c1704c23980a2f3c6018b61172e307c6078159032605e44724c1f98060eac0c982970e2e4a7a601c59f0532448212ecc05179e012c85d825d18560eb41d5921d180e30145e78c1f18060a5c60782f506a6291a60fcc05051a2f3a60dc0830149097612e8c05179e012c2d190a504e60a3414c8c0316c2020c6138c1f22fa308c60984ab0e22109460d926d02aa0282936c5530a69309e6028bcf0096168c852829916c20a34601808304ba09cc051425d980a2f3c02585a3214a09cc1d683ab243a301c3ba87770f4a1d8c9368c0f051a0a646018b6106a609742ad855f0bda309c1d58a8c984f30145e7804b0b46429414c8b610642080c60f8c2309561c4434686110d6618c42ef85d1184d49b66028bcf0096168c935c2972149307e214917d182530169358c07180a0bdc5cb82eb24d93016190928d24f608fc591802d183e304c2cb8133172e49bc60287990f0603ec23883ca980b49ec94686d7183e304c190823f164600b46028203037e06e42c782811856303c25092a78e261a3260fd28d064249ec11f8b23005a080c2c881bf0f321e0c36b8133172e49bc07d847b08e2121460f8c2b0cb24a762ca868ea4f74a34613929d24f6304a952c173210d4a8e388868ca54319643888690a53f05ec1cc529d864206d494c8244a5370234134529980864a5e2ce90a6a52b03ec8638814a52716841e85291806e49a2941c59703324a0a946c32103324a34947c07f026d4a3619081b5251704c41205149896e4522944c10707394a1e2d084a107a112b601f84aca4d70c8410183ab075a0b8416f90e3243a196c06a8c1f172e30ac23e830f006e163c934d125037d499640e8796864349945e79269075a0c8451f526586420eb49359264a4eb303c1a98c02a4cb4a14603912918260c846159275172e49bc01c848524ca19443dec2d30f7a1e0c07d528587560eb417082df250315ac00681cea4cb499417d8c06a4eb30ac1d583ad243a012c93a8c07039e0bbc2cc8c0b24fb49cc1a7526ba4d628fa93cc043214d49de389839aa4df0eac1d680d501ae0b7c6034321a4fa0cec93c8bcf24ee49bc36b81350992309c591822307de254c34e810f06421f1425a527da4ee0664397873d24fa1b6426792811826165c941d0a924fe013409b5281a4de302c93b927d099e29446159279179e12145cb81311646087c4a5527f8b2e0f4293ed26f181649e45e792770d96309c110894aa4f349dc0cc927922fe168c0e780410d9e04da93cd129182649dc93c86d7184e49ee09a83f5164549e6937927524ee0664397873d0db216640e78041026d49de93783ad14b60d3c6058341129549d661583ad0096073c2cc8c2724e6296c1a786b5181549ce397873d24e304cc36c5269a4ca301c1d69268a4df499460383ad24de2f3c934c2eb05f2302c9348c2aa4df4994603926b18560bec1778b9724db04cc605526ba4ca301c1d6917f172e0bb460592698d9e0d3a933c0410b46073a932c3ab075a0b8416f921d0ad6196c0068b97039e30ac1878bcea4c70eb41d7926180ba07e21d2c3a50dc22062231c57307c2118a92fc1b1035e0ad2231c4630979197e331865ea4bb3a2c80e830f1e05496e01b81b8a4b31d6c224855684c342dc15c826103d6160a8f5c0b723d544d627a86df0e96068c8ee838b2269486e3a5921aa4af02e405d80248287050c0a0925580f201cc0125253872644f2928c6ad0671) (ReplayFast.packedGroup 6 0xfd459e8b49026a03ec65980d50d6a0b9c326867489ab0eac1d684d5184e2e3a26ac4d518920eac1d683af011a09c42bc82e098930fd459383f10192312226ac03b0086082c40a8c0707560eb426a92d3984e34c226ac0430b560eac1d680d908f6135417052d196aa032469244d58c9a196c26a52cfa59a00ec02185ab180e0eac1d683af061e0b7c17080d5003619342bc865b04e22e3c62a8d3108f613544038c7489ab0ec402181a70f221fcc2b284570bde13540478d1aa59b0b2c1d583ad259a4874959830f175d4b366038ce9076e2dd402185ab04160b2c0d383ab075a0ebc16f921d05c24acc06a801b175e19342bc803708fa09c440a8c3d0f221fcc2b284570bde13540478ce0a58730f4960c2a118c14afe1d583af0bee4aba946c4d708192f9e5f3802f00522dd25f3cb39006a2c5a5a0cb2b04ea2c9a59ec0d901f50e3e182830f174d09761d583af258d010e12e8043071e2d0459e8be69a0b00ec0178b1e99fb19148754c6598ca0fa45954b4582e202ca59ec5b5251a2cf41f483f31a1a4b0467e4b3d875a0ebc2da913f046e4a3459e8b550b2a0f9495f8b4497cf2d041d683af0b6a44fc11b928d19ba2ce467a859507da4afc6724b7d8d9617825a0c3ad075e44fc11a8237183e4b0c1d683af0b6a080489f8203046e08c45a08be30b1e2ce40168305037e1e643b9805300e12d360418085187a2df46704b41875a0ebc89f8203046e08c494692cd168211fc5a683e91a092d065f38b4099f30c140df4be7805e163433487370e5e0fa41f98be71a0a33f418281bf0f321f5c1e48429083a2de49678cf89683163433487370e5e2c7c59e8b4d060a00ec0df87990fae0f241f28429083a2d1458b8b41259f17d42c986450c2a184414d8718a59b0eb41d785b504020054004913f046e4aec0b9849f02194b2e35985e0a5931dcc03852c7853a17dc13852c3875a0ebc89f8235046e4a346528b3307d232a2960c595257f1b2c66ac6450bc10e3e12e8cd5071d4af62469144a577067406552b7a3be4292958c20100124292955c5710c314a7e00481cca4df0a6406550f187560eb41d7826b24de09a2684c28d0959335666a819d1806032a66ac22f24c5314e6018b74871f010c1c78c530b1616245f14c5399e216445fd438f80860e3c12e4c418ae2184261ac5f521e12d462cd87110d110e3e946838f257a2f8a1c7cc35251a1cbc39e838f16a2342466e8d0d18a6310436c4c53a51a296c35a8ca918834afc1fa8b3c96a34adc62083e71a7a32645a8820324c6314a5a8c03b037e1e643c183e916a204c45e38485198b035c07d4c5387d22d42620c72f0e7a33c467a83ef16724afc6528a798db21f3635a8a5a871f30d494683ad075e310401b8a7919ba33c41f785a91672498c02e820318c208040df85710ae61e5c3c987cd0ec6314c37c87130e2233041c78cec98a7166c6624a79988230d49468a791a120fd401b859b251a0eb41d78b3d253e498c02e820318ca08040df85710ae61e5c3c987cd0ec6314c662c6110d1618c435985d098a71be43898711198a0e3c6824a798cd24ac406b80370b360eb41d783e707d22d44931805d040631c410081bf0ae61e643cb87830fae1f3453c86f90e261c4466a8d35071f0574140838e94f31cdc0c9869108e2127424683c901fa34d427485150a0229e2620cc35257631041f4928d07ea3422620c66925764ac42cd928d0756314c9608bb3167a4aac63287130e2233146828281148e26f45268353085231041498b7898a7166c1d58bc716a24aac63887130e22335469a8281148e26f452683530852314c1498b8aa5830f9c95dd2b7251a0eac66e8cf119022ebc95d86f90e261c446608ced07de2ce4931820318c20a040dd8a47137a1e5c1a987cd187a0e3c149815f16e94aee678928d19ba166c95583ef16714aae1d683af00ba08042b984a50d214a262bc868a986b4a341d592b7186a33745f18c8125760ecc0d282f105ee0bac67a8cc125122ebc652859b0e264afc961839d07362ce424c817104e60a44016805719d22dd49558c3c986b4a3461a92bd97f60f9c5f34ca18ebe1dd40504c858cb2038c24c9144986b0eac01d8c8525620bc417b82eb25124af49608ca1073609cc148829b037a1e643bd83ab073609cc1ce8155258e05d40998cb7186a2db42148c1aa58f2d645cd92c581060282961c3ad075e1a443468573069a07ea960c713194332840998baaa57f08cc93152bd979604cc65e5289875a0ebc10181fb24c6159c2b992891a7a088c5aa528987564af466a8bc70e264a2434852bd843a088c59552b1a56e4a3495e92b0990b4adc94682f9190a4af61f38c98a4fb0eb493e52bb97c64ae617c8c80a56f0eac1d683af05c20b7c2b9801504014ac61d583ad25614ace1d583ad19ea309c64052b1990a309c68652af811a09c2956c08301454a7e94683ad075e169c2d4820100ba2cf25bec3ab075e0f3e300809904e1010e2ce825d075a0ebc02185b504020024853404384ba2df41d683af079e460485383cb0012009c021804f08e2122c24d84a103f22d4458d8b17163e2d245a68b5504060c3c40a80d902b64322680c00d215131163af8791037d2df6957806d255a097494683ab075a0ebc1e79181214e0f2c004800b001a009c027848b09364a7c0fc82010406))) (q (q (ReplayFast.packedGroup 6 0xbac0df87910f3a2e2c0f04a218d9e447a07ac0430416164401d82f701ae06fc3cc878304aa055407a425587562faa129c24f173612042428c4f25b631520ebc24f03ae2e6c1278c3105ee2942128c3ab0f321e5c3c1881d01fa30ac33b424f851e2d820ebc1d7008634945d18c9d061e0ebc62c82a1143107665d18c9d061e1cbc39e85c307ea2cbc09a8a7918f1075e692825314fa075c6928a7d0b2200ec1d8825504ea31d20ebc0d70b2200ec1d88043034e0eac1d78651189220a40df82731442075c0ec81d5144a093c128881a9893035c892425394fa164401d83b125b2094c4ecc275173d094e510804307560ebc4ec89b5059e076e12981da988b17d42c990eb0c32191438b92a117752c6e2c883f518922c6a53ec2f905ee2f2a0edc59100760ec40d381d503b63112510c3ab075a0ebc53e8a21049a274296cc27304a9036e06d92d884ab070412a8790a5b70eac0bb871507394b66329845684bb27fc1c7825d19822dc401d859118fa2eac17b8a490f220ec495f8c3904aa11ec2408485199a33446598cd884ab010c0d383ab075a0ebc5218a4b14320b4412a4a49808606fc1028c5e84bb27fc1c78a4916ea2da45ac803b0b220bc495781c10f221e6c12e52d386a62d9406b83b1075a0ebc0ae8385170e1c445458a3705a2077602181a707560ebc0ee425d81ae0ec45f789bd04ba0d4c9688b6484bb0ec402181a707560ebc50981db0ebe020412e52d18086069c1d583af05a228540eec1dd03b61e3c3af85ed010209c2957c27304f612b45b24a4993fe0e3c52492aea59f09cc13d8b6118794abe1c78c8105e2010c1d583af257e30f41a992c114254a862118bc2a50b010c0df81c1040a09cc13d8b61185d2e2e1508b9e94930eac524928517460bc4525835317154a161848a50949329245d18485193a11ec64886590902325469ec7111897166c3484a4994922e2c23d84850902312a696c7990f0603d2625d2bf18aa312c6278cb38b364a82629c6cf0d1d2ffe367868c97271b5c2f04b8ba57e2e6a524c2f106a60eac1e18a4893ff0e3c5eb8b5d171627fc5c98bdf05e6010c1d583af257e2f4c1a98bfe93ff0e3c5f189ff02662f6a5ffcc5314252e2e1c78bd717c627fc5ed8b5d07562e2c5c98bf782e22fae14d839897172d745c580d717ee20c46928bff0ca20bec6598bea9a4b0eac51e4bf796ba0eac3c18bf7147a2ffa5fbc3ab101232cc0aa839897d7163401c83ab0cee1be41cf815502ee03f45fb87810faa0f2420e8c3517d534362fa841299670a6c5ae4bf38f0a03ea5c5ccb317e611c41d58b8b17ee05dc1ce871517fe12145c980e3210d32ce23d8133172532a6021831917dd2e2e2408b93008a2e2a5f7c3ad147d2e2e0b890a2962f135c22b47bd81ae00e43de4a3d8e2628f24ffcbd713fe2d745c98b1700860c641d583ad075e0ba45ef817107320a3c5e98bd50542287a58bcb9300860c645ae8b1702620fcc58f4b1797de0cec02181d3075a03245ea8241041a251a4ffc9ff16b92a760f0856105a527fe5ea8bd705da010c18c83ad075e4afc5e982a114210e3e1c78b1716ba301c1d583ad075e0b7c90e82e1003615e432d827117a62e2c4ff8a3d85360e6a4ffcbf317c62e4c23d83ab0e860ebc14d839902ee426c5fb84af011e2fac26b8a9d147a09344ff4b8b875615e41d7827117a62ffc5c9804317be0c345c58c5385422f525c5c3af14292c5e971838f1952314c96b8c0319662db4942823904762c5c1fa8b8a9a131e740f14cb396b20c1c6848b6500860ebc5b382a1142932a65ff8c03171d0e3e165838f0b22163c9594b49840a2d9a26ac15501fd0e3e96b804319520cec10384d525c62f2c1c7833b03324a3c4a544d5808632a410392d90076135460383ab075a0c0c0df87990f2e1e0c3b9881d25b632cc5a48d0d08f64b4a686c0430076081c18181bf0f321dcc96d87950f661f5c1e48043040e349402185790cb64abc9688c7518aa110c1508275058d2d2660384851a1a2cf45a44d0d890a301c692864d0cea1acc6868b3d1a5934961d583ad05c13436064848507561d0439783ad00fe03ec2f480d521320b9c2b985e69967010c01d8207060606fc3cc8783180e2e0c06c847b01f532a696c92d709aa4b8401d8c0700864ba49758ca919660c3c0df87990ee64b7496d8b4899674b8c69e8b5507d20fcc68692e71a4932a601d81b50086074c65c8cb316664b7465e83e90b2a32a436585b3259d4bae974803b180e0eac1d6813519664b746138cbca5bb0c3c96e81bea5d32f1c5d392e9026a2c6a974c19d00da03441f48bb325cf1b5c2d98cd4a5cb06f4964d2c90f3133562c98cd4a5c70eac1d68c26a5c3010c1048205165604d462d52d9a5ae2dd496c8baea5bf081463052dd88fa036489252db80aa01c296ccc610596301c67492d904e620fc16592b2a5b32d8461e8275107e4aca96bc3ab075a487212ac1dd04aa159296ac1bf040a081c62d52af87560ebc95752cf8482179a26ac3ab075a487426a52cd8d6a19d226ad2cd180e0eac1d684d5177e4b3c23c92d4a59f4b3c1fa8b1aa59f0eac1d692cf25ab309c5e552cf980e2efc3278c49026a0e3a624c03b0086082c40a8797103a19d435a8135174d1356966803b0086082c60383ab075a4b3c40a87990f2e1e0c40e84d5090a) (ReplayFast.packedGroup 6 0x1c96371872521cd06160c2855097d70ff468c4bcb8a022b9a5e3c3df07ba00242b390a6977f038c2374b4996922e325ddc7110a552eae2a2854317552ede32c914e976705e42964bab81c611a25d1c3bf22012e6e2cf918e971f1c5c5c5c1750a5d2e1e14b919a96c72dec8b38b629707127c5aa4b79852e2db62cf91e696d3150c5acc5f5081d2d562a085430e2e14aa5a4c54507ea0f9c58c8b7b1683017c1ef4b2f8e961c0a58dc6f502a20dda54ed1e523e129f60d781ad0485292e83386b694931d5486d4a43868e0cda51ec0e725792896139861894430d441374a19810a10849464a1194220be417d8d509423354c1878d6893b3191430885710be617c43698cd48fcb17dc4ec4683850e1a0a206c5ef010609f420687e50efa028a3dcc44d09de1ee24ecc35d04dd1fde37484e48f73139426b842115b51ea626b8ada8f4317dc14886188ec317dc30a46838612056486481c08ca7154c22545eb825a06822aec52b028e14d226ac32303fd1156858876085a30c8c171425d88aa2fcc3fb42598d5e4902129c03b038109461ca85ea849f098c0a6837083bb078c16387b30f41076e022810d03b3006c05940f593fe0e3c07a847103ba00ec2c881d903b6093c5b48b5916e24abc17b80d703821e443cc879b0f6a1e0c07e815d25a62e1c16a84910ca62e0a127c24f04a20bc417b8baa84a3093c2c8803b08e2094c5d58a4901ae1e443cc87f30f061f5c07e83c908e2123424e8ccd04a23342129c24f0b2200ec23892850f321e0c662804307560ebc129424f8b2200ec5d18c7d06124a143cc878304b2057412e41db8b2200ec23882d1049e076c63e92850f321e0c63e8ba308e203ec07f8ba301b232440ae855c83b7164401d83b108e20eac0ed8bcb19b2035c94287910f36291c5f7835325a231520edc04307560ebc0ed8bab04a74afc5cd83531716284a0edc5910076035c0ed91251491076e06b86510b2200ec0ed9284849f0b442c8803b16d22d645b892af171e035c0e0865103b71e443cc87970f6a1e0c40e82d510120e1433b41d983ba03d423889ff071e0764127825316d22d640ed8b8e84a7093c23882d104a61e643c1803b07560a6c3d484d50731093e2c8803b075628f4127425d893a325212cc47101fa03642468c9084a7164401d92d50085094628080da849f010c5b48b5916da035c17b8319040e06fc3c887b505a6194c2468b8283b327fc0ee8591007603d4238838f03b22da45ac80d705ee076c5c78259218e09720edc65105ee035c2c8803b03b609cc34141db80862d240ed41d993fe07742c8803b01ea11c41c780430536079416887a904a6093c64a81d9193204d45978209037e1e643eb83c9084610746468cfd1911093e14d81e5049e164401d8043075e094462a8c7504ea0a844d8425181ae0a6c12780430ca2076c1288209038204d45a047a985a20a6c127859100762e8c5cd8bcb0ca22c6c5e387a913b207023d4c7990f2e1f5c40e83c90cee311437c8617176e191420b8bba8d0731240e0455d89123252168ca7d17460c3c64e425d87560eb40e081bf04e6080c1cd8683069d096623880fa83bb03d423889ff071e32045ba8baf03ba035c17b80430536079467a865125be076a0f2c3ab24ed07766408043175e077406b82f7006e33040f292850ab6157495f8c3d04f60d4c92d82d503aa1ee43d4825883cb32045d780d705ee00dc238912483bb010c96f80d705ee00dc3cf8cf503ba33040f292cf0371079606b84710f221e643da878305a603f4329815d19d2124467641dd806e0bdc06b804303ca095207ac9ff071e010c12e80f519022dd45d7824f006e0bdc06b8c3d03ba0b4496082548f3f163c32881bf05a61ed43c842d1a5be010a12ac2550f2206fc2ae855905a61e7c0f042558f3a1ed454e41dd93fe07745ba838f1902010c18c8ca504aa33d436792a684ab120c676825382ee09520f2c24f258507765ba81dd071e320417b83af143107761278c3d2582010a0edc0370b1e09440df40f584ba27fc1c780430076164407a8b6916b20bdc06b81db16ca07745b68319040e06fc3c8879d0f6a0b4c2b0864d0ca607945c1805300b22de41d583af096e0f8c8a28571003609c20eec1dd090212145c38b8f0e2a2ffa0eec38f16d2076c5b280d705ee164401d83b100860eac1d683af1486292c50c82d103aa06fc3c8879b03b9076e06b82f704a6010c1d583ad075e290c52581db1431094e06b82f70b2200ec23d8481090a2e0c5c38b8f04a62db426ec6cf2239094e0218319040e06fc3c8879d0f6a0b4c2b081e500a601645bc81d7896e0f7a07ac1d701ea2e8c2408485192a4b6c64e40f583ae094c07a84dd090211fc2398bc7179628445df44dd83ae094c07a8a2108f6121426e8d391a6a34a4508c5950cb21b2c34744dd890a11ec06b82f704a6164401d83b10086069c51281bf0f224b6c6988a11026a2d5402a875f010e346c26e808e9423010c1d683af197a0c6450882a118e92896021820525b631d2510c04317864b6c5e58a21040a2e7a510c479177e010c51285a70b5a2ecc25b83dc81eb010c10585ab01ea28845e18a2525b62f2a512c59100760ec402181a70ca20be423c81bf177e1e442b285ed0bde476c5db4a21808616ac1058591007611fc2398bcb177e19645108ba70632)) (q (ReplayFast.packedGroup 6 0x100469b880919e600e469f825d08e215042a183c721a205543ec85310f0a1c5c07d830d19ad202624d825c880300145c6840119e61a1e2ce9180880313bc12e8b691a3215042a183c1083a1004083868714ce239c27b8a648d0f1a1c69f440199e634fc23885450a862f24257803921a20efc88087d919361e1406b82fb01f509760028b8d0a8a150c2008d2f077e44045d58469229e2edc64d8bc9001a00542b9864d0ad634fc8838d0b101234dc2418b691a3209748548cf3083a0f5c569480985f615042a191cb105214ac2968cf30df205542c6867722de2022200c005171a15042a18b0f1a7e193c4308d37239614ac2968b5519e61be40aa817319ae163423c8bc9061a00e420080fe90c32c3c69f8b691a32150c26b8475122a16744304b0f97162c3c69b4b8b8a82150c5dd4b0f8b362da468c84d7122a11dc2398c2b179124560028b8d16d234642a1918110c32b6c20e8cf2800b2da468c8543000a230469b8421161e33cc4308bb71a5e135c2398ada90c321842468d2e90c3230458784a51a6e2da468c84d7013606548ca847119e600d404283b504ba15142a18bc902b60364430891501ee1dfc1eb875f1a16014c1ef4b0f894223042cd8b691a3234dc210809b0a8a06542a190a922fa00345e4817b08d2056c95a8d2e91831c443bcc49d161d038e38885410a8612ac29540059a7e001469b80e30ef22e2c343c8c10d0d2e2e5d58d2f095233cc23c8b691a322fac5fe858f00662e2c5ffc41f07912e2e019858f175634bc32785410a861f643ea879b103a070433b82870df22e2c66b4beb975634bc3278b691a3202142a085430096167c1e68cf3083e00d42c6847907921f643ea877d103a19dc37c852f02aa479c13980a491830c1418088c08ef3127c071cbeb17921de407183c697d7026c41dc541032a150c2968b5502f120a62a2854308e2121423e8cf31a5e0f3400684688ef32da468c841f19e610262ce849b0795038e2a0854302aa0564298871719ad001669f8b691a320214210840901c620ec5e4815b090602943bc877d0ef61e043ec879901ee0014414483b8812038c5b48d19084234fc0428beb19e6163423f881b0fb21df43cd80a502be335c5bc8bfd03820c14343c13319751026018803517922fac67940e384e634fc2a2854310762fac2048d2f01c611bc2b591e70d0d102669f8cf308fe163440d87d30fe6207c5b48d190842021412e864f09ae102422b80db01aa326c0998bf307ae342a5f9c19b0a8a1cec8b383dd066e15cc1714beb96d234fc24b8d2f094611d468c87350f71125e24b8baa907709cc5e4883b19e616745f586878d0e2ff241dc48302b62da468c84211076434464d87d912421e1469780d901ed2fae02790a490532da468c84210062056c868848301fe20a4679830d17fa167466b804f24d52f2e5f987d896230de41ce4b0f8a82150c2954b0b8a860264300841496071c542974afd8cb60b92460c8c119ad2bee37c8530878f11c424f849b091212745e48cf31a5e34fc01c90d101b20f1a3dbc04f0f6d2ba6238849b091233cc69780390b1a0364327840495cf2de4601817a94e3168c8904a6986ba0e6a490c5450a862e8a476c5450a860f741ef85710026105240dc42907911a1e1418c72880b03ec200d16f0ced0f166018bfc84bb206c23883c51976100424d8cf3080a041c5e48039091212746978d3f0c9e0364183825c880b0f1440d8401093633cc23885410a8614c420287110e2e34fc66b858d093e12245e49155089634bc01c80d900fe01e406486090c1a07345c6868317f910164908d231976151438887171a7e335c180849b19e6105c53144018a8215142a18d3708022c2c2028bcb123d1016200881b032a46542a285430a822c2c57e8ae7011e2faa200c81b078a23b48aa8bc91a6e32ec2a281950a8610048ca817d080a1a1c279850b161d1a1e2a2854315ca13d45744405872e34dc2a28543011e34642028687094244846798bfd083a0c0c53144058a86023c2a28d3f060e29a45388a630192493a200c81b078a23b48aa8bc91a6e100465d819b0e76101417f830706060bb466b8d3f17fa326c343867f231e01040e8822f07260cdc17048ed9a6e32ec0838b030802101447684a51a7d23b639a872d0cd22bea202c5450a8629c427b88ec880310042a2854308092c0e0838d3719761cd439685410a8a150c585891f14e6140c58884a51a7e2bee38c830511832de45fe481b8a8215142a188c1103634dc57d8b0b09f22b9a57dcd370a8a150c28284f115c92be602581d0903723041e2881b19e612a490491549037206c2a185410a562eac69784790e2234fa460c8c112432da468c48c18a8615145818af907fa2b6245fcbef0a9d206e5ff8bc8880b2c3c27b8920880315142a184f50a1e24721e3d11701ed0f161e2854515450f165b48d19078e0f146188cf2878b15042a28afd0a862bec2798d37080a100c45f83b5083e105c5c68d2301922d4c1f4802f078a0f0c685881b15f10f1e5b48d19076a15042a2854307fa10041ff8b0b118210e46918c3119e6107c20e83c507860f1c5c68d37160603245a983e91a16206e099849d09120f7c1ee8bc91a7e34bc02985a701b2193c40d4c31833e167493c9181019530ae8be8cf297ff121423d8d3f176e34ba5f7d1850c75) (q (ReplayFast.packedGroup 6 0x340c09887b919ae333406c85ab181a156407d87810f061e5c418856108a6171c0df8a1900fe499a473c4a111cd15862ac85612599239e396873b2526239a66bc5a90b5611c423d847d122a4a4c2294ccd999a00dc50c4ccd8b5616a42e184a9006200e45b189150b4a4602662c5ab0b52169c0cd873b066a33143dc8cd7182e333401b802b14322cfc66cc22f22a1335e2d38c9c999b33143dc819b0e760cd42d485ab0b4e1cb42e1915504ba305c6439151040608bc50c929508e2456c36c8bb72526340c23d8914998b16ac2d48cbd82622c9465dc3f51862245264ec54507b92c962a28b3f22ce2c92606c5451956459c6064b638a8a2d8a64dc23322a11dbe3ce876e993315e42b58618992b04cc2b14a198a8a2862648c08d04d932360708171094a421a644c171210d31f663e82eb05fa31fa63ecca305e231ea3d4c473083a1ea224cc49917552d265a48b7698f345f42b14c738a8643b2254cc03095131560b985410a86312624f852c892f125c25481730a82150c624852c989f067c0684c49893e125a254c49700522d6c5a484a916ed07862d582a10632078237dc1710745125e014849718062d6a24bc6fb092e312237dcc03169245f45bb449796f21cd4396871918aa313c2a18c0316922ddc5b98b91092e1bec5c284d715e1313e6278c5598062e22627cc49083a300c8598b7698932da46018b7e988b12345db4bf389222eda5e8c1750a61202640483e7176900a65b48028977f112c5de402980522efc2b14bc78a82150c5c74bbf893e038c40d4bb38066162c141821d03792e862258ce6973b04c459d4b478e2e14c2594c44b1a212c362d58055042e078a581c1750a82150c2558b02960f17dc1374aff87ea0f9c1f88cff04ba2d1a249c493175528662d585a914132f448b38be88ac7158c6188bb107ce0012414c49b10751f862a08543094e2eec5d94563976a158c24a8bb08ac720a40024029800a00a45e28bb90ac62ec43f08829976a202612e83f516391f861f38bb08f7315142d585a91732459c5da4563884215142a188291782135c24a8bb515ca0f5c56a44958a8a2f1a052c48b101100a605280290946206a014c029014a00145a987b90762162401a84290ac612546898d1d08e6193c1e487d30fc215940d281a917da103462347e18a8a16ac2d48c1922ce33ea24ac0050b121f841fa84948fc310a401a847314321f841e4449596a612522b1c029014a1ee40028b530ac60fd424a4563805202943dc80050ac604c43eac3f51685158e01480a50f7200142b183f502622d5a2b1c563014a00a43dc8473085200d4002858907921f5440e8a0902622c1c33a830515fe0012583c6b515ff04cc505c3f51669282609880a500521ee400285ef07ea2ca42068b208f7300146718cf70f721ad40998ca6922b15142d585a911fb30548b38cde91ab087463147b999ee2d4c675847509ae1cb439d92710a8a150c57f8b07161a0f5c081813319be296c6538bf305de320a229c545185a459c687440b8a8a150c5df43db96a634aa014c0a50052128c0028cef07ea102a014c3db006a00a40198cef169e2fe42d283d087b734ec5d58d2b0c9e00142c38d17010a1ee440f8cef08f2107c2a2854315b22b6c56983c908a6101c1ed87d2903f01341e6481b8e5a1cec48a47f5850631ba3dcc1a503522fe4628840d8b3e0a348f340a5814a1ee4206440b82622d3a1edc81f076a102c3af856500a60f6c62247b98136067c09880ca81b715042a184fd01b51df61418c62892b04c45a5440d976e026c0ca8543178a2ee40bd8bc109ae103448b847317620f1e94983c6881b2ee45e28bb71782135c21087350f7215042a180db8a122baa052c09b000a065423884a5178a2ee40bd8421010a036c20684951762162401a881b0fa61f643be879b014a057c5d68c4905220a5c5ce8ba1100e2e52206cbc5013606540bd84210a862f0426b88d50fea2e542068bad02be2432206c033052210345ce48d58a82150c46a8a0902be490c5d6871314151fd62a18297175a057c47e40db894a2ee462a87d3178a026c0ca817b18e61c4c139859b08e20e842468bc101b62e941ae87e3973a09e45d040db89ae09cc06d87f50fc628642ad8c4f214a009c027881b1761315662a8c73975a0a145d04c5584e6026c0ca817b177231245e24c4f972a0a0c5d04c498e261fcc40f8471074212345e084d71432036c2f78ba506ba2e72622c5a7220e341a615c65b181703841724bfd8646424a5f5c7130f41094e2c882529793150c0474bb3981615040ca854322fa2eca5ddc7150a552e360248c129717103c2b4927896ab419c35d4afb82aa2bea5a9c48f17552c3e2b4826e95d3017c88349158266239e36c915a9053122c2a18545101311a48a784018ad634021e3d155078b1b3c8ad425d8a8a2d02002c25d078e00142508cf2800b0f1c12e8471000a2e345b48d19094a12745e48d370072107420083c90b220f12200c25d078e12346978b691a32127469b84d7094a2f2401c80d9099e11c43e987d90fe61e1422b80f70c9a057488f8cd6878f09742008d37093e100469b825d091200145c68d3f179220a42008d37101233cc12e8b691a3215042a285431a5e03641e384171a4603245a98ae907d21be4685853107ba02c4430c567255520a618783c4878f) (ReplayFast.packedGroup 6 0x15142a1840b091612147e984531859122e23885450a8630546758453845a11a4940914e881711c4078819b0a8a1cec2a18453182a102c675445388e203c40cd85450e76150c2428fd3185a102e1df9101229e455419a857319b1100620381c108e22edc6758bf51842100448a85c6880311c45db8481080234aa203c1c108e211ec23b847d17ca305467b8cef122a171c200c6cf25450f4e2d18c528383167423883d108e203dc2a2854307a607041f78b4b08fa1f845ab43d387a611c407883c7080234ec23e8d2a8803120c23b8d3287a711c42a285430383340423440f78ac21354245883109360ee420384530b5211c40e08b250b860f4c20084a9005603c489480f7045a455207bc04f0b4a102c60b8c2501ee23b43bf8c190fe62c5a203c4d50942158207bc40b01ee05740ad90a5080e0a545b145a1845a2e1a2b0c3d308022c8c26ac4d503820fd459244998d66134a200c54514110f4e24c83d308a6100441881c1164a00b4111858b0b86206c2b1840b061e11f4934449987a6114c0e08b25005a162c2e1849919fa0c3c1828c9518191266200883107a6114c0e08b25005a170c3cc878307ea13542518563061e346a1e9c1c1164a088c2e185610052158c1e98b63036a12940998c0d049212644a84561880220c4078856108e211ec1e384d48ac30704592802d0446168494a85608b4307045928223081649d460686cf005a162c9348309242e101a200c401188a114a200c5450a860efc88085610b421714238848508d2453c20084d48b8b07045928223005a4a522d0c5c316a6158a26ac54511f9126602282fd05d6101c2b0817101c204321e9c5c300522d8c2b185410a8a150c2388bab10620f4c8b3849919be11cc0b98d068933170c0148b630ac611c45d588310a8a0f4c8b3917d08a611d423c8d07171a337a1e9c5c30ac611c440d85c30ac611c45d5883100522d8c2a0854307a63054239817318490f4e23885a107a511461ef80092151102e06c80d70b8a20c43328560880f151466243c9a18e33320e0c25d0382331c2288be9080e33fc20583c90ae2159c2a185c301922d8c6338029050600c45d987990ef61c4c20792790f4233ec66f8c43083e4ab20e0c25d08a22fa42038cff038203245b1445184ba1352203c25d0e86331c63386350e5a10d42e1873f0c96305c20583c90ae2029448a8be90b16070410e828116c631cc67d84070ac60c243dc4407876a06942a28543093220c44738a6d14ea29dc0dd840708a2492a473c2f105fa15845fe8c0c8e87097463386350e5a10d42e1873f0c96305c20583c90ae2150c48a8be9043a1d0c014856316c612645818c731062341c67d84d7135629dc0f782332126303417585608e8709742058c17122a2fa439684350b861cfc3258c6700ba0f242b98743033e1ee417b83030ac23034191823305c20d7415b47b98c6a150453685ed887629ea0e0c3c90ae6170c2c580290b8a0c2401b828702b234b40e045c58a8a150c06a80d908de20c2205c3c90aea114c2d4825d081516a62a285430c9e194441891010ac1102e26a8be9034a305c02e84530b0e0f242bb85750ae615c405285c30f72239c01485630b522d8c01f840b0b8a31cc4188cfb076e15942f78c43011a009406a80e118ce17b42b048e789aa2fa4229872d0e76170c187813514f230323dcc5870f221ee401b830f037e088409a8c0c9013173c33a47b9905a1e4460b8587079215cc2b385c30ac616a401f85c5037e00ec66f8135181a1ad493686748b8b0be41828561181a0c8c84b44d5982e0f242b3822f231d0f26396873b0b862ba460b89930ac2171460683c917d212a448a84530db20c1c3e643c9932615842e28c0d15d2305c2e183c909aa0c1417e80290ac6114c6638c8d16c50f264c985610b8a3034574872d0e76170c1e48cdf11ce1ee21e4c9930ac2171460682210b1624844188ae90b8600ec0df87990fae0f245b18029135a2da467d43c98076162c57485430792023c67d8417019233fa1e4c9930ac2248441883c908f604c440449ad88f62ffa4c9cae9182e01740cd873b059604d419a807f03fd17b65858cfb076a0b2c0d5808d13260a3c3da81ab0aca0b542f68a20932702345858cfb076a1cd40ca8cc706ea0a040dd87910aca17b4149826e8b5726b421d89928b53087463340a58b86169c2d585a919762c9457480a5197a158a2e2cae919ad02962d585a919762c9405285a7182e135450c822f231e24542b58453060e0c3417d8c0d0b8a158226ac2f70606158426a8c0c922b08bc93345c58e7e067c60b8cc706460b8c170801506ba42dc10045618a8a1712052c5a90b56170c2b08135164a32542d485ab1a32114c67989150ab215142a1802b1a16286467e87990f06346c05288309a37036423e80fa9a1716ac2d4856119e624542d38c9d1a16305a68cccf3122a158425083c49a1708b48944cfd844606fa679c5a90b5615841fa8135164933a693281be99af305c26ac23300ba1352666c03701f533166639167182105ce0b9852c8b8b321c8b38c088ac315842e385c49063151461091671a05171641885ab0b5230342b08b25045633142ac85c30952158c50c9093005a0c5c0df87970f8e17141a248318b5616a4606872d0e76170c3dcca7908a5171e07891548ac3331449085a904ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa6908859f0b2609140f481e704921674510834d122a0cec21a861d13d21724754523187ea0fbc8284dbda19236f44f3521787ea0fbc78b52139ae63c641fa8f28a423159c2b4862ea3f7172440851f186d20682408c751102215428f6c0e9034123b602a88eca3cb048419b51e19a8a381c1f78e0aa3bb04d41214d099a121e423e7c7cf1055476e7c08f8507d2363a1afc0e906bd368e2b6856b0e821cfc39c81170e8612f426180e708d928460da8a111ac20bdc6d151bf817a15b42b387410e7e029c056816b072a06848df9149239146fe3a0873f214248e40d091c9028207cc012478b81e61e2a3c3c74b0f0d462e1f080c1056546160348a208d270524349516f844e0834765514980ca07fa791cf231b5a08446be4f238452083c7a14ef592f60b0c5684e559e46395417d8ef4a24b00f47f7511784724412864d0c9057e0b0c49f510187de37c2876c15106f143268648978a1d701a40fe4d639ac608446bb50e7956610ec5654dcd817e37326bcca111af13c7e6b98f1f1e3137466e88ddd07ce37221d0c151028e0e8286dc06709760f8a1afc35f05c9432615e8a32923b3a8c48e8eb8a18f02f4856c44b01a1429e3a3866d0d6d427e268844aa137373c4f4509780123fba836d0ad03c53fbe045816b01653fb626383dc9fbf47843f64fd38986277a78fc3e91e3d3ad64ee83d713c1398e73189309d5327a469889ce9cc70f5c49a4dcf867e273a69fc1a31a7d373604682b29b830f5c25a4dbd925a0b044d94d698d361ada501c197019528064e18a030cda28026a8c0e708dd34fe5aa85509a73079c5214d378ad2159c06580bd0c5d1aee34d86ba8f97002403387ca9a6b017c8a04d318e9a1a6c31b86bb1a5f20e44124827817a0aca408c811104e18da696c6d70bd134a678780c91ad9349650a8389146d24ee49c85c91275348e157862e9a37275c1c089ea9a3306440654d0b80be0f8267ec5690ace33f2680c97d071a231a67fc04b03910b4e06b82d299fb0abc0fe801304d933ce04a826c988b064484f48ed805a23b251ecc4514790986899826099b31ccc91b4cd78afe3f7a666c5872599113e278844e83c308440f049ad807226b2662c1a3249932f628992128f0f0e043c3484fa4c6213a53ac5af14e920c607488308f9b068c3e64cbb8b1633f25ffc03517fd29261d58a48996702dc8f647df87221f7a64dc13f237d32360d68e62892312446594a19823a286206dc51101b5290e08a8a42891f123c8a44c79872647ea639c1a323b920ce0d4883295cb01045724c5d852648c224bc0f1092d30a62a1909a880310046144c539f120a847ac4c438322033a610c89f086e226a60cc89711760e1442e4c17850209d47bb4c1587d60fc478b4c0d90d60af443e4bfd87360e8c0a28378973b491410c82271aed0436025817502192d8e06e810c96a716bc2d8874488b3147c22c431f8d360c7a592c2410b32091a58bc08d011242da22cc45914f52b9611e90fe94f7051c2744a778e721ccc333911488c7019c1ef411b802a046c2314a758be2164c2c14a218b6e0f82031c063034128660f68336845708941159246923f02ec0d0491d88fe121475a49159432245448f83ef1239245650c89151b820fac6e34a199442247c50c891c944324546de4a19923e0fdc824491d923a416a48fc3f3123d28261f383f11e3d26ae4d583e707ca42024d5d07307e241ba4c9c99305f20bdc75449939cfe0c3c7f6495192a23fbc1878e8292a30be417b8eb8923f0fd41f4906c923b0fdc1f6904e922b24546ea83e71b9924561f883e51b9d242e11e918a91fb45fc881859924f923b610492e491cf010c1048205165523568a6908903fd20c60ca81931037197c17247fb835e0eec2df86e48f9b13dc2a647b98c96091431382008f3f3aac793830f20fd1d8e046826e8e87211c92a86838a86484231ac449019d17468e2807f015a029c2d4d09d026d113e22788030a95158668e8b0b18ad0b4e32882d28a5f0c3c17d8bd8881715142a1850d09ee2b92203c5410a8a150c485891d09e6247a1e3c0f70b86101c1e3840b0ac60fbc5ce440b878e101c2cd856117ca162c6228ceb0816070406c80370b522ddc3418cc30e2614bc2e2830305ee329c64186cf0b8f196c34545c5806e43240df452f8a82150c0aa815b19de127429745a9880e0f1c07b85a907d6339a2d4c0f70917032424543c7894216a407883c68b53170c63c45618b8612a407885a9080e100407b89150915102e20384010816158448a8b3b0452318a2b0c2032251102e2038561081603c42d488d517c9102e2e185630266102a2d4c4a1078d1586110822b17ca4a1c59044d5851242da24cc7fb1069114e2258d1e8817100462e8229043a2cd448a8bdc880303dc61883e71829070607b81c10802102c2298309060612646538135091512662388bb7090211ec6958ccf09ba32d2229c1c101ee114c1f3848b87de2cea229c0f707ce11c420080370b16070407b85410a8a04d46538221037e12643c987630b1602942a085d107d618c45d0440b880200dc0e0847101ee15142a18407182a33dc187847d19d60efc8808469229e320c06a857307de2cec2058c9b062e23543cf440b99ee1cb439d85c30db21f34653440787ce03da200c1c1080e10042058be5090a3002205c47101e2) (ReplayFast.packedGroup 6 0x1ce41a686d90b46116603f8248838f071c158862908b21a5c15e8a148d6f080c2c9863f19f91a5e15883ff038e252a259c14702f511664de81c7856218a40e384591f0a0af41d34459856218a40e383430e66116415e84b30c1228da22cc1c7056218a42e783431366277422c860913d511663a787330c3a19b435e883d10261fc463985492376234428384f507ae277c4f1845913c1071e15881c707fe161621d896e838f0ac430481c6821b038408641c785620ffc0e344b38e9e19b41c4924d09de141c28784f50a162a9447a8aa108b229ec2598aa287ff176c03f86290e56167c1ecc63f0f720d1c12441c7838e1d3c1588629248619b41c486b70593142c4b641c78a8e432c1588609038d043624f810c838f071c15883a90e9e14e431885850c3a2774164887b10fe27ac3d789db0a16152440587e923d646ec1ff83d90aca1b7434b88188d6f1524597880c8967113425943118e9e19bc2828a4a838f0ac431489c7038e0e9c3048310874f10ec2208a38838f18a42b7856d0ad61d0439f873906760cfc49f8a1f0bb601fc1248115235a28640e381371816038440b43118e7218a4692893f145228dc2ed807f0cda0e9c50f8347235a286412482cb144206d42d285a306210e9e3a785390e6618741d3869b0d6e20f441a88130ffe2064639854923621b7c46e85071456466451749c7856218a44d941839086060c87049c18a1615224d0c66f0cda26824dfc9c9136227044dd92590892075428c89bf209e103c4e383fd1ea528063378a00a49b1d3c336924c9a7f1d3c69f524d8a921c7e407880d1072208435b871f2271492e048826c9f13375475a82751f11490e4f58a37057a25f2920cc9b246347d465951d1821e4742906c0b71e33043c78c44d9886e25b20b0c6ff09b205828fdca29086e289a6e6c2bd1eb6252c4b7896d12e210dc3388dcca3a310dc78c4e458cda25326e6cf2b1b9a0a0c6488e44a39328c415e8976a37f48348c447b981a202ec3dc519988b228b278cc3d70d3a3c6241bc48909d91efe4bd82bd14690c463a3866d1ba20c443df883724621af2824c2b10b3a159c1ee8cfd125e24cc73183c3209133f62cf86290ace3b2c8d28cfca30f324413691778122032a6c2c21d040a3612201c4030ac9432e7c289fb086e27d27c2c4411f09402e80d900b07ce4002827c9bf086e27024d5c9ab20d20fac8284a4b949615227c0c9dd086e276a765cecb1f013e2e336866b13853e1621d89ec9f033ca41028f589eb746948bb47b18f621e4a765c21d04223b1a392c229041e086c76545218a42466229dc53b0e493be63a785509ccb1b8490d4e599f120fd47c0412182420ce267ec5930b3e18fc67e4e0189da122429a4dcd9f160a847ad4d69907235a26e3c7dd13260fbc5084d799b9a4722392c3a70e49254687c854c8fbb254472c87dd1e5928465088d78965f20845974da39b4637ac13a8e009b470a0c13c8ece9a5f09e46f74ac98c6e34bc35e47dd85f60c3c77c47cd87ca3c6a1fdc44723f50ac62b382b11b8e36f468580bd07f616742cf85930b3615bc4f389791566368c56183d70f9a2b2c55484cd086e399455d47cd8ade368c561843b00da15bc2b687410e7e1cac39c813502561b640d0874315a2050c56485cf0e9e24043e687dd230d39961e18e65043a3c5a78cd1d108653ad62e58f2887f7371c6de80bd05620fec161896f00da164c2cd856f0ace1cac30e87391a16368c4b987cf1d523bd23e7c43d0e9a172431b87cf230d0fee2c9859b0e561ce41fd8ea9826a1b621fdc9dd087a24b42e685671a1601b42b7861d13d21d3431b88250fb6368c75a83fa9ccb416c78d80c9050638ea6eac5cb04ea3e141f38f809b8f01fc1584a09935641722e5ca091e310ac62e582b10b3a167c2c989e712f23754554904f0b9e133455d83c31e36086c6e34dd58b960ac44bc90e70b26167c2258cfd9baa08a410e8d728f97063c19c45cba4220ac467e8827017a15a42b3873f0b960b0c7328d371b9a1d8c3e58ea9209f134477a4ea992da25bc2ce85930b9213344b883c3209e131c1eb89728b970ac42ce85930ace24b42e58e65099613144ed89df07ba3ad42e683c3209d172e90882b119fa209c05e859d0b2615a42b3873f0b9634dc6e687631d521f2e3e583e08b970ac44f4874d125a172c90889dd0b3618744f2843f0c6e20ac409861713ba10fc2b787330e5618744089241034613bc69b88d1237e1c626eacf290436375267ec2b119fa461486584d11cc9432e158859d0b3e164c7328ea905863bd44b685c9099a490c4b84ea9925a276c2e684cd13be0f0c82784c71d69399686392108563167c2c98249069a48442cf8593048a07a451082b11d520abc124859d0b362b4448a844b1a6e185c86584cd14b2240455d81db1cc9491e3a88550a4831d442a44e5992a23962158c59f0b260ac472ac34d0491264e4c98e54856348442cf8593048a07a415881e7049216742cd80d1235e490430b4e658cde03cc7325241886a0cec30e8a210896133492090cb03b634c452d8aab157a240c1e180f31d36355c1f78ea2a1971ccc39f872b0e72149c056812d0e323fbc8654d318b9234c2732ce6504ea396a921c3c31f0609d478d5241951228fc53f8a810b9219bc1e19068a46f14642754ea99d52279a0c5c18b0865)) (q (ReplayFast.packedGroup 6 0x36f40c181c7062a01e40e680730586043c3138625089228842f38b13099a0f4426c8f88862b0b0c0e3887b03060c540e386270892179c26384cd23960f7448a4315838e034c224887a8587060c1d38631021e0b0c34b89c1017a1adc77a831512de25dc03687410c3a0fec3e781a312e6231c0a187ba9383060c3188dbc93570b3490a46b98a1a26021d3c183038e0e9c34b8079039a060c0878ef5038e27044bc8a590b9e0d0c0db81351e091a5e1d390c7030636f22c2c0cb017a36f21d3c1c70306189c2f381c70396189c314810f0c3a1ce48e483a70b0a0f744d58697234a18fc765893f12de04d40958499066e257234bc1c70d7116160878629074e189c0e385850c7e034434b89e381760f822c2c1c7098618943138629021e342c1e8863f16263e221d3d1c90b0a0af41d349ab92e60af451647b9a29a08020c1ccfd038e1d04399873f0e7201fc3dc90cf03051ee631f872b038e18a403f87410e661cfc39c89ab219e1ee21d3c3a71461275e0b280b28043008c01082dd222927563128618937f26fc220843b153d26fe5588437154d26e660b8f0f04ee3b5a4d5d0a5224201ec0694951955e10dc55049299162110444e48d1893a122453b47ff8a4e496238ec50f12a2331222fcef90d322d5218ac8b5058621b2087c10f08be1c742ef834d038e0c5238ec62b021e117c0e386250c4e1ffc26889e50c3a234438e86270e561ce408a8f4b066e196c7ad86410db12346087862b0696187438ec4c90e391f0638986908cdf16bc2f2410f821e13340e3810f0cde130c3e0862b00fe234432080d301a2065c05c892913ca130c30e871c92530d1c09b8109020e02ca468c07f11a11c764ee843b0e39234631383dd0d71210e00b83e08f8319bc4f28f8511a21f0442148d18986043a421c62b0c3a1c723e0c10f09861ce431586270f8204d48d288528f83071c31383dd0bce1ae631f869781a6460448a466f821e28e431581c7137228346de807f10fe060c4ea866f0986281a337c61d13fa126605b843b1e31060e08a8347026e479c124410f93d2060c22f84490d2e01fc06880bb032e189c26380d30c5649640e3872b0e7244843e087b90402170c120833b13be27744f089bd139e1a64087866f09321ae23e0c347235a04dc07092a48e3b26cc4ee89e1241a273a34bc18308be189c31285470c56071c39c89df0bce496422484c71eb60f7434b813507a2214c951871d0f1726ac504471d908619bc4df89288d2f034c8e5891488bf28e44f3431580fe28bc1244183830627a2189c1af035a09020c1c9e5137a0c4c67e89df0c4e189431581c70e720c5419d8dcf0dfe46b44d9888113ba0b2c38e858305b2275c0c18c2913c6276c2788c9b087248c20c1c9d70cde27ac68d85070dc244e40c1921a862b0c5467e89df0626071c33789dd08be273c34d89db08720c4222fc87d0c4e189444085830e7204541a383350e3a196c16c8b2f1852103c6399014862b33f44ef8313062a34944e78f850d360c444ed431593be3494315874f0c4e18940e38733136621f444089dd0b063e1418a89db0a0a0c442a48699101627843f4845f1966278a18acd252486141c926837b14f6346a189ccfd13be18ac0e38315137a189c31287330e720c4c19d8dcf235a1bfc50c888111a2290c2c18b9d1fb21e2c09d89d686270c4c468866f0e9e1a5c6ae43138c4e18943998739022a0d1c19a86ff05962344337874f01e6357440788810f82160c5ce8312862b26f43a7866f1a4a24b44688d5d062a1a5e4078d69139d0c56337874f0c4a18ac0e3873301e63574407887d11021f0441c91150d2e2e7410e83149a4b0d0c4964cfd838e21ea1d2c7470cd60e92679c5730af218ba639c9dd13b60ff44f1445f88be30a2629d0fb039a01040694b9d86f60dfc53d89d6965f0e6c68d8ffa823b0cd4199811d03f929ee16c837319e60dd2525c19701a1271e0cb80ce8a271ccc39c82d9138e0ce20b0c51302c115363a3854c9473071c318887a945f44848f391c4943f045c269454d83461532500c57b0c5d273609d837f221d271e0c7837890873e2c50089cc8e3f17c430946ff835e06cc199454d8716143c336871f0a990e961d286e1070a210c37f49c18b5e178a43fc5af0bc121ee2f8861490330e2c468410f821e370240bc1e900d51ffe43e88810b051c760d983bf0cca160a315c629038e18ac30a47038786401a36ecf2107d23c6a35ec5c90b9e24e235bc1b1035e209a34bc6bd0e3a1ae21ffc7150d190b260e3861485632e741129244838f0ac41ff82b10c520b240e384d9a3f60af426c896e85933e040e3c2b10c7a071c1ff82b0838f0b2415881c70c5215a42b391c90892131c5898cfd1eb60f742cf859d1baa314c49f42c98562071c4f28449098e13341ff9048838f0ac41ff82b105923e1421a81c70c5215a42b387bf0b36167c3049243099e11046e68a2685930ac435b82b107fe0ac40e386970c521b744b7897b12da02dc2ec894b0ffe19a4164868124850b263a5838905921c0c42488130f5d1ffe395861d0e721b641a584c912ba3c644b946978c5228d449f85d90d2d1b760e382b10c521cac30e8739136627744f485d913b61b748dd87ed0fd21ff440587af13d61a0436c834b0992273c8d889e08f5f1d2c4e046dd87ae13244f046978e56) (ReplayFast.packedGroup 6 0x119623284ec9e6f02f431a420b84163af679b8221042a3af27a1c3dd13ce26be2dd874493432d4c2f04825934220924acd16713ce0ae248ed25f004a459402e82b890573ae4830891c904b296c4cf8671135d205e2e489588fe3081410c8f4280ef01dc40b463b8c3e1d342e4863b104a20ac3fe87f0a3ff045409b4db5a05641041fa8db48fe31fc40c54fd78cb2119a548c9df1522294275cceb920d1210e2bb88428f9f187c3e74fb78ae6278a73acfb71f663f5c2428e749f6312047d851fd8ace15c4309420b9f36082c77051fb933e17244ce4fd19fa23ed423d8e769f9f3ecc7e7847b1ce947ae2f9861297df1d342238beea3cb17642e986e4a38f17542ed86e4878f0f1c00247718bbe1d6432540ff8b2211ec06c929081f30a0c3b88070800303fc00080f896fb06941048055255206e245fc751034622fa2d7c5af16f915762ae81790a6939ae0ad815f1cd52a3e47b8a8f070a2ada8dfc8c712fa0e144b44acb959625da805cfd51f7a0f9c7d94f6984fa3da27e2cfb51c36107c7e24f59a0163be480383e52019348e10682271eb117ee2fd8d229b9f1d5c6e747478e9e1d1a506c74d141946ee3749236a333188c8dd411b8d4e046a65dc02d197514863748520a30f1abc8f250eb8b7e43aa8b9c395245d27662c989d8a27301cc8ff51279f363e541f38f96a21f25b4555834114fd43f601e80c921f93cde79b82071dd5413e31e904e8417082c79750fda33a02ca873d01b1e82082c78150219eb2081c7944f89937e3e224e8c42308323eb24dac9d103aa26d2765cecb2041438602f8a20a11b164c30a508587ca0fc481a4dc380ba370a582c5010a1a2c1275cd08508f63ae27a2d10b1b853bd68238f4704163c52739ce731dea3d12798cf311f4d3ede7db8e7908fe39b27dbc48309023eda810cee71f96082c7994f319dc6082c7984d9f817a032a419c5b903f51eae2f787ab10651c963928d9e9a4716e469150099b263e6c10b8f2ea007032c05e91869f0316dc3174f2d959a0d045424d858346231a6a7cf9b1f2a0fd46c94d4b9a960f9c6a74d6387ea0fa48394b098b9e173458447258e4a36146b147718ee206e2746c58d1e593a267448e9108f23a326ecc341139d35ee10f8d7a9b8716e40fe4d619ac2121423d90209ac3402423e90029ab7370c6ab8d5b08f235826e1cdc3090a11ec6ec4dc39b9211f46e14d9fa11a367c7c08d66a11b42348938ebca11b088c1048f369f57367c1108d669ce73eac7a24e6f9cde39d473687a91ce53eae23e84851f61076600681d89f03088c1058d7a9b33193c33b4d979b323ebc7d58d969b333e047d583e51b313e067c08d9a9f570fb41f98faaa0df068c8e3504f8b5e41262c985e495972b2c1608a30a0733da47d3827b1dd5405680a8d9b1f960fd47d75015a02a0fc41fb8d96a02b367c1f98fb4a01f278c0684fbb9f76367c6cc83e71b2d3eee92483ef07ea3eaa7c5d1fd09a539668008dab07ea406a6e7c5230aad2bde2e785cd15ed363e6e78d8b1b220fc46c74dcf9cb20fdc6e74f859f0a36e46d783f11b653e167c283f707ea40a27c2d02f07e640f253dc1b314f52e763328b9c9f030fa47dd4f539f2a3e5c1f48d929c7f3d4c71f8fb507ca3efa7a9cfaf1f760f9c7e54f1989ee2b6a50fca1f026d3be680583f107d63ff2234c0e708d13abe007801d01652fbe92385c917dd3a8675784791d413bd687e8e729c7f0fac1f88faa9bab0fa471f4dcf87e63e0a6e6cf731b120fcc7bb4a099412108c20c9026941340e420b902c8b8f026c14e45ad829628220eec5ad03b90d6e2cd85c6863f107c8074189863e06241ad4dc189da14aa6b4c1b1035a0a726aed0df04b134de1bf838112090c9e1248327048920d641a90a69a4b17c43084d1b85320922639c65b093a1a3a60bc60f0b051bf641086fc94f729ec0124a018e821cfc50091730401117e3a7845e973b03b423643a788761d3c1d34b559e3e0c14567d05d20de0fa46eb44d98c7a13621ecc07f07b10aae05b82aa93270f9c4c947478e8e2b3a597c41d08523902589c2d707392b26076825883bb01640ee4aaf8a1e46fa54bc59b0c2129ee3a0873f01ca47b2349c14d0d2529de47f8a95070a2b3a51cc4f7154928be2e4874d1591282650484ec945b296454b837f120128363a78aca941313ac22d8534940f02ec0354a0180ca1a5a4fec0b10195279e2db83dc90ff005c009800903da4284035484d914210dc44e42db8366160c16d91b28f73223c45c866d117912d684690e687b30f6426c83d9096a1cac3a087330e7e300c2f88245229a18ba26cc59310fd0f6626c87410e661cfc3958739219e0f6226cc183053212d60c18739235e065c05d80b9062a34dc43f84d9035a070c3dc8025096a0d1c8d682d7109a04da315cab9159e295c65e88fe896b46bc05d80d3062a34dc43f84d90c56346434b82470266060c0e180b9032e12d422584c70aa6060c3998cf30bf213ac23381ad0f72009407782e113830a341bb47b98aea280226cc7410e661cfc39584d88d2f1d04399873f0e561ee22fcc5f9082518ae14b818289b3092412283470f7112d618a80d3099a112a1d3c699030b0f5c21987ed0fd21ff440581851b81022604580890341062e34c83d7031612d218ac63f01a5060e31581828587173c4bc41838306))) (q (q (ReplayFast.packedGroup 6 0xebc0f28003095a30f43e182771365000e0f2837b18c2064c1d78003051a0a6461e87c316ea028c64092e325ae33d45d78179061a056446c40a396ea0dec02183ab03260eb41d7835304ae28743d383192162329405188fd175e05e40ac88da8147010c11c823b16722c34678400383ca31845f180030f860a4c5ba80a301560c2c17892b281572f8c0198043040a09cc0dc87990ef602ac0978b3900aa03e2055c3af07561f0c1e78ce1010a09cc5d781590141028e1d583af18c2000c3e185f704e20a4c5ba8be304e607941bd8ca505fa028c5d780ab03bf056447240a398c2010c5f182050066079465282fd03721e643bd83ab075e1f0c1e78ce1010a0284051815502be106c6768ce503be32a464041df8e6e0eac0c983ad180a13b424f8c0e800731840218be3040a09cc0f281d307560ebc12d8c3d079e17dc1498ce104e22dd41da808503be000c945893e83bf00cc021820504e62ebc18482c50371000e5ba80330036318402182050ab6320417882cf037209543c880030f3a077a2adc3ab075a0b7a167cb7507560ebc1788a13008600cc17882cf16fa04bc59c425b97c60dec1d583af04960a7404d838f19020d4c1788a1283cb31840218cc10fca30f43e1825b1672015410781e504e60a6c14b8b7517ce156c5f141e598c233043f28c3d03ca09d43fa8be283cb3184021825b1672083c02a8cc10fca1f0c61e81e519ea1fd45f1802d1012156c07a47f58756064c5bc839b0732300c90a425b98c233043f287c3187a010c1d787f504b62b945f1820504ea01fc493425b8fca010c139829b052e2dd45f18b4d0066096a3facc6119821f943e1804319e208443fa827305360a5c5ba8be317660b163ca87b305891fd66308cc10fca1f0c3fa920118c233043f287c3075e30f413c8be303ca33d44048baf061e26c2404c3ab075a0ebc4d8921d25711fd61d58b750fea308c07a47f5871e32045ba8cf100861cbc1d6873d075e445c5388ca50db233d418c86b514451f9614884ac84b7096c02c8d3519b9096e61e80430f86081412d47d7833a033c04d8e610f9304c407a47c380860a8461e4169807e2d8c0b481228f6b04541d6874506720db441847678c46483233bce6b1bc20574707467592122b8c2878adc806f1ed46778037000a19dc33a8b4e8ebf06a4041875e806f1ed4677803717f2242c3b347b5806e1edc5fc41c18a8a4aba01bc03703821a1c67741c183821d9e33b8b4e8ceb0f9c12e8d06838300dc0648674806f00dc41a82030ece412401b81c110691d9e0cf83db8c8a033a0e0c5b518de081461240378ece2d3c2a183db19de00dc5c58d16806f1d9c5a783db19de00dc2c792871a7500de5c480850ece2d3c1ed8cef04ba341c1d98033006e06940de87990f921f0c3b4805903824a1c3da8d3a838311c40e0927f00091f265e780288f6b1f0c187929087b71d9c5a78b89006600dc2c881bd0f321f5c1ed8bff16d2345a1edc5410e7611c41ed8d3b176e34ac23d80291a6a1b2c7c543db890a11e41ed8bc48ecf01b416ac19f019500de16a80370b3631bc1408beb19a519de2a283f507d200149578d068ceb348457f83e507e600146838d35169d00de01b82d598a209d46374037806e1fd45c440379a7641b418787c31a121f24139808d0cea19dc64b80370f6a0b541a88b06806f0c3c01b858f0f2206fc637821d215e001233bc08d04e61f9233ac08d1a1209cc67786750fca325a33ad06d1a761f0c3e48273090a0c3c01b858f160e0d4416a87670f6a1e5c41681bf0cee19d440482030df21acc43087d1000941b66848273178a31bc141906c99d3163c6748d98a0db2e240468b45808a2d12684ccd3050231ba3e1c0d901ae1f0a41ac005043a31ba3e4c6510c9e1f0e64b89211a55157e222928488af193c22b455b8106096a2acc14b01dd096e2af855b0ab241b412d455f837a1f0c3c8855f0f4a096a3e1cd090379062619f82cd0d361b8441a87c30f920622342c6850cfa160a95ed1150c954abe2d983dca543053c95052ad8126104a955c7590eaa1a22953c65918954a8e2b785810d114a860a58024a37349e406950a98dd213b2378c15123711bb637686f10b05013602690a8812f17d404b84148d4f16c4353858299f315c430a4ccd860e333240ac22119f12026187880910294a5600a81ed05bd4a4e14691f284af0a141a982a104ad169602785a5214922fe30f8509087e22fa942c7510a9d48868c7856723491eae0d487aaa36b0eb43528744a1fb18148da47718c521dc279bc75b231a112479b9265213243d458b90fd0bee186290bc0bd218a422603492849f0717642e985829efb1a8c36c4e7d838e4262729d0890401387e729830f05f239f26c5cf7d1f060fbc6c54df59bea0be470f46dda442485c36e528d826a04cc6e352858b7e0f82910cd771ade0f9c6b84ef386ca4882729ce5305f63bca938c629218a49c415a52818ae215a42f352778cbe0b8205fc013017e07fc862465d8cc219743a252758d4e1d1433084bca4e302fc137526d8476430a32bc5b503fd195632b86550e8949ae2d18690a4d31bac1bc5265a31a0a4c79b525f8b261782924c6a10d3e160a60bc607182d48de3ac916b0d3e19ec36c52318696214a69cc6a51a7148be3ad864aa43705e490ac71702f545960bd809b01e9) (ReplayFast.packedGroup 6 0x4f444483fd221a20143f7884d196504f644788a109b622c421d83f9027e217c1df83bd04be1bc4456813d117a1b7c26d88b10e960e2c0d18161114a44d426787b889b7136c390c6291e6d136e1fc813f077e0ef412f86f1115a217c45e838b1142008c00c801f002222d43a4855a84bf04fc2b6801f0af6097c26d826f231a184a26dc13f24ca079212fc3f9027e226445e885f116224a43c3413f803e15ec1de83bf027e22b4378825f116a4634306826e84bf04fc45687f7113a0ef41df851d114a13bc378889907f2217c43688b10346157c40690f709b6223a09fc3f910be21b445881a3114213dc21d854b101a1f9c12f813f1169097e306889d11020ff404f842c827f228444e83fd10da24a439087170e0e0fe442f88b109ee068c05e857f004615b42bd80110c62187c3a8855f0c2a04fc40688990fce097c422842d05660b8c04d81e7039e0a72390c3f910be21b445888a10046006400f80110876378427b81a30a96202c40083b907760ef482a906b20ea20bc1f3872120f2204432288b490db0fe442f88a107720eec1de87db113a22b41fe85011c3e228444e87db115a0ff429188a50fbf22741dc83bd109a383a3edc5190fed149e45289cd111d0fe61fc886d072e02c46cf87db1162149c0988d4c8fb7228443683f90c1a22d430f889d234e10d43a88c2887f322f40f2886d017a1f7c44c80b11b3e01b48d3843511420ebc3148f37113a22c428587af101e202c3ed8801193622b42a18d930a3e051c0d088a507f20f5c08b88a890db15b42bd86190ada15ec30a80bd077a14844568d61110222841d7801f0af618a48b0918d171209bc44e886d22c645cc1fe888f19c206dc5f64d618ada15ec30c8d61003e15ec8c6826f0afe008c1719172975f0e543094b8b975e2e2a735c1550a6139263a785489beb37d472447f7877a0efc3fb4e4da32e47d44174e2787720eec1de851b115a0ff427f8e1fa0aa41ac1e184bf87ae229425f88a89c1f0f0c2a990528ce30eec1df869b0d32225412c88a882c303cc338816098f341048218473205d30a645083bf185231e4456889909e604fa28dc51b1b2537f61c291889bc30ff42ad4dc591321b7c37888ac9b27051c90c4d7ba0ca37141f7904c9ac315b42bd86149a7702c430a42c3a396207c0bd405f8586017c84480bd1a7535766ae830b171535766ae8e5b05ea39326aec2f3061a3bea69dca2105711c3638687070e8934ae2cd8ce49a2f192c2d987d09a0f0e448b84c6198c20cda67ac75510c131862dd86af21751fb6384886085871fb469a8cf521d6017c03683d507c2159c161918f18c10b0e4bc893f12f625bc161843d1fbe46623f6c06d07aa34ac21a8b411a0e24fc4b7896d23321fb43ed83f9098625c2683c05f1a560f842dd8b411086438469a90eb04ba0eec063864718c244143068d070086083468b4d07822e01e43a287bb0e86444c68390dc9a5734d467a90eb00be0f842b985671682438432587550eb604c409a84b709860f449558d2b12ee25ec4be897112de19ac21d905d1d5a11ec83d4d2b97361fc2690c449245d345e0218211026a32e248bc4f30a1a141448b4d158f86260265ec50f0346468a630c1350fe31fc48b78c60992f26044c6894d197a2322640cc971902107c637cd15040a31ba68acdfd043a3792684c429083e3452683c7bb0e8a053488943f987860fe267ac4c9168106d670f81b499e317c42f9874499df33bc6de4c418ace3102677c1830c7133b615691f7160d339689985830bee42da670c32b23e133762f885f723211a062b492888cf719ec340858295330e2c54c4cd38512445a55dc23924cd28ae51582c1157533063ac92bc995348f429a45ad8b5a14c2602c5f71809329614891f2992f325c76182111e35325e10e82051e993206640821d040a3d5a640cf2504223b12637c2111bed31863f88ebf04223c12628c1830c321d5432547f1843a1fc261ec2111e81309658b80b298470a2c6484c0f8e521ce43254c05960e09ac04882b88c7302f415c4445888a143431c4bf98bee0a4c3b14bf7868228fa161c5c905852fae08a914882431abc0904be79f220bdc73c41b5836a3c725f1c5a303992f162ec9248976715cc2b585e0975f0be4185830f1cf52e2e5c582f706123f925c5ce9905e23a125c4c1e705712df6352923096eb35748694b4f8ad215e43484b4d82b223c64728d3711e12ce61c28a46961b0eac0c98297073248541cd4aa987562fda538c2a11619288e2a291ee943b15cc2b585e68dc7197c17344db8a222732218c56b0c2104fe1fe86e3027e326c26d8805030e1fbc21843218c9e03641904a138296116c27349b180164a5a401c043163e083c5ea44db8a9e200c26d48fd85f63bb246dcc0301a520d65ca852f180120b6419913f0c9506261c081889013081c1048d928feb35ec79747e589be119a3e1cd611d111e9e43085e68bc72e7412c455b913a226c0124455a05e40a41f59024879f15f42b78618863f0c7c7118e27082e389218fc31f2002106c7ff431f884a0c7a167c96d144e0b0455442c58aee15bc2f041b5836a387c7f582f71d49096e2c48e8c84af15c42b485e284ab15f42b7861083cb15ec2b6861083c715c42b485e082330eb408c91ed0d4a0cd207cd1f902f102ae22a81e2814700b4038400398c2)) (q (ReplayFast.packedGroup 6 0x4f41d48357059a063430683fa888b068c42e43fb8ea222420b0c8af063604f41ac844502c2183442e88b3116e068c31083fa8dc32174286889a888b21ac18d868b06b22174459889b0346188416084448d17183409e431b90fa06cc0d8813d22ba0c6c7578786827722bc370813d0d1635a404d860d10ba22cc44d813b034614342af880d21ee058c3c4c37f11191a2e345887c8dc306cc0d8813d22ba225a345c1b3036204f48ae8897036206b442e83831da209cc3458eaf0f551a2e0d8885d07063d82335c3830f0d04f609e8273079d171e9548cba86fb0d640d681af03620df4771454986b206bc0d88548870314fc1ac81b3035a06bc0d8908f05f20df676882a11d8104f61be813d07020d342e343818702171a0b0c1b3035e0d240b045c7911a22ec1ac85810ade06bc0d888b70d1619b42a4cfa91e8e0a847bd453f86b206cc0d781b11ed63e341508f38870315bc2be8a7d0bbe184209ec8bb070221f445d813d10ba0e2c4464381912e0e0444644cb8bca3cc21bec87d06fa1d2442e437d86fa132c09d889689970df40aa8c191176132c2a48849112e22bc370874b0a7d15263c4837d02aa306445d84cb10fa06b40d888af0b8e3312265c8bb06fa055460c886b035a06bc2bb84cd09a2228c45b92a30fa219ac77a437d917606cc0d88371028a0df442e43fd883e00d460d437d86b206cc0d88371028a21ac1be889303aa15240d6887d1156140c14e8549115606bc04784cb1eaa0ff444d44cb835a15bc2be81af0aee184429885330892132c61087d11d950ff61fe889e8f971334299437d836606bc0d8837306e21cc43e543598d6e221a18ed08310cd0c6e18d831d10f20e1c42d431d86fa0dfc42b431b90ee222c1c18858831b0d6418d831d03191fc693483988fdf1fbc0d681af21ce06b40d790208fdf06b40d785c321ce08541108ec68fd73bdc78182ed1cad1f9e0d6856f035e15dc2f286d704811f7e1fe8e4c8fb715f42b786148f0f06b40d887870f561ee66f682791da11eae13a82831c051e1e0d681b124651dae0d981b10726457209ec1b303620e4409e4749816235a22a4c1510a910336008810523aa495c05380cc8e3b004438e807324aa46cc903471d8022034c06880bb23651c6e16b83788e031d3c35d411180224a3c08881132366471237ec01100fe16a2379c5b5046e454236fc37506e217fc648467786fa25a2253c4a7079919c631f86470ca918de7e38fcd1ce220fc773457f8d4217022bdc4cf233d15d62ba89d11f86105c7d945759f823f2420e8fae8adb004437786f31f05156e33b8e5e8a970e1452e4549836606c437a83788a7f143c38045278b261842292c5251b5e0fbc817452587d20f9c6dc45238346491a28ec3ef1ff9146e0da89930fb9126631184988a2f0a3c77945159b520f9c6d644f387d20fd480644db8eb2177c36c44bf90121fd2219c3f51f0d10b635283368857424471443f9a05a11e481f43bfa0ca38ec2109056877b10e412f43bb8eae155a1dcc0b11b3d0e966d18f5f1dc209f470643538c422fba199c6fd101909461fe910c841716445ff41e5832a1d120b0c6a5066504fe15087aa827b05141b84033834a00cc04291e280471d2c38e401f8b2206f200cc7f1041500460118019003e00442ad825111620d4c42f81a302c210d409e88890a1a152c40587e9027e0794456413f84a222c41a9885f0346058421a850d0a96203487b813f117a0ef41df86f10fee1474293889886a7228409f88bd02c2094409e801f0af60d4c44c8b01089618341364353827a22241de813f117a14844568161086a094445880230032007c008855b04bf13cc920416184a222c409f88bd07720ef4450843b113a058442f8521115a0ff492790530a520f0c4524161913a094445883bb077a228421d813d111202dc3118539027e22f41d4857f004600641dc8575077e068c286854b10161fa42198cb307ae22b445486f10fee14740b0825905ce229409c8201112a0f0c3b58f4906363fa2128c13f117a1f6c456889d0eae097c09f88bd0fb622b444e813d11120eec1de8435089222d44508621016e0ff465987eb0fd21f9c41183a504a2217c2808e4d0e3610ac31b83c307ce2294291906a84a30fe409f88bd0fb622b444e813d111215b400f857b04a209c444c861524820e5c1a943a5827e22f43ed88ad113a0ff41fc83bb077a0e9471e84f9097d0fe609f88bd0ada15ec04d83f90ffe34ea1fcc13f117a1f6c456889d10be14041d2c13f117a1f6c456889d0eae0e9412fc5571b9e097a1d2c13f117a1f6c456889d027a222421a83a486a722642bf802307720ef421084291efe409c1a982e51fcd05861de83bf215104fe09f892902c10e964508cb307fa1fac3f3842c82c3058444e83a5027e1ebc45843a5827a222440587e903cb32cc4504161913a22b409f88b10a161d2c0b08549101a208438083bf077a1bc444c8381111d04fe09f885f0a3622b444e81e50a4a097e45288a107fa1f7a0f2c89d027e217c71388a082c30ef41df86e11b8904fe0b0813f09a222e209fc1610df20794450813f24b2145c45283bf077a1bc444c813d1112188c29f889d0a2a19c41d241619162068c3a5889d0a2a04f444483bd077e2284494854f101620343f48821196622b43788dfd113104fe456889d0a2a) (q (ReplayFast.packedGroup 6 0x13dc57640db8832150c06d8407880e142478c4407921a13c448442bb8af209362b5861482af185c2a1808f083213bc39f8735033e15140ca859b0e2618540be85710af217dc0ec923b06ee11bc88381570ac60f1c0e982bb080e3324623815d0499101e2038735032a0ddc20c842309ae13dc626824d91e6234c12688de880f1cd40ca83770832150c48689f3153628ec0ae824d1875055e277819502fa150c04784190b86101c0ab8bb5198e340c229c15d2569055e277819502fa109c2178156884f10642a0854315aa2b5c27b890682af15045df84ef032a05f40ab8423883215042a18aeb121e135c0ae8cce82af170c2a084530832150c26b8aed121a2b5430f81571021101e39a819506ee13bc0be84190a8214dc58a8bb91992311c6898cfb02ba101c479890f11a6241c48884b106aa1d4413b843f0c3e42d220ccb69091615042118419083a2e845b4842309161504225842108321a1c5c04423891615042138ce308462ca2213c48b0a82112c6888687084e2dfa2fac59d0c29122e3ce873f0e5a192c2fa85430916103c3ea8c3119c51f562fa85430916103c3ce800508522dfc06487d4900f015402b80f68f3b17d42a1848b081e1e748578ce308461914688479d96fe19142138d108beb1064210841d0bea191439f872d117117d620e8421083200146188b7719ce17d46018be48beb318c0648b3b0bea30fc62e921707de337a2fac02d100e0fbc3c8879d01ed122e39f872d091617d420c8421083a22e667388b9170117d62fa848b1a22109c5bf842319c61cfc39688b9a15e192a245c5f50ae2122c64e8cfb0c8a15c42be85790e9221042fa848b0bee311c63488b9000a15a48c083e719c522e62778541032a150c5bf802904f203c40ad817b124a235a245c6450842122c6188b48891715a48c0848a8f3b1e74538448b8c8a00142b8841d0a8a0f742458cde916f33ac4908c8281b715042a180db1232243c27c892281b715042a180db027a2b72205c40b080d1a7e350869f108122d61d585410eae1bac44348b18c16217c2ea88408a3314642ab48af826a449a456d13b16fa424a44cc599113122ae0d981af068e420a18ec1b3035e0c72454c7130275229e73c8e6705f2392a452c13b072e0952451c19b033e01aa450c19322c91f062cd87c08c03164c309406380ce018a04cc0990c0209b244fcf1505f63bc244ec37903420ab48ba489b814e02b42e548998476440a44bc5770b6a16cc0358024912b01fc322920a8557188c15544878786121a449ca15149e28fc3b38a5291232ac45188a850ece2b02447c8dd11de23dc3b388fa911b1cb439581d30086068484581150b962c5c100408b8116275a445cb752112461a444c7390e561b62066c1010199221e2db89ae9103117432d80ee80230044660487f8022339243cc0111a5519ee008867a90ef00445e2468580221a12436c011182d1bb600886ec8d4f0044353486780224a8207cc01101f1217e00892bc90bb004448e485b802247e242cc011238d215e00891e490a3004491b484d80224922424c011237921160088f829083004487e45a9802216a2417c01114f51a4e00886929047004443f42db80220b6a410c01111a11d0e00887428ba300442e84815802229d2406c01124a9050e00881429013004492b426180220982402c01123a9200e008922a8fff004487447f7802244ca3fac01119b11f9600891b28f13004489c47878022480a3a4c01122d51c6e00891148dcb004442846e180222102345c011221119ae00886e48cc3004485045cb802242722dcc0111889047e008811e804b004401245838022160a2d7c5af04ea475a2d7ced704f237ca2afc8fd1dbd152609a80188a7f1ccc32541e58326079227fc56f0aee179a18dc1a30635008e0d1802284a313fc128418d831a21aa29cc37b1ab914866018b0c8a2f081440444cb8b16205203bc0c100ed12862ca85ae83ab16040ea446582921c6a00fc03b003d111633087e487f7239c401425b8b22096a1d4c4a1215508be11792208703052c232437d981a0d621abc08d0a2d061621d818486371d2c55742cd8b863be2153cc150b95097e32c8a3c83ab1aa466b413d8a222c12090c5b91401005e09d8359072e005c090824d10f904860d99173112d005e09d839710fa22341ac81ad035e06c40db8ebb03aa06cc00b81ad035e15dc0d88893113e04841f188a707ae3b5209dc13b027a097c21a919d115e226c21c889e84bf097c31882a70fb5097e459813b036606c409e915d003a15f43ff84130a42225c1ac889b115e227c12f88aa854f1d2409d41639bfe09ec6f44161835a06bc00c81350e4904ee42e813d036606c48ae8161027a058c09d82cd0eae1a2c6b4831b0aae1c4415382730df215bc2bb853f06fa15242c783810ca206ec3cb881d259619ca18dc56f0aee03243f385e0859b0a9c43581ad035e01fc12242a782c604f40d981b122ba058415342a98ade15dc2f242a78d16063410181ad0ade06bc2bb84ca831b0d6416088b282c721f409e8eaf036606c48ae866b112d04ee09d81b3036204f48ae885d02c31e2444b413b82c2224c0d981b1027a457444b81b3035e063479c813b06ae0c6c4578445027a18346b4809b1136217437088b302c643e42af418d82760c6c45784450a7e0d6415382a90a72) (ReplayFast.packedGroup 6 0x2d1a0aec0f702b904365d680f70266328a07bc33b09ee03dc485819b026e043427b80f701b600dc255890b0a82150c0b982d4821b13dc07b85991216067c08681d304ca135429b82ef0602140c29dd12b0195140e19d804b0e76066c19b890b035a1cd40ca850318fd14de19d84f701ee135402582650e76066c08681d3066e242c0d68735032a0a5c66d82e9193e140e070921d06ee098c01281c11145135619d819b09ee03dc485813687ff2d5c67b83e91a1d099619d819b09ee03dc2cc890b256d043627b80f70b32043486191e7046230b41838b98821b13dc07b80db006e099418382ef06020ffc2788c09021a30421ffc5990e7e067c5cc8bad046216d414481cf216e0bb600481fc84cb13dc07b85990e7e067c61684f1046216d45e681cf05fe002466d84d503f903de27b800509520c1c17f8265078e03dc66d82970b4a0f9c67b426589ee12a4183826505fe336c14b833b092e48048aa426589ee12a417682ff0b46074c19d80db006e15042a1849d07fe09945dd8c7e84cb036c01b849d0b461cec0cd8337035a1cfc39a81950cb649ac17182e10e2a00341bb90a5039e099433d824704ba15fa1ffc0db006e0ffc347865b18fd13ee06d8503006d13de06d80370a82150c27b84fb0a6e30041808be102ea312229bc4f709f60c1417e8cdb01b62e0c01b44f789ee036c01b83c70a0712740ad44f789ee0cec25880db006e13ec38a911d093a1b2c2b1830305da2f6432d8c4a89f713ec6008307172913ee1818305179913de19d873b0336074c19b80db006e15042a184f7093e13ec18282fd171e336a27dc4f701b600dc6008301178e2f8227bc33b01b600dc8498b0318fa2f641748be089eb08dc267915889e31664118910289af035c0c5402f89ae00e40178b1c89af2ec40158b3a896312c426b8ba905fa2eb226bc3030612328a258cbdd172a0bfc5f044538a8a16cc1f144278b6a1792211c899092d10662b891a488172cdc1f48cc68587150c2a2848b174614dc5e041b7899e0d3a0c5d0d100722f2a0adc6cb22b5055e326864f0ca2453c64940db82ae06dc39a818b0e5a13bc306854316b21c640ad84190a82036c161842708461294246844b177a332c68884531a3d036e06d82c389de06540c5817d0e6a1cb40db871902ae05fc1499253185645f42a28c851806150c5ac815b083204cc25287d518fa140a0dbc18b02b6106427781950a8610fc91184fa8317055c0c584d702b5062e1cb84fb09de0654912418796b233220aec18b1729055e0ab815b8a821064553415782ae1064277854502b6057426b8a4d05862a8c54f89db12da188c0db83d7144e485c5f4415d881605740c3841909de150c27b84f500fe0654083817d22aa29341a38545072a2a8c54f8a7f151a46c43e289aa830f055c27780db09ee14ec2a184190faa036c27784f1030e0b0c3a785450a862eac4908fd710690b0e0ca90c32246125c0bd418781b613bc161415b89de135c0c382c30a8610640c3819509de135c0ad87d50d3213c43a890c3096205ec5d5874f96d2140a278c74f09e227cc0db89848e9f27bc0db8980896313bc39f87350e5a15042a1808f09622eac0b887a902761c645498b0122e631740469093245a2012258c5450a861f8c245874f174612c23f1c4190a862edc28184b105ee1b2c94e865b192614bc64547518d32150c20c8187032a13bc26b815b0faa1d4404791230fc605f42b187130e9f10642a2854309162e8c2818537061e1d3a3f1c543011e055c27787350e5a15045d581710f521c645498609078e45cc0e988ac8ea306540bd8b4901e200a23a7c52f1a391a660c384d709ee055c277853a85870654161453b80fe0654161915b0bbe0d340028a0b194d061e26b818700fe13bc0ca810702fa4554267834706f610642a2854315462a9452684f5155629fc1ca874f0d3214ec546418789ae13dc20c85450ea2133c5518a9f12da2aac2e7874f0d32117c0c381848ea315044df44f5954a13d455644f7883213dc3a847d594ca13c453047a98a86332466187a9199d13de19d8157083213bc0cd8195020e465409b80c9099e0cec39f819b0e5a1cec03f910f0c9642648ac833689af0574205c4190a8628e20c5c13317b9055e20c854302ae055421380db09ae108c20584f715da187c0d18543099e2bbc923880f10161ff43f4818a8f3b0be45ee44fb883215042a1815b15d62bd427d8adc82af05740ab841909ae041c3a8c75109e22a823a8c4190a862a92281c54317ea2f943d48bec89af1504553415b82b6141c2788af082b72b8c27a8ada82af13bc0ca815702f6056c0aec41911e9056e277819502ae05ec0ae85430832109c21187510a82056c2258b8082bb13bc0ca815702f6140c3a884190a82150c575890f02ba056c5b98b590e262dfc5c884d7170a24845b582fb14cd140e20c85410a8610fc57a8aeb0a06243a21fc43f122613d4486475189de06540ab817b084e10642a085430ea2055c5ad8563083215044fa85930c2a17dc3f1475188462efa21fc4f70a1e2bc20abc543011e10642a28157180629342458ba3087e472c25885370a5e34741878bec8a6f34cc1878bf48a5f135c23b8ada8963150c5dc8bc10f522ec2245c48b179a2e5417c8ba4891714bc64f82f7180110fe27781570d0e12ba211c43f1222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fc0718ce6827f1b5c09981c1000e036c01b85410a8a0fa42698bb50912340c633821b01fd04362a080e38c8a112a06bc435189d02ae57d8d98810f066c04380a581e204da043cb351752021c0e08b9719560fa4653408781b600dc002802916de2e341fa8ca68107194418c82d32172333202ccc0305a9013e06c818a8057036c41d8036800f021c00380d700560a5c936800507ea00ac06b80070b42067c39f82b90b3e0a5c852800b252649b400280a501b600dc04181770b4a2d24200854316b2013c02c8cf718c622dc6718c3f0b0e193c1db8279027d021e0158007052e16942cf90a50012036c01b871710c2441c06b926d000a445c59f83e71675020e13280068057035c09980d701b600dc055808300561b5c00283e708122f92015c08301560f5401580d701b600dc2a0873b1f16126c09a8be507d22c82041c0ab01ae038c1878563026a03dc04383e90105038e05580d701c603dc002813507de021a07bc0db006e126c2a085450dae134a071c04f01560f5406b813507fd02ae07180ab038209740028087092a0fd404140e381b600dc2a28be9038209740028b2107ea2f9464e849b0ace1142055c04f176a0c3c6874087809e2d5c1878b1c8107013c67b830f1761013e003850301ad00c606d803701c6158a003c00701b600dc24e8007078a035a003c0070062300466d8309009e2f32018c031000e2f84187810c809f04cc06b4031800e0c2c186815c8057036c01b844d17e6124c161400780b2036c01b800700562fcc4908c9e8057001c06b805901b600dc0188c9f192631fc55d85a3166200ac00283f50fc2320a015c0d7084601645d2802b01b20edc11d91292186073c64182730012011c2298b6b190e056402b804f051a30ca027c5430ebe1dd45ac83fd191500c600380d708461cd40ca85430156021c1bb8031121608ec2cc91292186073c01782730012002c006804708a60b9457e8d0f0af22f346998b9118ae2d5c67b83b300ae105406c81590ebe34743ba83fc80631cd40ca808706ee02ac00380db006e150c00284a901ee061c041804f16b2129c68e803116ad020e0c380050106056c5ab41878512035a07bc735032a021c1bb80070106300c5c8408381ae036c01b865b0b46020a043c0ab000e03dc00284a9030e067c06b8abb010e032a0d4c5891359061e043824b01ae15845c8803105122d5a018c1590062021469980d9076e035c4038187045a30b463b81a7050a32820c3d12902b70fd467b40f781ae08ec14690c28157001c06b842301b600dc6678bad19b60edc06c865b01561b3424e929c815703dc0438b731616332404280d708462eb40038cdb15762cdc015865b000a0f1c0528807042e069c0558769053e1e8c913831705c6006c94940f7800e336c2d1865b01ae036c01b8735032a0ddc041cafd05c200340e7834918e5001e07b84a9061a020c5b98087187606a40034087808e035c39f819f051642948918569045a0ae461140078a86151406b842302b62e8c07b84a9061a020c5b98ccf01b2193c1db80050b0e02940c3878f03562cdc0158807000e021c5e48cc88357035c07b84a9061a001411c9129231e330c2b383e715d2331a041c5430a8a035c211815b174603dc254830d199e036432783b7000a161c0528031035630ec0d48083030e1e343b488070595061e2a185ef030d06ae07b84a9061a06ac661828d0b4906ae06b80f709520c340d582cb966e0a2611c8b9a835703dc0b9c3f50009056e02c8c7f061a2e9207bc59901ae08ec0e7800908a6242c89480f7061a102c66140f78b32035c11d81cf0012114c485842322522c745d883e91769035e02c80f70e6a066c0ca873b18f6035c65f815b19460c2c1868bdd175212a42788337243a10341bb415b81ee036c01b80d7197e056c17c80f70a86151402c8c7b174632d406b8cbf0c9e0edc00280a50b0e05cc0d582cb17ba12a4895847d16de0a2461b81a916b20a5c65685a50bde329c2b287d317fd0a261448a68859706ac07b80d7197e150c06d80370a820c3c5e88ba88357036c38b803682e7167c07b80d7197e036c01b815b97ba0c3c5c18ba881af03dc02c8c7b01b600dc0cd873b09f60f1c0e983372126035c25887150b36196c06d8037093a1a4206bc0f700b231ec32d873b033613ec1e381d3066e0b8c00682e10b46429406b8735032a270202cc05905e60bc407b82f5035605cc5ee84a91752036c01b84ab02b506ae5e68c0109aa125a0b9c0db006e05cc366849d22b505ce06d80370a82150c2548563005212ac0b98b5e80b303dc17782fb00b2328c66d80db006e12741e2405985de016407b82fb197e035e06d80370e2a1de202cc2ef01e20b2c06d803709160bbc27b8005014a0bec06b81ab0e7e067c26e82391576334c894918f22a642dc62b8cf70ace2e4463b822f01060ec401c8ae9185a343c150821100b202aa26ec2ef01b600dc26e84f7000a0bec5ab83f519ee0a5c2d244f789ee08ec5c3450381b6137401b44f781e20b2c06d848b006d0bbe16580f701b600dc08682ef175213dc245c4dd091513de2b182f9833e242c2cc853a85df03dc17c82ef16f22f72177c2ef05f222640ae44d5997e226460042f981b600dc58180f705f204cc65f42ef81b600dc58180f7092e04cc3ce8cbe84cb036c01b85410a86) (ReplayFast.packedGroup 6 0x24d424c8926857b0af451444019e063e641028f4087ff083410c8ec687fb46ac04d85af1dce09f47b243d781ba0b8a1eac85316fa16c42f343c7878e10f42f643c794da111c53543c596fa0bbc2f385b103350f064788a770a1e29721dbc3ab0ada00e2175c3b706060bac74043b79d160bdc7ed43b5819e310c1d9c0ef10110ec60a6834582920092190ce111f5e106c7d643199c7e438480a42fb8d0e16748dc42f9a01e365a17ac073028600dc05c80c3100a05ea179c51f0b7100ae05e802b01950bbe1d68115006d053e00d814f219a13b216ad0652412376a169c0bd006d0b2e5c5889f1ca10b0e2d58447087a2642144c59d10fd019632389c680c30194030803684cb03b433282d084bb01045f14165821a059401b425384a60974759847f1d3d097623984751d49094e7508eb6847b16d437986430fea160c3548038834f031c08a834b1e9600dc3a18119034e050c04a81528473104c20885fd09d108ae2c986e123d5088e19e894a8003000444e40638002018a10bc001110d082e00086708383000493b41bf800233b20d5c00119e106a6000870c834f000467041a580021b420d0c0010bd5067e00086e2833700043da4169800205a208cc0010231065600084688317000493a41878002206a0b9c00113410226000808882bb000432e415b800219520abc0011e8504fe0008e52824700048da410d80022d8a07fc001024503f600088d481f7000448f40f780022d4a073c0011491038e00089d881bb000432f40db800248e206cc0010ffd035e00080e6815700048f440a58002453204ec001109d021e00086d2810b0004345406f8002433a02cc00121c9015e00090c0809f000406e403980021d1201bc001034100c619d822b05623eaa015c001015a029c2e580b1075e02f40d0923910b607a46bc4029800219746a840078002018c1f04005924a10fa000c0310056001401480010ac634d41f28bb4800b00ac01c80290002001c2a2854307ca0fc401b8b41000a13ec687848521a2135c3ec8c870f0a2e8c59e8d02806f15140008b41005200ac1f28543082e2d6467d4029806201640148037177900a60148059000201bc1398ae517e204d4658821918d900de06d8037009e122402c8d1f01b211c40158039000200a4037827315ca2fc427d8d27000e33a437c805680b30434014404f8052043402c4029806215140008b410056001c06d80370e5a1cec2b1800500722bfc1f3802916d22dec67d804f22b604d436c8bf31a0611ec06c8bcb0351013e015800515fe00a42a2800116820f9c5bd8b6919f6107c0188563000e036c01b8471093a1224687804f1a0501be0868031177a036c01b80590912347c06c800109f6349c327802b090a163401c83b1000e150c267883f031603ec5f8877f0b3208f43f984f52502179c22b8c1d081e169c0d384031a2101660158031177a000409a84fb1a4e12142c680391962001c0cd873b22b61acc1908d1f1242323c19a81570f7a1bcc18c8c1c80af00ac2c8800701b600dc2a085431cd61712019c05d046e4682015cc31005500c609880008057000412e8cdf026a00c41eb802b19ee329c019890b17ca001c03f894f0432318a019c0070e5a1cec53c8004806315140038a52805f15cc2b585e48057036c460803680530324000c02901b600dc0cf802f093e0004065402980560cec06d8037033600a424f8136805300c40158029043e00b419d80070e5a15042a2873b09a61acc36c915503822e5c1ff858f037e1e5c40e87c7068a0c5c014858f00560cec8aa800701b600dc2a085430a5614b437c81010ce619341718156806300bc07880db006e00c438886cb223500be015833b22a900a6015833b0336029402c8b21172a00a400281c1172e2fa41f48be4805301642e180f10052056c5af402b80b200ac043803317ca03dc0178b5f005203c406b403380b200ac5908033000a07041f48be880670f0409f402b810e02ac015803300ae04cc1e083b1005a069400380db006e15042a283f507d2134c0028471093a12240e083ff1a062ed406c883f01fe03ec0c5806f0f0202743b24057805602ac01783f507d200140e08b7a80671b5c0b9402b810e00ac64a80f702662ec2015c0ab005a0694017800701b600dc2a180f116b2035c5bb8ce3076a0214015849d091233dc675858f01b200cc00288070b8d00ce2a18b5919c60ed400381c119be015c3be8032805700bc078802a81af036c4148036815700bc06d803701c603c40558829167502ae071802f1632001c06b80ab0fb21e6c12982831659038e0438133163902ae1058b69168500be02c800701b600dc2a08543171a00bc5908b3b0b2200ec0ad8b1d01ae000424e848916ae2d2c06c80e30f321e5c3c1881d015603f2071c02f01b600dc0ad8b1d000212245a580d9093a2d5c3278b8d1676035c02c8b21007616440038253080a036c01b8059164215042a186f90a6205dc0718b368003036c01b8b8d1676056c58e80d700b22c8400385410a8614b40aa8177166e00043cc825301c70a045964001800e1e0c00040d781b600dc242847b16ae2fcc5a5402f80b2021c06b80e301b600dc5c6802e82b7036c62a8036805f0014403808700b2001c099802f027e088c9648cba827f0fd45f240e38a8204fc0718bf0827f036c01b8b8d0a82)) (q (ReplayFast.packedGroup 6 0x10bc6b6850f18ba1a1c27d83e91e1614ee2d98b928a1f10bc048859304e61d8429b40918a1e10bc0488c5d0d0e13ec29d82771db60fd46b2453b8a1e10bc0488c5d0d0e09ac27d450f8122317406489b9085e1a1c27d850f04ee0fc476d450f8122317406489b9085e1a1c27d83f11e2504a62b385710ae600446284091885e09cc27b853723e6002c048929702520a146a183f51bdd04a6287809184e610bc29b91f3012a0244256812900d514de3dc8277050a379a15ec2bd12dd143e21782731bda35b413c83f51da23c244d891f2825304a401b44fb9e1209dc76944f79e260a146fb44a98ace0802217c42f04ea0a0403584f718ba1a1c7b984a9047e36241f983e91eee4b9c7ba44a9850210bc27b8c5d04ea1a1c7b990c90c8a26e41f983e50952362227bc593050209cc3d591f30bee137404884f1092e1852274c64501a5135e00683d6892f18f48f985f7180a025424b442f84ea0a0426b8c5d1ef21a1c7b9842f01920fd46c444d785020a0c13987ab23e6024471a80cb05021eac139828323e6002c04891af09d110be2178c5d085e09d414089b91ef21a1c1f88f7288d30d1c93d442f85020a0c71a8281050638c41f882fb1c5906160fe85bd0133039c430406b830a317404c84d7030a01ac13980d323e6002c94b8f0909f6135c035809904d735b41fa8f12813309cc0c2809900d6135c786846904d6324406485711e1e342c2178f0a84d709cc0c291f30bee024404a826b09ee164c27884f50c29140e679881489ef135c0358f1300fe13da275c3e709d63c2a27bc18504e6135c8f9800b00d6017c78583e7252e3c2226bc18518ba135c0c2827301a613dc27dc4dd0c8a090486444f780d60a0c26b8273030a47cc00592971c5a351c1fa8e3489af061462e84d6885f10bc03f896e89eb18f424b44f187b64322275c5bf21b513a602f8e2f07ce4a5c71644dd8b6a04ec8f985f70b26004c04a826b0b063f643778374845700f402e822a89af09cc035818505062dc48f9847381220a9604a849e84d30c1c78a422b992202342b8847304d106160358185054a3b4413c8ded0d0e3c2426b8249048235b411586451e1e42241f68f0a845716d42c98bdf04e608ac1f484dd1e1513961f28f0a854b061403582750f560a943438f7309ae09046c484e50c8a0fcc4dc44e58b6a164c61c827304560fa47ba84dda30a015a26bc07f030912a669a8f74854b11640c2c06b2192061476882791bda0a943228f0f0d0e3c241f983e51ada017c78542a580d609e46f68f130d0e3c241f883f51a510616864806b04ea1eac0c2864513721a1c7b983f307ca362402f8f74830b01ac13a87ab1ef21a1c7b983f107ea3ddc0648d8880d70a0413b8285030a379c03582a509ae177c25444d797a609cc25485930bae18542f884d58be6015a254cedb0492032476b868707e23b4a152c06b04ee0a040c282851bce0a9422b86451dae1a1c769807f09270fcc6b244578b2609cc1f5ccf90bc10a9622c806b850a09dc14081851bce432403586451dae1a1c76983f307ca359402f8ed480d701ac864828504ee0a040c28de708ae3b6c11382a50192359434383f51da50a963ac813b04e639f4008864b111244bc33b894a80d743241428277050206146f382a51db6191476b806b00be42bc76a83e51da501ae1408277030a43241528edb0c8a115c6b2920b044a01ac4638d01070644f44b442a58f7e43241408277030a115c11386b500d63b744638d010e2225b492c8ed90a1a4722151c0a50401061609d827318ba47cc25685f70026024404a826b09520fac15181850bbe090c30c8861027e166c35284da85471d643758609109a00e4037862710a1061631a91c90eb20a141408273248628943a585670b26166c0fe8c6f0db23df46f2893f12de1a544b982a3054a06121f5c273095217dc13591f3012a0244140828518ba12b422b813b0306124c24b82431bee42246f884d507d637cc323861901561bac052874889ab1674258c3e71bdd124e13981830c6a0a14140813b23921efc2498a250eaa039c05587490b621ab42de86ab18de12ae4ae8973127e12644b744a984e617dc13591f30026432425484ab0dd61d4c30a85670bba071c1218123040112ae13986168953317413985f7050a115c14084a909261852254ca35057e2b42253c0a50b05127e0958036892f04ec2ea85930c8602ac2c144938b26166c6fb86b51bf1122e06d80b288e704ec012820102920b5c36f445788ae0a0413b82851d9e31746f5406b8276088c1d68473230e214c39487310916055c0358493032202e405d8495900a05e2249c3ad022a032c09d8143006d01ae1d680ad014e0324062866100d6216c01b448b90a61ab439482730306432473e85e70c9511fe05c847581c20092239c273219211cc7ad85670ae216d46284473927e432422491c921d6088c3df813b12de188c05b83a712e604541d690d304b2130c5ce80ed028e211c0308037101a20148e1446988ae08641068225044e3b046b680331e25115e77e827505063db462e8e20881310242af445386060c1c7764451a13626f21e4c3c924b5113638480f6887f0674067442d8dda1392211c303060e3caa207c42d066e16c42f0440d873a4b1a205c73709d510261878be6880b3c0479f82051f2d100e49b892b1262) (ReplayFast.packedGroup 6 0x104949849304ee16342c4853d07d214ec26a856c84ef168c055802d04e6167c852800b2526124c02080090b4a04ec13b828516ca351470283f307d2382470384d58c8a16cc51084d524bd124e055802d04e6167c852800b252601042d185a50926162429e83f50b0d124e055802d04e6167c852800b252601042d185a504ee0a146a28e0507ea382a118cd1905a502ae01682730b3e429400580ab046213d42df80ab84e600b42cf90a5008216ac2498b6d0b5e09cc016859f214a002c02085ab048e07ac249862916da04ec2fb8b070b0602ac3b88c5089eb43bc86285f7160e064427a45bf805a09cc2cf90a5046216ac0208b6d238621ec15c40ab8c8e02aa2d7d1c322d102ae8ab80aa892709cc249802c8b5709cc016822d0569168e601802c8b430ebc2e582d28a7714f42c48dcd07e609e471844d589aa14ea2cec19d01a116365b882791871162671682791ee5161e71a82791ef115b671782791ee9115622a9085207a0f9c8194565823e118a2b1c13b0d260dda219cd8b0ac610cc6c6456387ce0fa46c84561909a1b62292c127006d129e29284a72049157e7f88ff5082e3fda2a2c1ab035218622a1cd1902f115068d490a484d718b4135453d9b1209e46a3453b89e2184a29bc1d30086037419681ab0b0513de29885350dda20da195ca09065640a2258c1d3008600dc330813e8927167c2494497829200da035c01510b900b60358273005a0ad68b08496847b21ec15a402d847a01ac09d82730962132c064802c8997164c322807b10f64642016c23d0d0e00b484486dc896308f403582730962132c144918c899712c411e806b04e633f426544eb8e621c9c36c44cb962e00f442e83af04e646445fc81bf029203948a386168977484c25d8d6f07ee3c6a25dc3f107e635da258d0f500d505b60b68036892f02f424b44a1817a02b427242898c522c5c01e885d075e04ec5fc81bf0292198407286f306ea1c9c32542818846395a135c7390e56071c0c185f10e3e19ec36c423d805a01ac11e826b242e191427b82811be20a241f78d42851300b411e826b0c8a13dc0358281242e37c494c84b0850300b411e826b0c8a13dc0359217050a3c2c140929907de35b2140c02d047a09ac32284f700d6485c1428f0b07ce3c22135c06b017a032c01682730a6e17dc2fa826b1bde04ec03580bd092e01ec27b83af07ce37c402f8b4109760a0401b426b84e600b429b85f70bea04ec03580bd092e01ec27b8285051209ac784449799fa0ae2144c02d050a4a64784806b017a14dc1d7813b04e60f9c2758f0b006e017c140c0950d262c1a11ed10b00d5024639984a10e3101ee2c985f700f500ee02280d901160182016c06b027609cc24b85f7007618a40168bf90502164c321823d218a0644048423d8c8a190c2c98bf90c5217dc1d7813b0b6a08f42c1920b01550a06016868700d600ec144802d050203242658525242e409226ec59b055e1862265c06b050200b414480c90076149490b84a7a06a0fd46d8428980d600ec8b0803b00d618a43258497005a2fe409d8273055a04a414480d0891f3fec1878e86865728242a04289811a04ec01e805d004a0524446402d80d600ec8b0806b007618a424b85f705060a041d7813b04e60a242c986430b6a160c0ad80dd02ba38dc70e8e330c321be4370806f0e321aa43798d47005a086c674847908fa38b429e8de2846f190c2c985f70b6a160c06e86f3046e3d2c2f342898076125c2fb8283050201ac1398e35242e38bc144860907de0f9c6a392791c590a2614483e71c590b265118748855f18243aa820b0e0a129a144c59d0c3100ee24b85f700d604ec13980bd059200ec2c9807b8512184a01dc07b0d0e125c5fc806b017a17dc14083af04e60abc06486170c2a14ec37c85670b360cac0f480d9007640bc6d790311d2600b418783ef204a459c25b902b08fa33a201dc6f9050214ec01d8525091e0fd482390351d2e0c3c2428ce922ce12dc820448f8a4a00ec6aa8dbb1b620c3c2428ce922ce12dc6da432b8a86063c8a4832b228d0abe03d849700d60a041578687011a0ebc09d82731f0a00f442e85cb037d01ee24b85f704e6423403d4289875e0abc2da84fa80f701ac05e84970bee09cc1648281050638d403580bd027609cc26e81eb00f6351c15d828907ea38b203dc06b017a13740f5858b05060a0409d827300f608cc94b8e211c5a00ec30b86f9057621e471b83050d6a132c1f387971c5e207433986790c9e1214719848f1bc5137624b85f705060a0413985451a8e0fd426e454585020a0c02f8e2f07ce4a6471642c985920ae22a1c08d00d60ebc13980db006e02cc1b480451716252a2a0d03b083a40da29dc21d043636e2287d0331b660fa481444fb8bc213c6426808489cb172c06d44dd8bea38b224bc06b231a01ac217c273085d124e66e8614885f33741649190812302ac2c185b101ce1862035c50f012210bc0358645092e317434389b909f6137413b8493047e017c1f28ed489bb10bc24b868718ba13ec048850f0c8a26e426e83f31ad91376217849718ba1a1c27d80910a1e19144dc806b047e017c27244978a1e024421782730a6e17dc26e924b092e13c2287c09100d6432411f842f0b26150413b850f18ba1a1c6b284fb07d214ec76a45418122164c03590c9047e))) (q (q (ReplayFast.packedGroup 6 0x192a2fec5c704e6027c882823d0d0e019462e805f1f1108f62e38273013e441402f8065005a04ac11e85d7a3e613d425680b9006d171e03f809e847b027c94c823c8b0f09cc90042bf86b20afc459456da2da1b6435282008a83035c237453d806e148607283d68a271bd4876423d847a0ac41f3828289cb06ac37b42838b8e09d41418e06854f0a9c75a87cd1e4111967ac85c5195e32e41f880028417166c1058690874b166c340861287430224059436782b648a2193c4e70ded0c9643085f30c32167c122813f06ce0e8488842b18bae09d41418e0484f305748a2423d8b0e09d41418e0a825304cc0bd409f84f2027c032802d04e604a40698d19062a4aec06586470172329411e859f0c2a13940e590a50c32151400685f305620de41cd42b1864a0f5a11ec273005a09e409492bb01a6191c68c8a0301f619c403280cb0172329411e4129813e00b404d80a7180602b40b58171064e04a434380f5085e09cc1be85650c9904a613c809f005a05dc139816b0b3a292c07d80d1064e4964056806518ba300c1be82bd239204a440481fd0e4a0ac430491810a810ac629f8065005a09cc158839b24861d641bc84650f7e0d3c1ad82230ada14f421c8e44864f00b404f816b015a019462e8c03014e09e41398245049206bc0e9804300c200941d280c5085e12c4193865110c10e960e98043035e019401682730a7e04a409f85fd08ca0e6a158c6650c95027e29082790a26034c18a84490c8e0194016827307460e641be91c90e2e1c4c38486090c06039c0e5884d0b4a0d3c1588223074a0d7404f894a8ccb39f44ea451380ca3174016852122a609e413983a307320df43aa87130e12182430183ab24761994094864b10be31447ad8513111206dc8e585408ce317143f683e08ccb398413c86470d0e1714326452184f2199468c8273005a019418a8671035a2de42cf8521214a002c0068ca50ce70e8c1cc85af0c061694073467184f2199406986471a320194122824903a6010c016827307461c242fe862c8ccb09cc91d827900ca00b460182450492074c02183a30eaa1c242fe82a28a7f1c9c29f465f8492091c2cf92b08cbb018c1f145ed8bda112a32ac15b0d1e159c358464f80c207e22a0c64d00ca09cc25d900f04ea15c46488d8e865b10bc044815284f30194864864f04f2150401682730b3e1974852800b23e60cb22a0c27900ca43241398245049217f430b42798a821edc032864f1a324324139824524f608f413c80ca8a8301943278d19219200b413986550cbe167c5bc90a52436002c1cc91f30a8249a232fc0652192193c32a802d04e6197668c90d916f205ec1d1465580ca091493d86dd05061772327cc030c9d19460e980430e121c3c7f7862c8c9f0194864824504920d1c32745fd805a09cc2fe464f80ca49ec343864d80ca1b7413a8c5d08650cb61d68d190e121c3c2cf8b7910f6486c01c839924d20c961968325048d17f6384870f0bf918b6052813e8c2b1c5c27245418b3e0aec2a045fd83a6010c1948349030600e213cd0f104f110be062803684f3492c2b8813e80cb01948c68065085d08f611e828304f2161c2e383ef1ac917d6314829f06b20ebc30187550c121c242f7c5a5007101ae009806a8bdb131c1ef45dd8bba352c1fa8dd486cb018c1ef432f8286127a0e3c5350a62122437840fd853e0d640b580ad0b4101f63a9812280cb01f401680650e1e1c2413984f5038e182414f83590bee0ebc31480390b4a0ebc07e9160838f0ebc3b08567038e02f416982b905de452204fc96d118e027c2868df484cf0a7c1ac83af00720ae42d285bd03fd0196139802d09ea01f41cd83a304ce0d9430b886100c90ac600c809d05610196314829f06b20ebc05e9161006e01840ff8661065e02b403280388bd718a414f8359075e1d6442680388bbb38e471d83ef1a91175e6978ed28b8f37c413c8ed48903120412945ab84a612147a744e583222b9a11ed1e104ea161c8808d4280fb08f403e918c855b17cc0dfc6ef0b0501f611e85f7075e00b413984f5055a01f49389095093d01f6272823d04e60ab413386290c120a7c1ac83af00fa172c09a885d214a06fc121406b801201aa287ca230d56160a272c2ad04e64804156802d04e60e8c1cd807d09ca4772156c2ad005a2de4601850f045a4712287d161047901c63b7807088bb046c22e84d2855b09cc0168245055a092411e86290a1d124e0ae84ae84d7035c8a2423d84e6124c0168b790b3e0a7c1ac83af2256429400685ab047a09ac90790b7032216bc86c817a847b16ac24982730b3e08b411e45c5842e0f822dfc5bf1d46357c1f48ea68b7f16fc1fa83e71ab116fe6ab83ef1d3516be1cc83a30e1e0f5c93445ab84e6124c2cf87608b4b1ab435485828b47172c01b458d84de15e417344e5853e0d64156826709c90a163848284836b06d450883f50fb916263588038892701fc24945879db609e46fb456d9e0609d47b7453d9e0e09d47b8453b86c60e62287c3af216e068427ac363012a2c1a249d1cd04e633f405e8249075e00b48c8849317f11356384870f0071124e1b181a0850b1b1436a803884ef0a9413640ab8a1e02ac6d883e51b5d02ae1f683f3204901062cf8cdd0c3100b6016804104e6466a020c0ab0b4609cc01685a50276167c85280090016) (ReplayFast.packedGroup 6 0x185437d80f5034902167738f33040e3e6200bc44d05721a1c2e9863d0b2609cc30180850e2e180c15c86870136174c31e85930c8a048c000817101ea30d42788575002e21ba042c09b1d5e21343e48084889b191421f82b9072b18f42c982730c2a069215cc2b90b26048c13987a685730ae41ca817104e6191404d86430246122c3218bcf01ea1132245c59d08990e5613982b9072a18f432285030b263abc0ec85c707310e56091827317f231741ca85f522c248ec32b433d867a122a356c0011c223b9413e8f628573191421f864302460ae2086c04502191a9e72c86a707ee0fcc80346a999fe04da353cda707e236b21cfc04918264962176c07302860ec41cf41cb839607242b382ec8d330b4c7ad45ff8bfe00e234ad2810d27492c067468b8d821d640d88b61076e06942ff87628a7b0eac1b4853c8d03254c4a3893d12ae12644a7467b92be261c4bf89410932260a275c4eb1efa055a33cc567253d096608a83ad0d5e09640c5803901d6168a339c36f0071168e0c784c3097a138c236448b84462fdc52d426d9f4e36541fa8f9e84af029c056816b04ad023604681b1018a485c245826d001215c41f045878b621ac2144c09504de09b40a4862910b9048e14481230b46161c06945a3824609cc2cf91210b45175e0018b2b07ea31c22d1c07f0b46048c2cf86470f6e000413992bb214a2db4004800b07be0f842e28d0d096e218438387051ce62a742578aa08b47048c322807f0f6e00047dd44a197f2317404684a1184915960f783248917023494d856509150a26601812382460a24343807f048a00048448fba85131914091807f0d0e175400082f8824709cc03f8a031a324aec09181630bee46bc169924a84570a24115438d871a29721cdc001185e09ec5ea438780023b9c13d8f64850f0e1c1c4890484ff000413982fb10c2342c71f416380020e6c0b1828704fe3b320b1c00102c512b613984ad0cf10e6e0009232864b180c304866b0bdd048e1398325073601fc1a681230b46034a091c1ad0eb2177c12381d30086167c31f86150072048c4268cdd0bad185638485f30c31175e2ef82470eb219cc00981f1194a214433d439b864a177c03f8e54864b0e6c601807f0736175c8c682730d0209241228347064a482c525853f0c2a1d54345432583a6010c8c686470d161c24192468b83a6010c15190970c591a0603f839b0002175466a868705f118560e9804301f62184100832317f90e6e2eb918d04e601fc8d780d31a320c5495d80bb0c8a191c3408b790b3e47148528347001a16bc1eb861507360c941bc4681848a09241a386728cf721848c6865e8cf30004617923516cd19ce0e9804304021fb415146658642109420b8e148ca346bc05d80b9035a091c8e290890096200c40290a31f15175e13984ad09ea175c62e80bd0342175c62e807f017a023413984f5036203442d08645247d17ae2cf91208baf09cc03f91af140602f42eb4423866a11f4394873921310a061408423060a3ab2249c0dd108911f62d2833487b716948d6437d8d4e3e2a1b1c5930c310d766ad83f31ab60fb48288e9b08fa412a1abc19901ea49b45728136857b09bc93885b5017d01968ab91ff0bf9015e26186b102b6124a016c5fd04810006032827300ae000415e90c880030004032802d017a0f6a141c09504dd00b6000805700ca00b413985930c8a034c4e38c5300be2f3c2eb828284af172c217407b8436083c764400180f609cc0328057005a0df486486d7075e060c12b8cef23221d8c2da90bf06ae0d8c1ae800086fb015c139807b00ca00b42f5863d0c86164c1be83fd0ba61b0c1db868707360e6438b808502e222822f5c05700ca00b41398672857b337484642b984e6113213ac86910ea21cc18d885480f709d402b827306fa019401680bd0b26337482782b9232245641ab85eb00f509d602b90c904e601941fe809b215e19143328057219209cc016806507fa0df485786510ce613448e485d30c8a140c62e923b09920f8c15e843b04ea19de061849e8ce7190c32290af07fa026c22686658f921672328c0a702ee05c405688a10b52172c17a464d8be606922e3c3ab0ce5140e892920a889b164c94085e7089a18621fec59921f50afe406880901a10ac601484ae80af0ff409982b1235e02e42e382bf01760ff440280bd00fe4aec032802d04e60e8c1cc86eb099609042da85930a06015a265c59923cd0ff615885c7238a0d341fe42b1805a09cc15884cb024a01140b8839907560e82265c06505620d3411d809b0b8e132c85780f4899701940168273092d0ac603f802d00ca132c158824103a6010c0b8804504e6049c1d044cb8b8e0afc03f8065005a09cc8e180d10c9a0ac426582408c9b4a3c0cc807f23fe455c032802d0bfa2c9489582408bfb16d409f45c780fe0194274827300ca177c0c1807f0baa00b432286430d0e1674905900f23a631742d1823b068e171c0bb925900ca19144df82759e3e09d48ed45c783b216ba2d1c07f1496167404480d1168a470a24bc59324be47f4387870902e5115e217808b808a022a1f5c59307d50ff622b80648563166489541bf86ce12ba02cc3ab007201640df428385060ac41f283fc847b172c24b409f818600f40a180a70b4501962e380652192027c11e80c904e617f43ad84d10306)) (q (ReplayFast.packedGroup 6 0x4ba2a2cc5b040a2f6a097c40b00e604bc8a08ae5001e1514115840509e219141ff45458406102c1eac59307a913c65e782bd07ca139677f82051e7910061b082e0825f003c268812f0802190457284b98dae11b686583fe8803080c09a8889240a0062097c12f0c8a102a097c46d0d0e026c2058ae509a2003c1b190cb0be60ffc09780f5010d0ffe20083ff010911b6205843f0eb20d8c36081aa8817080c882854887db029c056802480f701ec6c182051ae90f866e389bc828b051c0a243cf8a8a32642c343879cea39cc26f852a857b2f3c69a8f9507ca3e5a137c759035e20b48c6862919ba45e484c83b7057902fe2b38569017e452406d826e8633463405e9161017e452406d8b06854b0bbc2d2819a84ff2d049048f58828b064c0f2814509c9084e13f821f04263b0213fcd6d040e35fa13dc0d708d909de0a4880c847b1fc41d141238086048c1098207163d08de1f68f16845737644f4418587560602091c043166608245ed408da1d6318200ec0430149003e13981232336048c000800f0276061400e86030c120234343822b0c8a18f42ce823d0b66365a115c22b011a007430486030eaa0614007813b024609cc11b863f018a09dc8c6876309421bac004826684ef1a1c0008c5d2072000413b827b1ec60fd46c342779dca0fd46b34237830a1a1c046827684570614343808d001e00046ca8f9f04fe0614343808d001e0004136408d803a18243018755030a003c09d812304e60324115808d07360e1c11b863d047a16c42a29259137d08f627887d0846f1a1c3aa80010632192a046c1850d0e08ac064800f00023e8c0468f9f07e240e200ec1850002007432282370d0e365c00e82370c8a08f213fc64507e63e8a11ec5b3201d00f601e823d004908de091801d011a08ac1cd863d0b2609cc43086190c9a1f42046c185215e191400780011f3e3e8c69a83e51f4100760c2800104e608dc343801d04fe02347dd401d830a1a1c11b800f02760004139826d073609fc323863f018a218464c8fbb07ba001c1f090db0972079491d80db0356007437686f684ff0614343823704ef000480a4237830a032413f422b830a0324007827318ba08ac8b04185830a09cc00781630bee400a0c2c00f02c617dc256813b024609cc1e787550c1208dc1e786090eaa003c0b185f7095a048c139840b0c7e031c13b805d054a1bac1338184854b0a945834277801e058c25683cf0eaa102c06385f704e6458413b43cf801e058c2fb84ad0276048c139857b0c8a164c1e7457b801e058c2fb84ad027609cc13f863f018e15ec152806b04de01e40c0457ba49609da11bc645046d102e2fb827322f21a4a1e7c643046f18f411b9161180a0edc34a43b1906211f20c0c3b1093d05fe09d817f030200fc42d43838326102a173c28711c90ae61c188e480cf0db407482e6803b019c07d923b01b60072158c3ad0cc2009401b80e906710a160128d0d0701095e20b8e40844704ec0398079026203e202bc16110e1005e55b8a8b158e126451b400f84e6003c1e782b1002e1a1c12b8222802f005c02b8273001e0f3c64c82850b8d095e04d82568563015c2bd8273001e218400b8001057212b415880cb13c63eea158c3cf00f2031c15842b981a6005c02b8273001e32641e78285826a00463ac8c0f0022166c36c401d828e4442007c00f003a005c02b8713050a1d64000864b0c4e0bec17c401d802e015c389828501361c243ac8123000218fc343801d0db200e493e80f4850b1d6475480c9181d01f68e580f4803b1a8435183dd1f75003e007871300ae1d6400b8073003a303c754401da5321c24304860300ae1d6400b8123000209cc31f84ad00fa00e4338809d109a0a140d8801d00321ab468682b910dd003e3848057062a18243018759002e000495d80390d421a8c42683dd001e4a5c7dd45f58986467a24dc7bb0cb9095e37d80f48447095c1d140578bea126c34382730446218402b8017000205ac91d83e11f7517d624d8687013609cc111886100ae005c00086fb01ea001c7dd449b84e6088c4308057002e000495d8d19000e3eec8cf83a309364652111c0170446015c2e3c00105f640522d7c40715d62b7427e890e880f245c2034575a16604da282c9631286268c4c88503886e1d9a245c48b11921414465448b8a121ae2111c7090c12180c3aa8057002e18fc11183ad0072169400792970915088e31f87170c06015c00b812304e6088c94b8687233e003425690031a3246542d744f593521404466422380020d3c111803180624912111c2231a9d122e1d680010c7e00e47dd88430b4911360ad8688877b25344a4894f12ae24f41de8954872b1aac2e042ed8c52370a02bc27300ae0324061850305da015c06182730192140c00b864b0e5e127a176c741093d015e00b800100ae18fc87082fb1c7d015e00b80570c961d5413f4057895a09cc06380570ade182403c82b185da127a02bc4ad0892191c94c80c704e601cc3388615007201e400b800104e622bc24f8057079e0bb202bc273093e13d48c6812b0262005c09180010e261c5c73a80570aee1aac3a182b109a5015e09a8131234a3af402b8317063a0c9202bc05712e10ae67e283e71c26107c7dc40178572191400b859d07290ede42683b6802f005c22682b90d0e026c31e859304e6) (q (ReplayFast.packedGroup 6 0x47fc07881e7001e04744f489eb13b627744de89b30a161ebc33680b70c46203c1d387f913c2130c24389de8307009c137807f23fe04541d6831301a2034c05c80bb008a0a7a08ec26f004e01fc3528f4b0bbe133c26d865b030501061378041004e003c08e808508a10476020800f08a2009c13785df0239029616482890c5207d484c85368083010432280a4819b419c38040a5804e09bc03f831301a2034c05c80bb2386200c06681da808307ac013800f04de01fc53e824704921edc84480411ea6043c1928603014a46348018047094102963aa807f004e09241198449014a1cc46018650814b01fc12381d3008602941324041808209ba14fc8050741010603f80270492167c020886104ca479c8ff426580fe197a119c5eb01a507ae0f585df04dd07ae3ac802704de01fc123824903d634e40f691ff15f215b20f5c02704de021408ec07f048e09244308041023907a68bc864b05921a5a0f3c1e722c102162ef81e914fa07ac04241e98eaa07a432541eb83a6010c3aa86090c060abc2b041e98c4e2224454885083bb450469a884a83970a840ee41b9818e00da0c1d26b04910476100805d0cbd03660e98043035e1d64416853f181e004405286d90cb60472042c2432402091a013c085001e18c419d8183035e074c02182f9086a1124844826f046608b411a834d068e0c643aa81cb053e463431480bd03d607a48d787490c060abc34380d9094203740138fbb0dba371c0dc41cb801e0cec13782f9086a11241a3834d030606bc0e99089046a0c643aa822d008618fc30182af039626dc4e489fb13a61d9c502811703161d2494684c30b7a09947c541cb801e0be419d843504de0d341a389dd13b626f44e789e9039626ca192c75503a6010c0d785648637143c01c4311813a26f217cc18303a6010c164826f046608d41a380d1241614fc05e82a319ea04fa164c1d300860174905806083730b1c3d881b88513074c0218f5b234214fc0524183a2c20cec042800f030610d42248289125a0d1c4e789b313d226f44ee89e513b6072e34d849906223f4c4f04183a2c2003c13783470306131c4e789b313ba276c28189e0830709bc03f88db048a17540e5859d068e0c6c3aa9161001e0c9444189b713a627ec42c82fb21960be43b3818305922812192c26f068e0c6c8b0833b001e273c4d989e9137a277434d8499087627844ed83111fa50c6e8b08085001e1344144c34b069a24dc495892712621264264893483970cec00781cb051210d4224826f068e0c664f289cf13d226f44f589db0d361ebc83390a68513072c19d800f051209bc11f83470baa176c2ce80d32416001c18c92590eb6131c1cf8d9703060f3a18cc5c313d227943a389cf13d6277435d843b107a204c3d789da851309bc03f88db048909be042800f1259072e042800f069a24b2059c0f10811027640c89ea81330e1418d408b97a600d49624085840602140e5809d07fa048c04c85b5016647fc118808b1a3108c65f5806105a607f204cc085013a080c0e583fd0132003c10283d5045508161d88ee11ad6083c75f409d83960264101809d0b6a1f4205fc1d30086482c34c40b38396026404282030cae44fc00480130176463406580b3017e456204ec09d0c8a072a04ec09d010a072c06880bb22820eb41018099250213fc861800f05f6081492c875b1b2e060c73e85a503520d8a102d0cb21e607ee78f8205043636020e5c08504060a240e5803103f633fc8ff41cb8512074c021808504060c640fd81150396448c11841fb840602140fd918d0c5202f406590fb162e011c13741fb83f619e40fc43198512074c0218085013a04541948319231a18a405e82d301960c9406843e18dba16fc18484a6864b191c3398bf886330a2404e8323010a080c00790eb063204cc1d486dd1f7616fc10e821b1b420bdc4de4319a51a26f2168c687122909be05f80b2825f022c292409d84060d3c04cc203064a02642e9809d0c5219047ad409d810a026404e918d017a1a2c065409d8132174c19282030c8a3d6a04cc085040602640188e61025d0266192820306960264314883281330d2c04c809d04dd02661018325010a463405e8cdd01961d8c16886a101310b460ff8319247509be1018325069609bc3b681d3008606bc042800f03f2193c0fd80151a3215c42b982d1011613741f043258512191419243fd87fa43fc50191de876312fc28b821b043235f2192c00f064a0a242ec84d10406314c23643258dae0a2215eca0710050a26042809d0e4904be50186a8813b080c8cd4085840601cc0978755013a02140d7926305da16d41928656810b0274572800f051202141d68043045604d42a2408585120274572800f026a0ec439c810f0c82214c042845105790ec604e8289026a2b940978203001e19143e883ff0b62432c0d492588513458404e800f16fa0a240218135099e4a0c4da80030786276a144c09d09a22b9400782890c8212e2144c09d025e003c43e88570349027609787550406102c0d7926305da192c06386090c0604d404e80e70256127c1d88288813b06bc39885a5013904be101812f24c606bc03c80730a9204542e3918d017a0b4c04a8185160d171e097820310c246922bdc34313d11526097812b0513080c931807900e607fc0fc8571231a0a24169412f826a) (ReplayFast.packedGroup 6 0x295c1bf8a948013070c00484490eb607c41d581b5050a04d490582aa836b09c40da41f180121d6c22481c303e20a1409a920b0b3a0aae52580d10543009c057829b0c7a04ec458880901ba057409980ee850b1d6c92c8449004e02bc05480b11a4214fc0f4829b053204ec1228075018620bc0eb41f18386398400484490eb61c844169259004e070c05881b50dae42bc09a81330b3a133426381dd143a14cc2c381f116a201bc26f823f9b2e02ac8df81fb06ba25420f8c0270536070a0dfc98b12ca26948e88994836b002492c8449004e070c05480b11a4214fc2fc860b053604ec38d84cd0e3a0e04299411f87ca3d4206acacd1572173c63c40098386009c14d813b01aa00242ea823f0c8a18f432188412416167452580dd02ba04cc077871c801303540e1802705360a4c14c860b0c0a02c400481b523020324062863f0c8e30d412281d32112010c1428b1b038e047c0148133069a06fc269411f83a6010c14d813b015e02a418d811f055a10bc0f881490fc90a1653b84a6836b035401381c305260a6c29f81b50ac606f69058376836b009c0e182fb053602c40048a77026a3e1206ac271004e070c149918d0532182c04d8009001e18c41429181019218fc323812d01aa10bc1508149069e04cc36784c9037a0f5c0da42a185320d3c09986cf099206f441881b4850b009c0e18293231a0a64004813524161674327872512ed075e30588b110420a1429941c3838611248af41c3826604d415085430276032c05d80b91a324aec06980271b3e04b400483150c8a191c68682ab069a0d9c15781c3051a1edc40481d706e2071c87184af0c55075e53b81c1094e075c07742af853a4b1c12290890c5a0dac6e38a56855704d406984351b3e00241a784c911210a8609a8d192576034c0138d9f00120a5c18a86450c8e0a841a6824506ce4224316813f0ae610049468a56825315cc39881351a320e7488981290216137c7c542a1826a034c3228d192576367c004864f0e4a09bc264834e837b29ac533843703790a7e16f811b05c10a262bf805884df14144c341db85f2009a0deca6b148a286c3b38a728217009c1c889fd0dee0bcc28f810b0c35052e013829b09d103561fd80508013009c306800880a3010c00189ff1a0a16440de88ed0f2a2cac59387b305420b1a004c027055602c404d80510276002419d86050c160a64149918d053e0c64099812d01aa10d432280c50c7e4604323824501ea0d9c93d8037029605243f283d703e20ab41b9414b9062076c18d818b0e621bdc0a585a283b70a2415740d5986a009c14c860b015e02a405882030a8e003c90582bf03b603541378687076226fc1d3905887631a344409228874f3c9c755907f0f3e12141e441db89ee076c2ea853e873f138429843858a96291a155c00900a2151c19d80270c0a182c14f82ab070a10d4322863f0c8e04d40658133025a367c95d8d19255a0d9c1cf81c7232600141d3828d0f6e0dc48718233095e2af452888f90a9a2afa1d3c005053a091412581d30c5a0dac128853917163c42128c00514b6392440587ad100209421cfc0bb017204ec2a38027258e07040e1802501de1174654839f0dee0c6c1578017802e23c21cfc0b9017600942dc846109a50e168e780088557014409a81330a8509461558251149d0aae46c82ab11d10d8e69b8a9884a3293452e825114a9005e00b838b11250cce07a8cd117860eac5a6405180a20c9614d802680a30024028823f09d10abe00b8893010a142c9268a3515122b1424c8ab480a30dec18c80d3086a280c68c92bb053e0024013860b062a1e8414b8647231a09140d79089019604cc316813f06ce1cc436d8573055e10042fa84bd00a22024230911307220014078928d14b903c665e80f111e90c6603f800885f30a448c642af802e021428580f0853f0d34004408b8eee1e4c00f808b16b909c636b834e8013009c306800884df13bc0028a130305099604a827084132a3447a8385155901ee03d8d9d1e6a082477442339e9e16ac82f82528307151c48d8182801300241a7420f86d60a72004c0090dae06b40d7813503d71c944354023a36e009a004c6d703d604d401181330d8a13242678008810b29fc5138aa30ece2a7a004c7b70eb2151c013863f0c160a5c1468e61039e02142ae918d25763464004800d191a00e41ef83d70afe0dc43768005094e23c42ad8d411bf6083c8df4023826a07ac21a87590a8e009c302863f0c16213409986cf0992133c8cf82650a6a09bc04d80c505360a4c07a81a1231a00e409c8023053e2c6c1b685390d021c943b68232853f07041444023802e008c447428991e214e459c801684df1d6401392bb019634646cf864f017202ec1ef857f00b21032132c4cf099204cc0968759004e02c44fe8d072576346402881c1007204a440484450ab214aa119c0051f761b7410e821b1bb507ae3ac80270e3a14fc325801505f61d042e281e7826a24520edce010a61060e33a85070a12244a08ec50b0a1a2412078c74b22861eba073c0031a1203d205bc74b0666153a042c55d1a9901064238284804f003c0138041030611244f2402784de01fc013800f0082079c8ff8183216603c404289e913ba26cc05b8623074e2784357918711164224073810f0c823eea078c041030610d4013826f00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x374376890b03963bbc1de4011801619140138bcf0c8618f430286f3001202dc68b8155063e00444b640b78016191421f89c7004e2f3c321863d0c0a014409d86f322c200240de8877108a0c7c0ae8d35097a19ec008c90b002102060218207041a2f5200bc545008500461ff801700210146028833d0016191421f89c7004e0a5c321863d0de6458400485d31a6a072c04080270012002c302860b0c7a190c02886f30c8a0a5c0e580b7087e271c1ce8d350ba6009c14b86430c8a18f430586050de645841c8886b108221dc0ad818b00de1bb409883bd04de110414041cb937e0ffa0dec645004e18140aa4051801619140138bcf052e190c31e86050012014468b80a103c2055695680ce81431bcc1ff84f1080901460058027179e190c322863d0c16181437985d300a202841ce80b790d60eda050cc43087e271c013860522c2002489b8007255a0c7c040c86f0cf6062c420405180161bcc0138645052e2f3c2e9800900220ffc621843f000e005e1f28404802313947ca400b8022014400b800b003e009c0048299052600c4040863f0c8e0eac1b380a11dde252a050c3ab0a420f5c0a4842e8117001427a40818a7e06f2008c75900a204ec00b800b003e009c058918307560024302860b05320a4c42685610062004433484350c7e133c01c86db099209bc2458d85016e269c4b3899709322512028c3250015007e01380c905360a4c29f813b06e60ddc074871c802304ec60787590db244bc008400b8016034c68c8027002e0eac30583150c8e007c14b828d06e2135c0e7401f803e014419e406b82762022028c00b001200c40698027002e191c3058605075621ac2b08035899e082a00fc00b001200c4435800b001200c40138a03002e007c14e8263217a032c2ba813701762014401805112d9007e00580090062009c3028a03002e0e444b680cb0aea04dc05c80bb255a200c028400b802e002c5cd833d0012009c8c192610032182c302875910d6158401a81550f42007a01ac0270c16181442683ab0c7e01ac2e0808080172e6c00540218eb21b62005c0210012009c00b918324c200641d5860b001604ec14e8263006a031c31f864724f20d9c29e8eef129a1a0426187890256028201ac017004e002c14e82632306498494c80348017009c30586050012005c8c1926100320e4400580c724f2072c0a6808a83970eac24f41818b820ab2005c0270c161e8400b918324c20eac29f8c4306f206cc94c80350016004c05c8180804300240138017230649841d58759004204ec302860b109a15840aa863f00d60a220aac13b0a7e310c42f865b06e900860048017004e460c9308019002e009c8c1926107560024302860b0f42008431f806b0afe21ac040c759109a0162035c75909d62d04260820a8043009c305801f8eb20024607853f1886192c36c83792262008417140178012009c00f80170162055419e839d00d60a2c894918d01010626481834111dd055601380170162007c004800f0c620324305829b05320a4c8c69261003246fc0aa910f12ee49e422a844100be3e8a0aacf6d1e763e4c0e5805f1fe5005e00b8009003e0cf4013860b02aa0a5c1469129220646342a18081991a02020aac017003e0024035c0310305005e00f833d004e182c302800902aa0e7409d9299002e0ebc31480bd22c201ac3b691511eb2191c133812b0e86444a00bc155073a04ec00b4155804e062493082ed22a246348d381310ae616f40aa4189803e2e6c0048019030725ec4ae896912fa06244a541558522191c0a28178810302048df8ff91b4a0fd47f840819e46402200bc0272532181400f800903b610d431f8647018e01cc00b91bf0101005e095929924c2182c0aa8a7703e2005c26183950a6a060c4208cb7031507c6098805f07be316c7cd84c3096e173c2268e731579076e9308009087e310c24f92ad03b6078618f896c83b7039c0aa8a770412070e21c8a8e82ab3cec7c982111ff1039e80d8c3d1f3102064b6812b253209d404080a192e201441e18b5900061d0a045c96d08260144040c4c309561412028c53512e242441e18e22806b009c3028009003225b4209831e803f1d640048027001e18c4302860b003e026c05880a905360a64149813b231a158401a80c9230200c42678051041500d6334813b0eb220b4325885f0032189c2fc86590cfa46fc29a91cb065610b44c3898d12d616bc6c28e64803f009c30586050eb200240e1863f003e06b45cd81cf109a158468c92bb001600e4105815b0826020200fc1c30c7e009c30586050eb2002400f839d02760a744268561217a00d468c92bb0072082c0ad8081893a12341934035804e181400487590c16070c00f839d027615841d4829d217a133c098853504160ccc1c180e70b5d007e013860b0c0a1d64004801f1a324aec018803510d6158201ac1f10415007e0aa80270c1618143ac8009001e4a6426484cf0262088c0958b410f42076c930801904e2082c62592a70326010c001808b01ea160432d80ef216200d4406808101421dec3cc801f17b62fec5e98bd503c22f5a138c5610366146c43241f1893a12940bd41c38eb200240139179181e14fc069843f0db22e6c0e1839d258e11cc14e41c39886034c0138605226e04c4956817b093a12446e04009804e183400441b591fe) (ReplayFast.packedGroup 6 0x242c50e82fb05c603b42668b51001e0cf418f400fa21e028468a400b826a0cda002c00b001e3d2c013860d007204ec002800b075a0454008842f018a009c058800f0c0a182c323863f0d0e169403881e500a204cc1cf908906ce096426984af09c600a2008c00b022a009c002800f002200e409d871d002a181430582930b4a108c8c6833921d6468417d81e680730c94002c059019602e405d8d19000a00e4027c13b092900e6002800b004e181402c8a03001e182c03880d30c8e0c543068d19009e00441d682970722022c19c8039035e08c4844812881170ca40f585a4800b01640698647062a009c306800b075a1814501800f0c1601c41b380cb017234641698435009e004404587310db60ce40e99089014a04cc00280d50f6e0a341b885dd169a16fa06ad2c7053a14e437a824b04a2295a002c6db094e44a4963928d0dea0012052c37b05220a5c1ce8513251a001652b800501e22972045c3ad007216940d88b11027501c623e81af06610166013860b0c0a002c0078059035e04d48414059826a0f6a027c4e90c8a013a02aca4d12da0d0c555404f8022271c007800b009e00cc92887d0809f0044013860b22b2458201fc4770902418a01acdab04363c0a010c74301a1003e005800f0696002c1d680270c0a00d43ac80210526463405481b3015e198430585a500220cdc2b080d90cb60314420811903ee1f9201ac759036618f4249400f8016009c01080a9036602bc330860b0c0a16941d6800f10a600d409b80e10fca1c740fb86470c7e013a007c0270c1a002c1ad8021186a0a6c05481b3015e19840088e610162182c30285a5001e0c8c028871d007e005407080ed05ae0b6c15885b30186460402a89bf03f618da02ad1bf015501461d686470c7e066c217403f80160c8c0138021053602a40d980af00223984058860b0c0a1694306871d0a7e005416b85ad0562030c39291bf12da460419540358366030c02e8059006d008600580210c8a457c0a240218016009c30581b30c0a16943068011075a00fc3ac8b7d0696008401a80a4807f002c08a80270c1606cc30285a50c1a00441d6805500e2191c31f80dd00722104088803f10a607d40a7836b06da0a740dc8050807f009c00580110c1601540388647036618142d283ad0c7e00e408880dd108200fc306835b022a0c8c8b085c10336053c03181b906d62c6c1ef829d0a6217d488184b70986022c0de85310316001406a408b8a6225c464b808b046501c608a81b3075a310c38e80d305a6006c16b918f258d0156013860d06b6002c08a860b036618142d28011075a0c5c14b81c30c8e18fc06e803910820d7c1b085a703720e7486f8c0b030e1bdc6ef84b3021604dc0068c1306461c944b88e5d1ab6015403892268387009c148918d052e18341ad800b022a18140d98011001e310c38e80d30a7e055417d80e101da0b5c2768135011a070c7ac89bf0c6e086415341c3877a3d6415383050f150516013860b036618142d283ad0c7a190c32280dd138e21042da8336807f06cc00583ad004e051462189c701a644dc0bc80fb007e11fa0a2c0270c16002c0d986050b4a183400883ad0c8e18fc06e8039028a05e4881820f1815070610e901a837b06f472e8387042220aa0deca51157e0e2c47c418b9b6e3e941149042829f437c37b82e5029e00340e792c6822334345ac801b219901ee37f884880b303a43f2401180160eb4013811500fe0d1c45581370c0a182c2d283db1486286407081ef0fca1c7442083150c8e0372005c0590016002401380110baa01ec05880a9015e01fc18981110b9622542d0818b018a10bc258873d214606f426184bd210e00548a041bd89a64abc15e418b804e01ec05780a90012002c03f8313002222542d0859d0bfa02fe14c824080f7002c008807f09d1004600580270022463405e8293235d0046013800b0012004414c84588023002c00480590022091c1248d1901a64aec32386510e6218b202cc0270c1a002c00480270bbe016468d85df0eb2002401380c9053207a41214059801600242ef802714fa1a7c26d801101a64aec01a401180fe002e013860d00b20cf4005807b22c2195c00a85b50de60044013918d051e0a2c8c18629075e016405885c3001202fc21a86490bce067c2ca8eef14b606f40c58182837b29dc4788d3f0d3628fa05fc07b22c2002c2da91490de602fa0c5cefd1f26086c6d2407b80b20cf403d40b781d200da03dc07b00161914013801105260a6414d913f0162002461a90af12da02dc58d81c7011640448028417203101ee00880270016191414c913f0012072a02cc027002201ec8c6918317f1013e01c80c5004e02bc05480b100b21bb42e585a9009e0cb2047cff11fee0f947f9407b801644fc2ec85d30eb2009c00880b10012181431e829b0532191409d858310ee0edc047859d02b603740378eef0dda14c41de820500f60f04109408f8016009c30285d90eb218f4008829b02760edc3228299227e42bc05480b10136002406186cb0992133c098812b101a14d407a86830382023c777818b14be29045338a170932298a0c5c32b039646fa05bc55f237e29dc0e183fe8023002c00884e880a3280c88181368023004419e800b00a204ec01386050c7a1914321843f0c161bcc8b080090ba621141db81a50d96)) (q (ReplayFast.packedGroup 6 0x28b4150809d0cd228bc52d42c5851a0a4c07cc2c50895016e303860f00b60a5c14887090e1e0b6c07c81af048a063202dc6070c1e04ec02d8f8105da43ac17280c5054a1d5c22542ed80b60abc14c82e5819602ec2f6405b8c1e02f402d829301950b7e2d986d724bd08d611a842684eb372c6e983e71b7d03e67c082df01f209141a7426784ce09d41f883f31bb90a96152834e85bf3e0493d87fb01f103064ac80c107bd0b6e02d90890ace462a16cc3ab07f646fa158c82305610b4e29386d703c5063e1c9876b0756181c2c98293015202bc89e8827031e06440a487e5112e281c7c084fa8597164c382870b02e50b1e09980f4839f1b5c0b9413f839e0c241788e80813b0bc404e83091aa60fbc73f4121819602ec68c92bb068e0914090813f040216f426a42c5868e032c05c80bb1b3e4aec9638245027e1d5c37582a2827f074c0218d19027d0b0623b8fb0857f0a743ab85530e321bac8bb92c6857b09141a4927a856f1ccc8c8408b814231040458128856b1c2c159c15b0d1d090e0d188e4827b101c121813c855f11a412242a3848a0d1c15142ad8ca605ea155c44b01a5016e844805b1f6e0aca150c86d0cd6199a144c19102f104fe620813e850f2024065409381263432142cb1b049e1052045c08b245109d66e483f720d109c6138836311e109c61c288f084df0e2c4be4267a10241741fa8dd684c70b648ae419f816e067a00ec01d10d9098600d830b0db9096e0998178842f1c1c0d482170c5d096682b841b1c75095e4758a610a0229ba129c25b0b1e162c834425184a20fe48224251884210a4813413d880e04f42d7424ba0ca391c20f9078848716bc27c8511124507c60f8892c847f201409b41cd9d72418475884791d45006e6e88d6320a20fbc834400d801a006c58781cc846f0f7c109423394a22a0419f8abc83130624463400f801e25c2115c3c31af508a6252929c844b3ecc6ce83e91f79088e2d28852843f087c11b8d6e843f0f941f98d70843b13141ef4213842613cc28a4211842224b210dcb610bfe1d8a109d0070a3a369a108c97d0712252a0aec15d08cd083e10c82251ae5082e02391188413165c0264207845624b2102c5cd141d079e84481e683f702dc17141f58b4a07d442941f782e204ec44d41f18af626f20f7c3c3125d07ae49b89391262230c45f893283d33b9c6cd821f1f31079e8c383dd08c616ec19b41e186d2054a030c061234107762478efc83b702dc17241d78a62150425740dd8af203720e7cfe105ee3a5209ec13d1231025e43380968397188430f88e0838f14e416541c3884a095a0b7c16f006d039600080e48383001415a8dbc837b05ac01b4187875a02dc90f40e586b2218c1608884816f039405b403f8466094c241803e828f051c0de4099929202644ab410f830e252a07ed0910856043c20e8e2481b3036407e41bd8a3e05ea0d8ce8f1e0a0bdc7ee41ab80ba209a0a7c14f1dc239a41878f9c8337296c2e7881683172bdc4c485c91315061e52c82c11429056e679815a82ab00848c88dbc8133256c04c88c4829f114c72583051cf1052e11382191e5103de82d80f720ed0516739846b016504a65a78a9682230704781408b8d92022a059c0b3114d043e8488e22821703c429340d98b9e036456840fd81b225e207cc3ad0bdd03de20f8e4281ab035448040f18ae215a42f240ed945625c206ec56b0c2503662e685c912f5035646382c111b902962b38cf880bb498c02e9261017a0ada050c5790861027604e830905e23a0a04ecfe305ee3a5a047ce771dd60bdc7c7408b8d7e06ac3424083860e020a040c13b01f101de143809c80eb029c07e402b80fe00aa037c43d0c75019e35b826080b71adc37240178102005a02cc663080101461d782d280831d5c28c4039822601da00ec1d30039009e3a6872280471f9c16240218002043a00fc66506423f0420f8e1680230c241858e90801f2a041a08abc80170a0492e4009a0023a2c242901c800b009c306800524b211243ad80270016348429f87410c16002418a80d11496008c05880af017604ec42f80410f95002601380050892002c3058d210c4a189c29f92590eb6003c05880af01520a6c09d8009050a01d416d81d68013001401384490016003c14d82990162348487082fb0c4e1c847ad80110012007c00c91bf08a9004600287210016348431384491eb6009c007829b0276030c05480af181e01cc158400f80fe001426880050c6a016c224800b1a423d1417d853f181e1d6c09a8853067a1192005c00509a2001439084490eb6009c302860b0016052c068859d01a6482c525813b017202bc14c800f05421e1a007c027000a112400580d305320a4c05881dd01a202ec0a58a4b2416167417d860b0e421d6c2f391a101ee003c1b8925100120cf410291bf011d003e01380050892034c05780d102762024058925901c203b4266913b0a661bd411f400b80fe0014013844905f6496427f800b001e026c0588e6101861334098853301ea04ac010400f804e182c2f385b109fe001492c8449087e271c0378131098e01e426684450769002e013860b0bce16c450e80050e4200cc22482fb0c7a1d6c005809b01860e3c03783c500ce127a005c0270c16179c2d88005089218f43ad8d170e4200cc3029259138e0554098800b0012) (q (ReplayFast.packedGroup 6 0x6ec0f481dd041e087c06380bd017206740cb829700fe01e40398099000a130c267813106ca17a411181d5045206cc090880905ae447c25787170016037c57983c706863d62005c005001508a619883350b7a3d6a112c1b316262022111c0050bd20a4414b805d0443006425a81a6843f083c14b81bb00fe07a40ee800505de033c21a84c3099e127c00b81a6843b0bac3f542178bd20b3c71f420f837601fc0f481dd0132001410783ad022a01440dc8dbd011a133c2f48e3e841f06ec03f807303d2077404c80050986133c09585e900a207e46de91050032083c21f83651c7d083e88281b9040b12b449641e9899a07a2101c93b0d7a08120fac4cf0bd107a6002844b1885078636e843304fa17720eec1350375073e0d68286839709140d78286838703947dd41bb899a06d600282aa830306bc0728019029e219204cd2990301002e161800b013106a6841841900e1063e1d682ef016e063a0d3c33d01f1060634381811406128c09b419f81b6067c0be819303b5067e0b582ef05c105960b285c9156a2a2456287671469063e04a81e0830305cc09a868701a505ce266815c829724ec731814a82cb2acc5198a870ece2b0a0aec0050895056600290f51b79055e002858482a7173c2e68ad081f303e4506897a81f325dc6c280d901f225ea02dc07700b505364f889f913ee01bc4f6414ba0e641c4753883f1e4104866038120827301fc930915100ba01442b88282824306cc5d1845b108e203208ec0c3011200f2088c14d04ed016e38f91fd00b5033622f8551019a2a0a07cc55108be203c4b088390e0103de1cd8c5e81d3166c0744077814a0aec43d86b109a9014e03b805281d30aec34740e38e2e39d2032c06501ed00d60f4820f0069037e06f814b0221037e7e58ee704423e6206ec739216d007638587050c0e166c1ed82230cb6007206bc371049e0d12032c1c304b100ce01980648167087c78f40a38d9608a2050c0b11a0d02760d98474807b0eac01e40918e52195201dd0f10075022e0d38b7c80cb307c0324087808a0592033c8af1f75018e796897680b703748f5875d0b11014e18882e7071a0c4201cc2e305c203a489e4027948e0ae44de40118022009c01c82691ca100e618082ff1cb500460ee80111e0e0c3472740378c0e183c0fa886c804f0c0c17e83051d3100568cf8006802711ec7d74007826a001c0098593004e005462086111a4a00e492f85f3010d009e01380130b2608d40038757002a365c02985530dae008c04882250bd2178431c823b0b6200dc05880a9015e063c06282b100720b2c0b9819f0dd204cc2668e750166095a01ccc65000500de95d82cb057d009e00380150896365a00ac2df0027001c7dd80370daa175c01384c5043a0f740ab8013002a02ec0318c41116a1ba44fe8152806f001c80a8fbb004e15542638fed05ca422442189e70ace15c414c80c5048a0a92013c00708964052003c0390dae001c06982930072164c11a88271a5a170c14d80b105321674905833b03c6178426c85270b6616c40d482cb227a02ac1dd84b51e3e2b3c1a3830b145a06d452d8037004e148a01cc00701a60a6c14982991f0a245425d82db00720af436790eb04ce1c94185894a8073001c48a80391882403a01cc00701a60a4c48a82db01620a642ce860700720abc80782cf159603542dd85b7096a143406c81a920f900e62ce8757201e155c2dd8216800f001c01c829b2576038c029c59305364aec384870f039d00e600382d3000e1b5c09d80070b2608d42f485e109b208ec2b985b30b6218e401c809b015202bc0c780c50896470415882c70b26178426385730bd208ec21a81db0266071c449403989b218e495d82cb0071001e84f800680730afc225403791c6072c6984007807200dc14b829b2576280c68c80cb0172001c029818d00a2043c62082cf0116112c686823100361334640882480a7346450180510241001e14d8006806f00e409d805300b6026c14c82930162310405480af018a02842e58067094e0b6401b809d069e48a4138832304c20dcc15b810e813b02c450387250fca05248df4067886a0b6c87580d5059e1c941a7810f05de04e41378fed15960474837405b80a600e46cf809d000f346495d800680a704ec01c827304060d1c02d8299052602c405480af018a091405085cb03a648a4021803703f6019c25386dd08660984138825303760d440a480df050a1e443cc87e50f4a1dcc029912d014609d2033c2db24f5016e09d80391a32367c06583d9017602e4027805b094e09c407c859f051a08b41bb87310301016e68c92bb0072001e62080068073016c01c829705361c4c384870f0dba4aec5018d190036032c02880bb054604cc087830f0b7d00e602d84a7007204cc2df8067013a0a6436e8309021d027609985bf094e346412d85dd02b20352033c4a70276183c21a833b0772367c14c82930dba4644184861d0e561ccc3fb834f0ca6296c38c82630cd228bc516403980b6129c21a8347026604b42df803907b2019c14c86dd0612112c263889280cf04cc09680390b7e129c303860f2576346412d85dd235e0564956844b0ca646ec2aa84c7099a23e40ae82b5007d00e6253813b0c1e10d419d83af017a0ee401c8d9f00a20b1403387e5053246442b982dd01ae03a436e87390c3a) (ReplayFast.packedGroup 6 0x14062842f0aaa154c0ec80750bf600ac29d806f04f2024401f81c714a101d691d80c5068e09143439167000a3eec01090b7001900a600290c7004e1a1c157815d1229009e01384d10369009e06580bb1406001401385e9036a131c1ef8029026e42cc0ab8fba805306d42638005004e17a4099919b019602ec1ef80bd017234640058005233e47cc01486170576029468691bb03fa119c39281e10295009e50181b5004e04dc5b6800507d60922013c0cb098e034c2a98555017a4aec0058005068e009c0d680750c2e0aec052859f00ee1c64373858280eb056c1e94027800a0fac05d80bd000a009a037c1e506de086a034c999133e2674037898e804b06bc034802480cf4844337406592fe257c3b3898280b72b4c56f8ad900de2b8201ed18716fa134a015c095016e0da42c6402980160014074400b801600ac0148073020e01e40588081028e00f4261807f0132001426684cf0bd205cc6219137087e469c8ca8365017212d42088217093a019418f819b052e0a02015c20f013600a4039800b020e0264095805b0276050c04f83ed02fa0e3c015405b800a00a403f84cf0bd204ac10780c3013600f40058107013211c40bb8075037a010c450838f1b7a499c62c8b9f18b631c40418c74807b04d4014c1bb180600a2015c48901dd00a600581bb014e02b408380c10376002c08380b1000a00ac014920b02fa14a430b4029801606ec056802b027604b404c809b020e03d4217885b000a133c01485e9016206dc01e8069008f07cc6de8fba807b00a400581bb025a026404d810701ea03140b68005099e17a405887250382252c15d819f01b2023a015c005099e00a42f4812d013206ec04d800b020e03d4261816b085e0d9448a40298376002c26780b1000a0fac0058029027600ac157833b013206ec08380b100b60004033402980160d1c09680990376026c08380f5099e02c4002816b00ea03ec1f58027848a00360528200801700140058027075a0454044802900e601e403f80c30192133c2f48047035a009401e80b7001a04d402ec33501ba08a2006c28b0019011e00580290192030c03f807900e6009c08a83ad011204d402381af004a00f405b833504521ce45fc90b6808f01fc18b818700320c744064029800a00a426785e90016017414c80ab004e02cc02e84cd020600a418b800500620c7402340b3826602ae02e8027013247fc002800680bb009c0148115075a002c002805d015647fc1a585e880bb009c08a83ad00160174055c109074101760058029004e045426183ad013248ec029c05322ce448c0028fbb122a00040108dbd018a10bc85b853b00b70f844de4053838200147dd80a507c500a6013811500160eb40448005068e4a3c455880303da091c592840e804f0014013807f03ea002c013807f0052133c26180c901322d040d44039968238fa014c135004f002c01380af015200a409d8005099a00e42d48103008f112c38e4039800a02640038027804e00e467f84cb024e0424099800b048e074c02183a0807300a409d80270212040c40480d1004e04cc26784cd0986001401c8133099e00de12482410b6a497a013c0270016133404c8047214a159c2cc815d201e2452013c4cf099a130c0138037026e292c01cc0050bd210d401881a6806f06dc013c4cd004e470c00290ac804f026400584cf099a130c014833b013603d400280370b862ecc013917b00a600e49058365015500e60028435018a07ec0e3805a804f001401b8bb303c6026c07a815d21ea482c6488365007244f405580b3004e12d409f405b94b6295c5068243019900de1229167122a3eec1f084350002296c4e289cb1392233c4dd869d0b9234fa014c05b0262002c14d80290986016c04c8005099a017467f84cf0bd200dc19e86a680bb016c081810900520c4c404800b07320eac097405b8132002c04d805b00fe017488280f5001601e409583a080b7017401480050986307c26684cf01f2167c02d40f9800a00a460f84cf00ba125c26691c3098602640688249006d0176014800b015202bc060807f00160a3c02e82950052001426184cd099e17a411040c18132001409b85a90aee0c4c011818d21b63eea01bc0050bd210d401880f90312081c0318979034600047dd80c1127e0d4c4bd4029801602640028007005204940848aa9074100a601480050132001c005809b18060e8c07a87170e2612bc09690e300a20224652823c805300140c98099000e064426183a307321c5c389870f02920544257802908de17c4126401181ea0e82005c099000a0774005813b0022065c05c80bb017a200c09b928f018e203426184cf168206c411482d717364b1c01b41b1800a00440cb81dd001604ec05d80b910064a3c267813709862d0406380990bd206a619e8f58806f17a46de8e3e802306a40658079001604ec03f8073030a04ac09884cf099a130c0ee8099000a2e6c14e85f700220eb4177874308e609940ea80372452075a008c33d03b6004461385e901b206c20edc5e903363a3c71581df1ff106a6065807f00f20724005813b00e606140958131099e133426181dd000a033c21a81e9075a0484008859b074a19fc0ed83db19ba06a2090c5e90336009c0908fa7000207c20f4c00500fe17a409c833d003203e2090c5e90336009c7fc400b899a)))) (q (q (ReplayFast.packedGroup 6 0x46006807f0036134400882990369004603f801b069a00440cb813709a202f40ce8191001600b47a580e1210e06d200dc011017a02ec05c819d032e0644006807f0016001400f81370042131c40f83650046012c04e90a3003601fc14c80d28037071405e80bb017206740cb8191016a001421a80c50aaa154c159801b03c601c411c8297010a03f411983c30052224c18082e91fd500a61288e2c80370c4c11c84e7000a084c00d85dd052e0a3425380d7086628b41808a4711ca29545278a4d06aa057c3ef4023800a01fc00f803680430c4c26980370096071404e90a321a60084123914103c60df2010c201211216f47c5401f802202f405d800d0016001400f8b23000d007e1a3807f00160014003914b079612a41224011801a01fc06580af000a004401180a9003e1bf4005810d0086074c05f401f801a01fc06580050016472c0034011801a01fc937807f001a002c06591cb000a001c124400d801a01fc8828011003e1344010800d026204d403f800b000a01140c8819d017a36f401485c30d9601840f5814f078e0ffa014c005001a01fc02280bd003e36f4264819d03220d9400884d1004204d40058029234a159c1e88e3e80532df400c84028023003403f9105003e003400884c9033a06441b280c3017a0004010807f00f2002c00283cd1c7e1b04078924b02c6413c26a86008023000400f84c90042003403f801115ca0122008c021019e026c0068131025601e4005802924fe0042014c00d0042033c00f86870002132401c401f801a04d403f80050bd2007c1018029017a36f40f88f9a8053003403f80050bd2007c1018029098e0084098800b019e01144ef825d1eba314c0e6856b03b2451200fc029001a01fc0108131026a01e402980c3220a02f405c8001000a17a400f8eeb1c3647cc7b4401f80160f3405c8001000a007c346814f0335007e00280410316104400f40538002003401484c7000a01fc2f48021008a01267ae8c530ace42ec71f40458042033c04d800d026204ac03c801100421a1c0674031961247ea014c005001a01fc2f48021025604d400584d3007600a4018403b80fe01e40d7803b017a20248449261159208a201dc07f24c606bc0398743007607fc3b685730b7a00ac25e403b8016009e84480268053003403f9105000a003403f85e9026a0064005803d000200840148c6b18b6018c223897880530014006807f0bd204d400c80010016134c010813100f200a402983cd1c7e278c25b85671ce6210c005880902361a3a014c005001a01fc2f48135003221ac006849f0256001403f85e9026a00840678089001600f4000813100f201cc0c2880d01d600ec943802901b23f42014c5e9005100ee0a78399024100be745900108f6405a010c00d00fe4414010402b80161d0c13d40298002003c4b881531f35008600680c7026204d403f800b000a008493f85e90d9600bc2648029005606bc93186f3011609ac0228e7313bd00ae03f800b038200ac5cf800318ea12144ef402b829e031c005826b1ce6270a014c07f000a00bc005927f018e032400084ad029e09ac7398a50804300340638131025604d403f807900e6002c01084c909a200ac01d81af24c606143a18139011601144ef920900510116002815480770064496402b801a0084064812b095a06e401581af022204e4045839902c500ae00680c9095a4a640108135000a00643ed812b0002134426480c7026201fc005874312e200a6296813d00550086006813500fe001401484c7168200ec1018045035e498c002807f001603249048553098e04ac03c80730372044404b8049004236f48c88473160d012654e814c808b00640e08e631f7d00ee006800b018e03240149209098e2d042a98135026204ac03f807900e6001400084ad037200ec00c81af0e86025c0ca8a9d1cde062c02d82c11fa900ee0008069201639d412f8fd10582062c1e18e6c8053003409a807f005200ec931803080770034002807f0052080c00584d3025604d401881b9018e01fc00581af02221d0c09c852d027a009c02f8fd480630014101800b007a07041038f9a8053003409580c9095a06e4000800b09a6031c09a8029035e04443a181390a5a04f48698e191dd2063c13e8f668053002c00680c9025612b494c8001018e04d403f8005003200a4296813d1faa3ecc4b883c3031500a603f886b0e85009e2f190d2801b009c006802901a216745258031007500b601682488063482c87a859d0992002c099834d06961b3c36b81590c9e448c392868700dd00a600684d102b900360068027224600a4013803101a21674525803ba38601141d0403180520034013800b000a17a401891cb0092002c49980c5000a080c03a8021038236f485b892f00760f0c8ff8207200d01d60028203126607bc7da40498002002c01391cb000a00342f480292476012426383df1f75012650f8045024e175c1d0402980521674096800d004e00140ac83a1009217a480a406f92e205144a54029801a009c891802880a7266c4c7899f119626740d1861f17dd00ae73a825f1f9d00a609980270136002c8e580f5000a00342f4812d247605742638052801b00141f5800d0492300c013400d804e300c1a38005048a00a487a82c9001900a60138347048a00a434384c7025a074c02181330016) (ReplayFast.packedGroup 6 0x403a008c1010025003e00082d1001b034c000c00d018a0024005801b001e00340628009014e02b400085a922ae15dc24d400f801a0314004800b00360004005800d2396002405880a7015a001400781c30b5100060008009001a02c400580050d9e03a2000c011001a0314004812d034200040de816d0012029c062812d01b602c40a080ad004a04cc00591cb003a070400a401d8012050405680a7004a02c40028245089644842b38fec80230034004800f018a02c405380ad0016448c008801b83ee021a008c005030216a2000c12d001a002406281a1028206f409d83ed140e05b406d8133000a427c004800d0162002c8e5801100020014023834e8003002c94a81c70002005673a8a9104d900461169122801b002400a81050202002c006804d0ade0a1a006c015001a005409380108033001432940158012001468c82ac802707dc0438c8900d5003600680090202041400280cb1a320a1c05c80bb009e03940b0886f02ea00da006c00902020414006400f80120c4c12485d100960404008800f02260fb2008c009020204140068457001f073c0e5400d8012001405888a5050d000600089bc8013004400a801d0012066401887d70b39000e00185e9001a316c65c805f059900361d6800f0786443a004c01d002a0044006800b000a00242688019017a1adc88580d10e3a04ac0988119016e1a0c25a81ab0a5a04f414580131f92406410c8f26803300242688005096a0064098801d002a006c02980330041006e00c801b0012002c904812b09a2132400e80110046007c7d74023818601cc0058005031a03b4565811d0e863614013401b8012002c00c92090262134400e80150022001462184b50036014c030802192160ffa00dc4b512da25c41e18faf1d3a006c06a401980121344264801d002a0044006800b000a034c068920b015202bc05d91c306ca027425a8f4b0032008c1058034803312d48e5897112da1a041e1891520021b2c1058b548013007400a8011001a002405e86b72216034438e812b016e0a4c05e80d100ba06aa009c28b005100260028011003a005400680130012008409580c3003208a40d9802a803317a49308e610031008e05780a90fde172c01180c3101a012405b822924c1008e05780a90fde172c2d4920b00921c7432780e10451002600580132396003400280110bd2007400a80210256030c01184c7168200bc004802d1eb100be18b8229063a00ae05b871c8013008400980c3003a008c26380150262002c8e58005002200ac19e8008804700140058011002a0084095801d09a600ec01e80130186472c015886b004500b6887844312f1008600580132396004400e8015000a17a401085e90d4d004e00280110bd2007400a800d001600e402a812b0262482400984c7188600b41b2871d007e0114020802f077500fe00285e900a500e600280110bd2007400a800d0016004c26380d3025604c49048c43019e00b41b280b50e3a00fc13f80410072016a020c0cf017201e4020405b8bd200ac8878979078638fc82d86330b9206fa01fc4c701a604ac0059209026200142f483bb04fe0cf4017c005001617a4016871d019e02e41148717007d0026017825f0011004e0028011003a005400584d3022e00c402a81310076033c01e84b50026033c0028217067a024c18f4055803a034a018c00b103e482409b400f8bd20eb4018800f1971014e06f822f0093039c6918fcb042a3cca01fc2d7007d011600285e901a6498471f8f59044e083408f8f4c808308a416b8225007f2e6c963403992f210f44b740138bd2017c5a089e3096e39c47e585671f8e00c41e88012805308744a5402792e625a4227897480430cf40f38914803f25b41e18970803b001484f80150022003400580050bd2007c1d68115004201cc03c81310192031c904849f004e131c2a9802d0e86025c0ca8029003a17a402a8a9d044e092c59783be805b00b402b401d898e0eb4098806d022a0c5c0058005063a1d0c0ca8039007e00743464039933e263c4cc87cf1339009e01080c7003e04541d680150016134c01e81af0e86009a010c01f002200548ff90b302ba154c0f38020806f032c0498a9c804300142f4800b006e00847dd4037a3fe04541d6800b1b3e02f4043402181da035416785110455007e005801f2412031c06481310256001400885e9002a0574263855300420ebc35b81ab0e8642f40ca8029001e443c06c83c3077d00a62f480fd0316408c8098e8f0a5e407a010c021003e00540059209026204ac0398005002217a401581f9005a00a400c402182ba154c26380150016007c90480c7019204ac03c8073086a00440028021075e1adc0d58743217a0cf42f480fd031623244c0898509fa408a010c1310bd20084015802d0786000c24f809702ca0efa016c13b031a095438980e2804704ac0368005002217a400a800b0e8614b409e8023221e0f0c06c82d4803f002c0088015000a17a40ae84c7005a472c00680a9015e007c00281370b52118c0c68fba805b131c00a8005002217a40058a03026e42cc00f402b8bd200c400780ed1f3500a6063800b000a0cf4933918f0ad6435489380ed01aa043c07987c3174e00aa011c5e901b225b43818970804301944a0401fa1ae0cf411b4015802a003200dc0f3021d005600580050029)) (q (ReplayFast.packedGroup 4 0x6004800b000e02b4008800d0012001c05380ad000204ec04f85a88003001c004816b0cee0024003800d000202c405380ad000a16a42be908c801b00040028009000e02c436b83ea800f0024002800700020aa40068143001601e42f48135025604c424f84c90d820bd40288289006602e4404807b00ce0694222805901dd00360028001000e17a415486d70012032c50180b9017608fa003c07f000200240058005019602e405d800d041220142be8313000e4232006c00900fe3464069801902f500060048001001a030c04f813b02d6127a006c0010262000400592090002004c004800f1886271c067807300f20204000807f001a02f403c8009000a36f471f8d0b002a159c2b88bae802700240078c4302f6033c05e800100e601e4040800b000a004c88e86c702b634f2009c00100f201fc006800f019e271c62180090142005405e8005002638fa00ac0bd1682023442184b7053e0eca009c05f021e3d643c5830517360a9a007c00100e6002400580c7001e03fc0b4816702fd003e0009299000201cc00480790102031c006807f001600140079105065e16043e08180801f0004039800900f2020400483970002031c03f800b000a04ac24f816f028615bc2c0818d0d2239d402b400d826a0006006800f000200240588005014a) (q (ReplayFast.packedGroup 3 0x10c0e983ad24fa49cc19e80070162070462d400580060014006801301461b2c5d9400d801a0024001810100021cdc397800b000a003c05892a50e32185a009c07f0002010c0e98247002304cc001400f80fe001a006c07f0012000c00081712575000e00480010326000c006817880070004397873d0012002c002801100f201fc09a8013013602c4064800f2412000c1ab86d880270004008813500fe01e400981c9002e0812009c009072e002c0028129002200241cb807f173604d403f800107561cbc1d6873d000a005c0c1810b0db100460038001001b002c006400f83a2476407a400d8136300c03e4007a576) (ReplayFast.packedGroup 2 0xc0988003000a00348bf80010012040402181d300160044091800701622d8464481c101ee24b2006c0030262000495d80050012000c082800d22320404000804303a61cdc397800b01624a9464481c10e320fec1088c5e801b001400480030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33199 : (runProg 6 (evenMask 217) (s33199,get4 s33199 0) p33199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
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
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h32 h36 h72 h76 h88 h90 h96 h100 h102 h103 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33199 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7645,(R u1 Z5 1)⟩,⟨Z969,Z5401,Z969,Z969⟩,⟨Z1875,Z6232,Z1875,Z1875⟩,⟨(R u113 Z2745 113),Z6934,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,(R (R Z4272 u32 32) u96 96),Z7831,Z194⟩,⟨Z1087,(R (R Z5601 u32 32) u96 96),Z1087,Z1087⟩,⟨Z2154,Z6410,Z2154,Z2154⟩,⟨Z3002,Z7100,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5145 u32 32) u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1301,(R Z5835 u103 103),Z1301,Z1301⟩,⟨Z2357,Z6578,Z2357,Z2357⟩,⟨(R Z3201 u54 54),Z7229,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z723 u80 80),(R Z5278 u102 102),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1507,Z6076,Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z6772,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z7446,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7677,(R u65 Z31 65)⟩,⟨Z985,Z5436,Z985,Z985⟩,⟨Z1933,Z6272,Z1933,Z1933⟩,⟨(R u63 Z2815 63),Z6971,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z268 u8 8),(R (R (R Z4524 u32 32) u96 96) u103 103),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1130,(R (R (R Z5718 u32 32) u96 96) u102 102),Z1130,Z1130⟩,⟨(R u108 Z2176 108),Z6450,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3049 127),Z7133,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5182,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1366,Z5964,Z1366,Z1366⟩,⟨Z2384,Z6640,Z2384,Z2384⟩,⟨(R u63 Z3238 63),Z7262,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z5297,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R Z1551 u90 90),(R Z6116 u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2575 113),Z6815,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3501,(R Z7513 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,Z7720,(R u65 Z64 65)⟩,⟨(R Z1017 u88 88),(R (R Z5512 u90 90) u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u36 Z2041 36),Z6314,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2891,Z7013,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z343 79),Z4673,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1189,(R (R Z5739 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u108 Z2271 108),Z6494,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3105 108),Z7177,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5213 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1403,Z5998,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6713,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z7336,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z889,(R (R Z5332 u90 90) u103 103),Z889,Z889⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨Z2645,Z6841,Z2645,Z2645⟩,⟨Z3566,(R Z7539 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4169,Z7756,(R u65 Z126 65)⟩,⟨Z1053,(R (R Z5552 u90 90) u102 102),Z1053,Z1053⟩,⟨Z2122,(R Z6362 u88 88),Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z7064,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5094 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1283 u90 90),(R Z5800 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2331,Z6538,Z2331,Z2331⟩,⟨(R u63 Z3128 63),(R Z7203 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,Z5241,Z694,Z694⟩,⟨Z1480,Z6038,Z1480,Z1480⟩,⟨(R u49 Z2515 49),Z6747,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,(R Z7400 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z939,(R (R Z5367 u32 32) u96 96),Z939,Z939⟩,⟨(R (R Z1814 u100 100) u103 103),Z6192,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2694 u100 100),(R Z6887 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3661,Z7581,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7651,(R u65 Z19 65)⟩,⟨Z973,Z5408,Z973,Z973⟩,⟨Z1893,Z6244,Z1893,Z1893⟩,⟨(R u118 Z2790 118),Z6939,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4328 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,(R (R Z5606 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u108 Z2163 108),Z6418,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3012,Z7108,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z500 76),(R Z5158 u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1305,Z5850,Z1305,Z1305⟩,⟨Z2361,Z6590,Z2361,Z2361⟩,⟨(R u118 Z3212 118),Z7238,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5282 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1518,Z6088,Z1518,Z1518⟩,⟨(R u49 Z2544 49),Z6782,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z7471,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7690,(R u1 Z36 1)⟩,⟨Z989,(R (R (R Z5456 u32 32) u96 96) u103 103),Z989,Z989⟩,⟨Z1942,Z6284,Z1942,Z1942⟩,⟨(R u127 Z2841 127),Z6978,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4532 u32 32) u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1142,(R (R (R Z5722 u32 32) u96 96) u102 102),Z1142,Z1142⟩,⟨Z2180,Z6458,Z2180,Z2180⟩,⟨(R u127 Z3057 127),Z7144,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z5194 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1376,Z5972,Z1376,Z1376⟩,⟨Z2393,Z6658,Z2393,Z2393⟩,⟨(R u127 Z3249 127),Z7275,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5303,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6124,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6820,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,(R Z7521 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7734,(R u65 Z68 65)⟩,⟨(R Z1022 u88 88),(R (R Z5523 u90 90) u102 102),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u72 Z2076 72),Z6322,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2902,Z7033,Z2902,Z2902⟩⟩,⟨⟨(R u72 Z392 72),(R Z5064 u102 102),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1208 u8 8) u32 32),(R (R Z5744 u32 32) u96 96),(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6504,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3110,Z7184,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z656 79),(R Z5223 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1429,Z6006,Z1429,Z1429⟩,⟨(R Z2475 u44 44),Z6721,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3266 63),Z7355,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z911 u90 90),(R Z5336 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1737,Z6160,Z1737,Z1737⟩,⟨(R u36 Z2664 36),Z6847,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3589,(R Z7548 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4206,Z7767,(R u65 Z130 65)⟩,⟨Z1070,(R (R Z5560 u90 90) u103 103),Z1070,Z1070⟩,⟨Z2131,(R Z6372 u88 88),Z2131,Z2131⟩,⟨Z2965,(R Z7083 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5107 u90 90) u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1289,(R Z5806 u102 102),Z1289,Z1289⟩,⟨Z2344,Z6546,Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R Z7211 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,(R (R Z5247 u32 32) u96 96),Z704,Z704⟩,⟨Z1490,Z6050,Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6751,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z7408 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z949,(R (R Z5371 u32 32) u96 96),Z949,Z949⟩,⟨(R u36 Z1822 36),Z6200,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2698 u100 100),(R Z6903 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3680,Z7590,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,Z7663,(R u65 Z23 65)⟩,⟨Z977,(R Z5418 u90 90),Z977,Z977⟩,⟨(R (R Z1919 u102 102) u103 103),Z6252,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6949 u88 88),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4410 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1111 118),(R (R Z5656 u32 32) u96 96),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2168,Z6426,Z2168,Z2168⟩,⟨(R Z3016 u90 90),Z7117,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5162 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1310,Z5859,Z1310,Z1310⟩,⟨Z2366,Z6604,Z2366,Z2366⟩,⟨(R u118 Z3220 118),Z7244,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5288 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1534,Z6100,Z1534,Z1534⟩,⟨(R u49 Z2551 49),Z6790,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R Z7500 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,Z7696,(R u1 Z40 1)⟩,⟨Z1000,(R (R Z5460 u32 32) u96 96),Z1000,Z1000⟩,⟨Z2001,Z6298,Z2001,Z2001⟩,⟨Z2859,Z6985,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4540 u32 32) u96 96),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1174,(R (R (R Z5728 u32 32) u96 96) u103 103),Z1174,Z1174⟩,⟨Z2203,Z6468,Z2203,Z2203⟩,⟨Z3068,Z7160,Z3068,Z3068⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5200 u103 103),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1388,Z5980,Z1388,Z1388⟩,⟨(R Z2398 u102 102),Z6670,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3253 127),(R Z7309 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5313 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6132,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6830,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3546,(R Z7525 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3882,Z7740,Z87⟩,⟨Z1032,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1032,Z1032⟩,⟨Z2095,Z6336,Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z7042,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z5077 u32 32) u96 96),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1248,(R (R Z5750 u32 32) u96 96),Z1248,Z1248⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6518,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u108 Z3114 108),Z7191,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5228 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1447,Z6018,Z1447,Z1447⟩,⟨(R Z2479 u44 44),Z6731,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3272 63),Z7367,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z915 u90 90),Z5345,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1762 u100 100),Z6172,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2669,Z6855,Z2669,Z2669⟩,⟨Z3620,(R Z7554 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4226,Z7784,(R (R Z162 u8 8) u12 12)⟩,⟨Z1075,(R Z5572 u90 90),Z1075,Z1075⟩,⟨Z2136,(R Z6390 u88 88),Z2136,Z2136⟩,⟨Z2984,(R Z7088 u88 88),Z2984,Z2984⟩⟩,⟨⟨Z459,(R (R Z5127 u32 32) u96 96),Z459,Z459⟩,⟨Z1293,(R Z5810 u102 102),Z1293,Z1293⟩,⟨Z2349,Z6558,Z2349,Z2349⟩,⟨(R u127 Z3164 127),Z7216,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,(R (R Z5261 u32 32) u96 96),Z714,Z714⟩,⟨Z1494,Z6058,Z1494,Z1494⟩,⟨(R u113 Z2530 113),Z6755,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z7433,Z3352,Z3352⟩⟩,⟨⟨Z953,(R Z5384 u102 102),Z953,Z953⟩,⟨(R u36 Z1830 36),Z6208,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6908,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3686,Z7633,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,Z7669,(R u65 Z27 65)⟩,⟨Z981,(R Z5424 u90 90),Z981,Z981⟩,⟨Z1926,Z6264,Z1926,Z1926⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6955 u88 88),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4472 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 Z1121 118),(R (R Z5662 u32 32) u96 96),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2172,Z6438,Z2172,Z2172⟩,⟨(R u63 Z3024 63),Z7127,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5174,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1343,Z5956,Z1343,Z1343⟩,⟨Z2377,Z6620,Z2377,Z2377⟩,⟨Z3226,Z7250,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z752 79),Z5292,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6108,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2571 113),(R Z6797 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3495,(R Z7505 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,Z7708,(R u1 Z44 1)⟩,⟨Z1010,(R (R Z5473 u102 102) u103 103),Z1010,Z1010⟩,⟨Z2032,Z6306,Z2032,Z2032⟩,⟨(R Z2883 u54 54),Z6992,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R (R Z4548 u32 32) u96 96),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R Z1180 u88 88),(R (R Z5734 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2223 108),Z6482,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3095 u44 44),Z7171,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z618,Z5205,Z618,Z618⟩,⟨Z1393,Z5990,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6698,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z7321,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z885,Z5324,Z885,Z885⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6140,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6836,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,(R Z7531 u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4134 u90 90),Z7750,(R u1 Z104 1)⟩,⟨Z1045,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1045,Z1045⟩,⟨Z2110,(R Z6350 u88 88),Z2110,Z2110⟩,⟨(R u113 Z2946 113),Z7050,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5088 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1274,(R Z5796 u102 102),Z1274,Z1274⟩,⟨Z2318,Z6530,Z2318,Z2318⟩,⟨Z3119,Z7198,Z3119,Z3119⟩⟩,⟨⟨Z688,(R Z5232 u90 90),Z688,Z688⟩,⟨Z1465,Z6030,Z1465,Z1465⟩,⟨(R u49 Z2509 49),Z6739,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),Z7380,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z926,Z5356,Z926,Z926⟩,⟨(R u36 Z1771 36),Z6184,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2684,Z6873,Z2684,Z2684⟩,⟨Z3641,Z7567,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4266,Z7812,(R u76 (R u72 Z178 72) 76)⟩,⟨Z1079,(R Z5580 u90 90),Z1079,Z1079⟩,⟨Z2144,Z6402,Z2144,Z2144⟩,⟨Z2991,(R Z7094 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z5141 u32 32) u96 96),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1297,(R Z5817 u103 103),Z1297,Z1297⟩,⟨Z2353,Z6570,Z2353,Z2353⟩,⟨Z3177,Z7224,Z3177,Z3177⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5265 u32 32) u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1499,Z6066,Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6763,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3376,Z7441,Z3376,Z3376⟩⟩,⟨⟨Z964,(R Z5388 u102 102),Z964,Z964⟩,⟨(R (R u36 Z1840 36) u44 44),Z6220,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2738 113),Z6916,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3710,Z7640,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,Z7646,(R u1 Z9 1)⟩,⟨Z970,Z5402,Z970,Z970⟩,⟨Z1879,Z6234,Z1879,Z1879⟩,⟨(R u118 Z2781 118),Z6935,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u1 Z200 1),Z4298,Z7839,(R u1 Z200 1)⟩,⟨Z1088,(R (R Z5602 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2155,Z6412,Z2155,Z2155⟩,⟨Z3003,Z7104,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z5146 u32 32) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1302,Z5838,Z1302,Z1302⟩,⟨Z2358,Z6580,Z2358,Z2358⟩,⟨(R Z3203 u54 54),Z7231,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5279 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1508,Z6078,Z1508,Z1508⟩,⟨(R u113 Z2540 113),Z6775,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,Z7450,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,Z7682,(R u65 Z32 65)⟩,⟨Z986,Z5441,Z986,Z986⟩,⟨Z1935,Z6278,Z1935,Z1935⟩,⟨(R u63 Z2826 63),Z6972,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4526 u32 32) u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1135,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1135,Z1135⟩,⟨(R u108 Z2177 108),Z6452,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3050 127),Z7134,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z593 76),Z5183,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1369,Z5966,Z1369,Z1369⟩,⟨Z2386,Z6644,Z2386,Z2386⟩,⟨(R u63 Z3241 63),Z7264,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z762 15),Z5299,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6118,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2576 113),Z6817,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3505,(R Z7515 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,Z7727,(R u65 Z65 65)⟩,⟨(R Z1018 u88 88),(R Z5514 u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u36 Z2042 36),Z6316,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u118 Z2896 118),Z7019,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u72 Z380 72),Z5057,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1195,(R (R Z5740 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6496,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3106,Z7178,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),Z5218,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1409,Z6000,Z1409,Z1409⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6714,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3262 127),Z7340,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z902,(R Z5333 u90 90),Z902,Z902⟩,⟨(R u36 Z1723 36),Z6154,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2647,Z6842,Z2647,Z2647⟩,⟨Z3572,(R Z7542 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4190,Z7758,(R u65 Z127 65)⟩,⟨Z1057,(R (R Z5553 u90 90) u102 102),Z1057,Z1057⟩,⟨Z2125,(R Z6364 u88 88),Z2125,Z2125⟩,⟨(R u113 Z2956 113),Z7067,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5102 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1285 u90 90),(R Z5801 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2340,Z6540,Z2340,Z2340⟩,⟨(R u63 Z3140 63),(R Z7204 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,Z5243,Z695,Z695⟩,⟨Z1481,Z6040,Z1481,Z1481⟩,⟨(R u49 Z2518 49),Z6748,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7401 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z940,(R (R Z5368 u32 32) u96 96),Z940,Z940⟩,⟨(R Z1817 u103 103),Z6194,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2695,Z6890,Z2695,Z2695⟩,⟨Z3665,Z7585,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z7653,(R u65 Z20 65)⟩,⟨Z974,Z5411,Z974,Z974⟩,⟨Z1894,Z6246,Z1894,Z1894⟩,⟨(R u118 Z2792 118),Z6943,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4374 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1108,(R (R Z5607 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u108 Z2164 108),Z6420,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3013 u90 90),Z7111,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z503,(R Z5159 u102 102),Z503,Z503⟩,⟨Z1306,Z5853,Z1306,Z1306⟩,⟨Z2362,Z6592,Z2362,Z2362⟩,⟨(R u118 Z3214 118),Z7239,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5283 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1519,Z6090,Z1519,Z1519⟩,⟨(R u49 Z2545 49),Z6783,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z7473,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,Z7691,(R u1 Z37 1)⟩,⟨Z990,(R (R Z5457 u32 32) u96 96),Z990,Z990⟩,⟨(R Z1945 u54 54),Z6290,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u127 Z2847 127),Z6979,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z281,(R (R Z4534 u32 32) u96 96),Z281,Z281⟩,⟨Z1155,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1155,Z1155⟩,⟨Z2181,Z6460,Z2181,Z2181⟩,⟨(R u127 Z3061 127),Z7154,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5195,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1381,(R Z5974 u88 88),Z1381,Z1381⟩,⟨(R Z2395 u102 102),Z6660,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3250 127),Z7277,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5304,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6126,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6822,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3525,(R Z7522 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,Z7735,(R u65 Z69 65)⟩,⟨Z1023,(R Z5525 u90 90),Z1023,Z1023⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z6326,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R Z2910 u88 88),(R Z7039 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5066,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1235,(R (R Z5747 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u108 Z2280 108),Z6508,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3111 108),Z7185,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u76 Z1430 76),Z6008,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2476 u44 44),Z6722,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3267 63),Z7356,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z912 u90 90),(R Z5337 u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6166,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2665,Z6848,Z2665,Z2665⟩,⟨Z3591,(R Z7549 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4210 u32 32) u96 96),Z7772,Z139⟩,⟨Z1071,(R (R Z5562 u90 90) u103 103),Z1071,Z1071⟩,⟨Z2133,(R Z6374 u88 88),Z2133,Z2133⟩,⟨Z2977,(R Z7084 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z450 65),(R Z5108 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1290,(R Z5807 u102 102),Z1290,Z1290⟩,⟨Z2345,Z6548,Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R Z7212 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z705,(R Z5249 u102 102),Z705,Z705⟩,⟨Z1491,Z6052,Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6752,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,Z7412,Z3327,Z3327⟩⟩,⟨⟨Z950,(R (R Z5372 u32 32) u96 96),Z950,Z950⟩,⟨(R u36 Z1824 36),Z6202,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2699 u100 100),Z6905,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3682,Z7596,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,Z7664,(R u65 Z24 65)⟩,⟨Z978,(R Z5419 u90 90),Z978,Z978⟩,⟨(R (R Z1920 u102 102) u103 103),Z6254,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u118 Z2801 118),(R Z6950 u88 88),(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4426 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 Z1112 118),(R (R Z5658 u32 32) u96 96),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2169,Z6428,Z2169,Z2169⟩,⟨(R Z3017 u90 90),Z7118,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5164 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1311,Z5869,Z1311,Z1311⟩,⟨Z2367,Z6608,Z2367,Z2367⟩,⟨(R u118 Z3221 118),Z7245,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5289 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1535,Z6102,Z1535,Z1535⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6794 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3489,(R Z7501 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z7698,(R u1 Z41 1)⟩,⟨Z1004,(R (R Z5461 u32 32) u96 96),Z1004,Z1004⟩,⟨Z2002,Z6300,Z2002,Z2002⟩,⟨Z2866,Z6986,Z2866,Z2866⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4542 u32 32) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1176 u88 88),(R (R (R Z5729 u32 32) u96 96) u103 103),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2212 u44 44),Z6470,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,Z7162,Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5201,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1389,Z5982,Z1389,Z1389⟩,⟨(R Z2399 u102 102),Z6672,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3254 127),(R Z7313 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5316 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6134,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6832,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3547,(R Z7527 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z7741,Z88⟩,⟨Z1037,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1037,Z1037⟩,⟨Z2096,Z6338,Z2096,Z2096⟩,⟨(R u49 Z2932 49),Z7043,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z5079 u102 102),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1259,(R (R Z5789 u102 102) u103 103),Z1259,Z1259⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6520,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3115,Z7192,Z3115,Z3115⟩⟩,⟨⟨Z669,(R Z5229 u90 90),Z669,Z669⟩,⟨Z1452,Z6020,Z1452,Z1452⟩,⟨(R u108 Z2491 108),Z6735,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3291 127),Z7370,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z917,Z5348,Z917,Z917⟩,⟨(R Z1763 u102 102),Z6174,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2678,Z6860,Z2678,Z2678⟩,⟨Z3632,(R Z7556 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4238,Z7795,(R u76 (R u72 Z172 72) 76)⟩,⟨Z1076,(R Z5573 u90 90),Z1076,Z1076⟩,⟨Z2141,(R Z6392 u88 88),Z2141,Z2141⟩,⟨Z2987,(R Z7089 u88 88),Z2987,Z2987⟩⟩,⟨⟨Z478,(R Z5129 u102 102),Z478,Z478⟩,⟨Z1294,(R Z5812 u102 102),Z1294,Z1294⟩,⟨Z2350,Z6560,Z2350,Z2350⟩,⟨(R u127 Z3165 127),Z7217,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,(R (R Z5262 u32 32) u96 96),Z715,Z715⟩,⟨Z1495,Z6060,Z1495,Z1495⟩,⟨(R u113 Z2531 113),Z6757,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7434,Z3357,Z3357⟩⟩,⟨⟨Z960,(R Z5385 u102 102),Z960,Z960⟩,⟨(R u36 Z1831 36),Z6210,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6910,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3697,Z7634,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,Z7670,(R u65 Z28 65)⟩,⟨Z982,(R Z5427 u90 90),Z982,Z982⟩,⟨Z1928,Z6266,Z1928,Z1928⟩,⟨(R u118 (R Z2805 u102 102) 118),(R Z6956 u88 88),(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨Z247,(R (R (R Z4518 u32 32) u96 96) u102 102),Z247,Z247⟩,⟨(R u118 Z1122 118),(R Z5675 u102 102),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u108 Z2173 108),Z6440,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3025 63),Z7128,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5177,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1355,Z5958,Z1355,Z1355⟩,⟨Z2378,Z6626,Z2378,Z2378⟩,⟨(R u63 Z3232 63),Z7254,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z5294,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6110,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6799 u88 88),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3496,(R Z7509 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,Z7714,(R u1 Z45 1)⟩,⟨Z1011,(R Z5476 u102 102),Z1011,Z1011⟩,⟨(R u36 Z2035 36),Z6308,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2884,Z6998,Z2884,Z2884⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z4550 u32 32) u96 96),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1181,(R (R Z5735 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u108 Z2224 108),Z6484,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3096 u44 44),Z7173,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z5206,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1394,Z5992,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6700,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),Z7332,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z886,(R Z5327 u90 90),Z886,Z886⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6142,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6838,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3559,(R Z7532 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4142,Z7751,(R u65 Z115 65)⟩,⟨Z1046,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1046,Z1046⟩,⟨Z2116,(R Z6354 u88 88),Z2116,Z2116⟩,⟨(R u113 Z2947 113),Z7052,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z5090,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1277,(R Z5797 u102 102),Z1277,Z1277⟩,⟨Z2319,Z6532,Z2319,Z2319⟩,⟨Z3124,Z7199,Z3124,Z3124⟩⟩,⟨⟨Z689,(R Z5234 u90 90),Z689,Z689⟩,⟨Z1470,Z6032,Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z6742,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),Z7382,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z934,(R (R (R Z5364 u32 32) u96 96) u102 102),Z934,Z934⟩,⟨Z1783,Z6186,Z1783,Z1783⟩,⟨Z2686,Z6878,Z2686,Z2686⟩,⟨Z3654,Z7571,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4269 u32 32) u96 96),Z7822,(R u72 Z179 72)⟩,⟨Z1081,(R Z5581 u90 90),Z1081,Z1081⟩,⟨Z2145,Z6404,Z2145,Z2145⟩,⟨Z2992,Z7096,Z2992,Z2992⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z5142 u32 32) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1298,(R Z5823 u103 103),Z1298,Z1298⟩,⟨Z2354,Z6572,Z2354,Z2354⟩,⟨Z3196,Z7226,Z3196,Z3196⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5266 u32 32) u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1500,Z6068,Z1500,Z1500⟩,⟨(R u113 Z2535 113),(R Z6765 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,Z7443,Z3378,Z3378⟩⟩,⟨⟨Z965,(R Z5393 u103 103),Z965,Z965⟩,⟨(R (R u36 Z1843 36) u44 44),Z6222,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2739 113),Z6928,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3716,Z7642,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3738,Z7648,(R u1 Z15 1)⟩,⟨Z971,Z5404,Z971,Z971⟩,⟨Z1880,(R Z6238 u88 88),Z1880,Z1880⟩,⟨(R u118 Z2783 118),Z6936,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u1 Z201 1),Z4302,Z7841,(R u1 Z201 1)⟩,⟨Z1090,(R (R Z5604 u32 32) u96 96),Z1090,Z1090⟩,⟨Z2156,Z6414,Z2156,Z2156⟩,⟨Z3005,Z7106,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5147 u32 32) u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1303,Z5843,Z1303,Z1303⟩,⟨Z2359,Z6586,Z2359,Z2359⟩,⟨(R u118 Z3208 118),Z7235,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5280 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1510,Z6080,Z1510,Z1510⟩,⟨Z2541,Z6776,Z2541,Z2541⟩,⟨Z3420,Z7454,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,Z7688,(R u65 Z34 65)⟩,⟨Z987,Z5447,Z987,Z987⟩,⟨Z1937,Z6280,Z1937,Z1937⟩,⟨(R u127 Z2834 127),Z6974,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z272,(R (R Z4528 u32 32) u96 96),Z272,Z272⟩,⟨Z1136,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1136,Z1136⟩,⟨(R u108 Z2178 108),Z6454,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3051 127),Z7136,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z594 76),Z5186,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1371,Z5968,Z1371,Z1371⟩,⟨Z2387,Z6650,Z2387,Z2387⟩,⟨(R u63 Z3247 63),Z7269,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5301,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6120,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),Z6818,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3517,(R Z7518 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,Z7729,(R u65 Z66 65)⟩,⟨(R Z1019 u88 88),(R Z5517 u90 90),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2044,Z6318,Z2044,Z2044⟩,⟨(R u118 Z2897 118),Z7021,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u72 Z383 72),(R Z5059 u90 90),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1203 u8 8) u32 32),(R (R Z5741 u32 32) u96 96),(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨(R u108 Z2274 108),Z6498,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3107 108),Z7180,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z647 79),Z5221,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1418 u12 12),Z6002,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6716,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),Z7349,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z903,(R Z5334 u90 90),Z903,Z903⟩,⟨(R u36 Z1724 36),Z6156,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2655 36),Z6844,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3578,(R Z7543 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4198 u90 90),Z7763,(R u65 Z128 65)⟩,⟨Z1058,(R (R Z5554 u90 90) u102 102),Z1058,Z1058⟩,⟨Z2128,(R Z6366 u88 88),Z2128,Z2128⟩,⟨(R u113 Z2958 113),Z7081,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1286 u90 90),(R Z5802 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2342,Z6542,Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R Z7205 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,Z5245,Z702,Z702⟩,⟨Z1482,Z6042,Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6749,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R Z7404 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z941,(R (R Z5369 u32 32) u96 96),Z941,Z941⟩,⟨(R u36 Z1819 36),Z6196,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2696 u100 100),Z6901,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3670,Z7587,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7657,(R u65 Z21 65)⟩,⟨Z975,Z5412,Z975,Z975⟩,⟨Z1896,Z6248,Z1896,Z1896⟩,⟨(R u118 Z2794 118),(R Z6947 u88 88),(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u118 Z1109 118),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u108 Z2165 108),Z6422,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3014 u90 90),Z7112,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),(R Z5160 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1307,Z5855,Z1307,Z1307⟩,⟨Z2363,Z6598,Z2363,Z2363⟩,⟨(R u118 Z3217 118),Z7240,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5284 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1520,Z6092,Z1520,Z1520⟩,⟨(R u49 Z2549 49),Z6784,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z7490 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,Z7693,(R u1 Z38 1)⟩,⟨Z998,(R (R Z5458 u32 32) u96 96),Z998,Z998⟩,⟨(R Z1948 u54 54),Z6292,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u127 Z2850 127),Z6982,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4536 u32 32) u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1167,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1167,Z1167⟩,⟨Z2182,Z6464,Z2182,Z2182⟩,⟨(R u127 Z3062 127),Z7157,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5197 u32 32) u96 96),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1382,(R Z5976 u88 88),Z1382,Z1382⟩,⟨(R Z2396 u102 102),Z6662,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3251 127),Z7291,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5307,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6128,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6826,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R Z7523 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,Z7737,(R u65 Z70 65)⟩,⟨Z1025,(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102),Z1025,Z1025⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨Z2912,Z7040,Z2912,Z2912⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5069,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1236,(R (R Z5748 u32 32) u96 96),Z1236,Z1236⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6510,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3112,(R Z7188 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5226 u90 90) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u76 Z1440 76),Z6014,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2477 u44 44),Z6727,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),Z7359,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z913,(R Z5339 u90 90),Z913,Z913⟩,⟨(R (R Z1760 u100 100) u102 102),Z6168,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u36 Z2666 36),Z6849,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3602,(R Z7551 u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4212 u32 32) u96 96),Z7779,Z141⟩,⟨Z1072,(R (R Z5563 u90 90) u103 103),Z1072,Z1072⟩,⟨Z2134,(R Z6376 u88 88),Z2134,Z2134⟩,⟨Z2978,(R Z7085 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),(R Z5109 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1291,(R Z5808 u102 102),Z1291,Z1291⟩,⟨Z2347,Z6554,Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R Z7214 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,(R (R (R Z5259 u32 32) u96 96) u102 102),Z706,Z706⟩,⟨Z1492,Z6054,Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z6753,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3335,Z7423,Z3335,Z3335⟩⟩,⟨⟨Z951,(R (R Z5382 u102 102) u103 103),Z951,Z951⟩,⟨(R u36 Z1825 36),Z6204,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2700,Z6906,Z2700,Z2700⟩,⟨Z3683,Z7604,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7666,(R u65 Z25 65)⟩,⟨Z979,(R (R (R Z5420 u32 32) u90 90) u96 96),Z979,Z979⟩,⟨(R Z1922 u102 102),Z6256,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R Z2802 u102 102) 118),(R Z6951 u88 88),(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4428 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1119,(R (R Z5659 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2170,Z6434,Z2170,Z2170⟩,⟨Z3018,Z7121,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5167 u103 103),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1314,Z5922,Z1314,Z1314⟩,⟨Z2368,Z6614,Z2368,Z2368⟩,⟨Z3222,Z7247,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z750 79),(R Z5290 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1536,Z6104,Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R Z6795 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3491,(R Z7502 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,Z7702,(R u1 Z42 1)⟩,⟨Z1005,(R (R Z5462 u32 32) u96 96),Z1005,Z1005⟩,⟨Z2030,Z6302,Z2030,Z2030⟩,⟨Z2878,Z6989,Z2878,Z2878⟩⟩,⟨⟨Z300,(R (R Z4544 u32 32) u96 96),Z300,Z300⟩,⟨(R Z1177 u88 88),(R (R (R Z5730 u32 32) u96 96) u103 103),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2214 u44 44),Z6472,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3086,Z7167,Z3086,Z3086⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5202,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1390,Z5984,Z1390,Z1390⟩,⟨(R Z2400 u102 102),Z6690,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3255 127),(R Z7316 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z864,Z5320,Z864,Z864⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6136,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6833,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,(R Z7528 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4122,Z7744,(R u1 Z91 1)⟩,⟨Z1038,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1038,Z1038⟩,⟨Z2107,Z6346,Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z7044,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,Z5083,Z406,Z406⟩,⟨Z1260,(R (R Z5791 u102 102) u103 103),Z1260,Z1260⟩,⟨Z2295,Z6522,Z2295,Z2295⟩,⟨(R u108 Z3116 108),Z7193,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z671,(R Z5230 u90 90),Z671,Z671⟩,⟨Z1456,Z6026,Z1456,Z1456⟩,⟨(R u108 Z2497 108),Z6737,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3292 127),Z7373,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z922,Z5349,Z922,Z922⟩,⟨Z1765,(R Z6178 u88 88),Z1765,Z1765⟩,⟨Z2680,Z6866,Z2680,Z2680⟩,⟨Z3637,(R Z7561 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4250,Z7799,(R u72 Z173 72)⟩,⟨Z1077,(R Z5574 u90 90),Z1077,Z1077⟩,⟨Z2142,(R Z6398 u88 88),Z2142,Z2142⟩,⟨Z2989,(R Z7091 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z5139 u32 32) u96 96) u102 102),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1295,(R Z5813 u102 102),Z1295,Z1295⟩,⟨Z2351,Z6566,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z7218,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,(R (R Z5263 u32 32) u96 96),Z716,Z716⟩,⟨Z1496,Z6062,Z1496,Z1496⟩,⟨(R u113 Z2532 113),Z6760,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,Z7435,Z3372,Z3372⟩⟩,⟨⟨Z961,(R Z5386 u102 102),Z961,Z961⟩,⟨(R u36 Z1834 36),Z6212,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6913,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3701,Z7635,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,Z7672,(R u65 Z29 65)⟩,⟨Z983,Z5431,Z983,Z983⟩,⟨Z1929,Z6268,Z1929,Z1929⟩,⟨Z2806,Z6960,Z2806,Z2806⟩⟩,⟨⟨Z257,(R (R (R Z4520 u32 32) u96 96) u102 102),Z257,Z257⟩,⟨(R Z1123 u88 88),Z5688,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2174 108),Z6446,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3037 63),Z7130,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5178,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1356,Z5960,Z1356,Z1356⟩,⟨Z2380,Z6628,Z2380,Z2380⟩,⟨(R u63 Z3233 63),Z7256,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),Z5295,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6112,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6802 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3498,(R Z7511 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,Z7715,(R u65 Z62 65)⟩,⟨Z1012,Z5489,Z1012,Z1012⟩,⟨(R u36 Z2036 36),Z6310,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u118 Z2886 118),Z7001,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z4552 u32 32) u96 96),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1183,(R (R Z5736 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2241,Z6490,Z2241,Z2241⟩,⟨(R Z3097 u44 44),(R Z7174 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5208 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1396,Z5994,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6706,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z7333,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z887,(R (R (R Z5329 u32 32) u90 90) u96 96),Z887,Z887⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6144,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6839,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,(R Z7535 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4146 u32 32) u96 96),Z7753,(R u65 Z117 65)⟩,⟨Z1048,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1048,Z1048⟩,⟨Z2119,(R Z6356 u88 88),Z2119,Z2119⟩,⟨(R u113 Z2952 113),Z7058,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5091 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1280,(R Z5798 u102 102),Z1280,Z1280⟩,⟨Z2326,Z6534,Z2326,Z2326⟩,⟨(R u63 Z3125 63),Z7201,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z690,(R (R Z5236 u32 32) u96 96),Z690,Z690⟩,⟨Z1478,Z6034,Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z6744,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u96 96),Z7387,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z935,(R (R (R Z5365 u32 32) u96 96) u103 103),Z935,Z935⟩,⟨(R (R Z1812 u100 100) u103 103),Z6188,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2688,Z6882,Z2688,Z2688⟩,⟨Z3656,Z7575,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4270 u32 32) u96 96),Z7827,(R u76 Z181 76)⟩,⟨Z1082,Z5591,Z1082,Z1082⟩,⟨Z2146,Z6406,Z2146,Z2146⟩,⟨Z2994,Z7097,Z2994,Z2994⟩⟩,⟨⟨Z484,(R (R Z5143 u32 32) u96 96),Z484,Z484⟩,⟨Z1299,(R Z5824 u103 103),Z1299,Z1299⟩,⟨Z2355,Z6574,Z2355,Z2355⟩,⟨(R Z3198 u54 54),Z7227,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5267 u32 32) u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1505,Z6070,Z1505,Z1505⟩,⟨(R u113 Z2536 113),Z6767,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,Z7444,Z3380,Z3380⟩⟩,⟨⟨Z966,(R Z5394 u103 103),Z966,Z966⟩,⟨Z1873,Z6224,Z1873,Z1873⟩,⟨(R u113 Z2743 113),Z6929,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,Z7643,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7649,(R u1 Z18 1)⟩,⟨Z972,Z5405,Z972,Z972⟩,⟨Z1885,Z6242,Z1885,Z1885⟩,⟨(R u118 Z2788 118),Z6937,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4326 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1093,(R (R Z5605 u32 32) u96 96),Z1093,Z1093⟩,⟨(R Z2162 u44 44),Z6416,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3008,Z7107,Z3008,Z3008⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z5157 u102 102) u103 103),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1304,Z5845,Z1304,Z1304⟩,⟨Z2360,Z6588,Z2360,Z2360⟩,⟨(R u118 Z3211 118),Z7237,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5281 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1517,Z6086,Z1517,Z1517⟩,⟨(R u49 Z2543 49),(R Z6779 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z7458,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z7689,Z35⟩,⟨Z988,(R (R (R Z5455 u32 32) u96 96) u102 102),Z988,Z988⟩,⟨Z1939,Z6282,Z1939,Z1939⟩,⟨(R u127 Z2837 127),Z6975,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4530 u32 32) u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1141,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1141,Z1141⟩,⟨Z2179,Z6456,Z2179,Z2179⟩,⟨(R u127 Z3056 127),Z7142,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5193,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1375,Z5970,Z1375,Z1375⟩,⟨Z2390,Z6652,Z2390,Z2390⟩,⟨(R u127 Z3248 127),Z7274,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5302,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6122,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z6819,Z2594,Z2594⟩,⟨Z3519,(R Z7519 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,Z7731,(R u65 Z67 65)⟩,⟨(R Z1021 u88 88),(R (R (R Z5521 u32 32) u90 90) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u36 Z2047 36),Z6320,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u118 Z2899 118),Z7031,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z5062 u32 32) u96 96),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1205 u8 8),(R (R Z5742 u32 32) u96 96),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6500,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u108 Z3109 108),Z7181,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5222 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u76 Z1428 76),Z6004,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2454,Z6720,Z2454,Z2454⟩,⟨(R u63 Z3265 63),Z7352,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z906,(R Z5335 u90 90),Z906,Z906⟩,⟨(R u36 Z1725 36),Z6158,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u36 Z2657 36),Z6845,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3585,(R Z7546 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4202,Z7765,(R u65 Z129 65)⟩,⟨Z1063,(R (R Z5555 u90 90) u102 102),Z1063,Z1063⟩,⟨Z2130,(R Z6368 u88 88),Z2130,Z2130⟩,⟨Z2961,(R Z7082 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5106 u90 90) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1287,(R Z5803 u102 102),Z1287,Z1287⟩,⟨Z2343,Z6544,Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R Z7208 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,Z5246,Z703,Z703⟩,⟨Z1483,(R Z6046 u88 88),Z1483,Z1483⟩,⟨(R u113 Z2525 113),(R Z6750 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z7407 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z948,(R (R Z5370 u32 32) u96 96),Z948,Z948⟩,⟨(R u36 Z1821 36),Z6198,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2697 u100 100),Z6902,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3672,Z7589,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,Z7660,(R u65 Z22 65)⟩,⟨Z976,Z5415,Z976,Z976⟩,⟨(R (R Z1918 u102 102) u103 103),Z6250,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u118 Z2797 118),(R Z6948 u88 88),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1110,(R (R (R Z5655 u32 32) u96 96) u103 103),Z1110,Z1110⟩,⟨(R u108 Z2166 108),Z6424,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3015 u90 90),Z7115,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5161 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1308,Z5856,Z1308,Z1308⟩,⟨Z2364,Z6600,Z2364,Z2364⟩,⟨(R u118 Z3218 118),Z7241,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5285 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1526 u32 32),Z6098,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2550 49),Z6786,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,(R Z7498 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,Z7694,(R u1 Z39 1)⟩,⟨Z999,(R (R Z5459 u32 32) u96 96),Z999,Z999⟩,⟨Z1978,(R Z6294 u88 88),Z1978,Z1978⟩,⟨(R Z2855 u103 103),Z6983,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4538 u32 32) u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1168,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1168,Z1168⟩,⟨Z2187,Z6466,Z2187,Z2187⟩,⟨(R u127 Z3063 127),Z7159,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5199 u102 102),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1387,Z5978,Z1387,Z1387⟩,⟨Z2397,Z6664,Z2397,Z2397⟩,⟨(R u127 Z3252 127),(R Z7308 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5312,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6130,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6829,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3545,(R Z7524 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,Z7738,(R u65 Z71 65)⟩,⟨Z1031,(R (R (R (R Z5534 u32 32) u90 90) u96 96) u103 103),Z1031,Z1031⟩,⟨Z2084,Z6334,Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z7041,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z5074 u90 90),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1247,(R (R Z5749 u32 32) u96 96),Z1247,Z1247⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6512,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u108 Z3113 108),Z7190,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5227 u90 90) u103 103),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6016,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2478,Z6728,Z2478,Z2478⟩,⟨(R u63 Z3270 63),Z7361,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5341 u32 32) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6170,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u36 Z2667 36),Z6853,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3613,(R Z7553 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4218 u102 102),Z7781,(R u36 Z151 36)⟩,⟨Z1074,(R Z5567 u90 90),Z1074,Z1074⟩,⟨Z2135,(R Z6388 u88 88),Z2135,Z2135⟩,⟨Z2981,(R Z7087 u88 88),Z2981,Z2981⟩⟩,⟨⟨Z455,(R (R Z5116 u32 32) u96 96),Z455,Z455⟩,⟨Z1292,(R Z5809 u102 102),Z1292,Z1292⟩,⟨Z2348,Z6556,Z2348,Z2348⟩,⟨(R u127 Z3163 127),Z7215,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z707,(R (R (R Z5260 u32 32) u96 96) u103 103),Z707,Z707⟩,⟨Z1493,Z6056,Z1493,Z1493⟩,⟨(R u113 Z2529 113),Z6754,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,Z7427,Z3351,Z3351⟩⟩,⟨⟨Z952,(R Z5383 u102 102),Z952,Z952⟩,⟨(R u36 Z1828 36),Z6206,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2719 49),Z6907,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3684,Z7631,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,Z7667,(R u65 Z26 65)⟩,⟨Z980,(R (R Z5422 u90 90) u102 102),Z980,Z980⟩,⟨Z1925,Z6260,Z1925,Z1925⟩,⟨(R u118 (R Z2803 u102 102) 118),(R Z6952 u88 88),(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4470 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u118 Z1120 118),(R (R Z5660 u32 32) u96 96),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2171,Z6436,Z2171,Z2171⟩,⟨(R u63 Z3019 63),Z7125,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5173,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1341,Z5954,Z1341,Z1341⟩,⟨Z2375,Z6616,Z2375,Z2375⟩,⟨(R u118 Z3223 118),Z7248,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5291 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1546,Z6106,Z1546,Z1546⟩,⟨(R u113 Z2570 113),(R Z6796 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3493,(R Z7503 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,Z7705,(R u1 Z43 1)⟩,⟨Z1006,(R (R Z5463 u32 32) u96 96),Z1006,Z1006⟩,⟨(R u36 Z2031 36),Z6304,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2880 u54 54),Z6991,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4546 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R (R (R Z5731 u32 32) u96 96) u103 103),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2217 108),Z6478,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3094 u44 44),Z7169,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5204,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1392,Z5988,Z1392,Z1392⟩,⟨Z2401,Z6692,Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R Z7317 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z875,Z5323,Z875,Z875⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6138,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6835,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,(R Z7530 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4126,Z7745,(R u1 Z92 1)⟩,⟨Z1044,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1044,Z1044⟩,⟨Z2108,Z6348,Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z7046,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z5084,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1273,(R (R Z5792 u102 102) u103 103),Z1273,Z1273⟩,⟨Z2300,Z6524,Z2300,Z2300⟩,⟨(R u108 Z3117 108),Z7195,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z684,(R Z5231 u90 90),Z684,Z684⟩,⟨Z1464,Z6028,Z1464,Z1464⟩,⟨(R Z2504 u80 80),Z6738,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3293 127),Z7374,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z925,(R (R Z5352 u32 32) u96 96),Z925,Z925⟩,⟨(R u36 Z1770 36),Z6182,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2682,Z6868,Z2682,Z2682⟩,⟨Z3639,(R Z7563 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4258 u90 90),Z7800,(R u76 Z175 76)⟩,⟨Z1078,(R Z5578 u90 90),Z1078,Z1078⟩,⟨Z2143,(R Z6400 u88 88),Z2143,Z2143⟩,⟨Z2990,(R Z7092 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z5140 u32 32) u96 96) u103 103),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1296,(R Z5814 u102 102),Z1296,Z1296⟩,⟨Z2352,Z6568,Z2352,Z2352⟩,⟨Z3175,Z7220,Z3175,Z3175⟩⟩,⟨⟨Z717,(R (R Z5264 u32 32) u96 96),Z717,Z717⟩,⟨Z1497,Z6064,Z1497,Z1497⟩,⟨(R u113 Z2533 113),Z6761,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3373,Z7437,Z3373,Z3373⟩⟩,⟨⟨Z963,(R Z5387 u102 102),Z963,Z963⟩,⟨(R u36 Z1837 36),Z6218,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6914,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3706,Z7636,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,Z7675,(R u65 Z30 65)⟩,⟨Z984,(R (R Z5432 u32 32) u96 96),Z984,Z984⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,⟨(R u63 Z2814 63),Z6967,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z267,(R (R (R Z4522 u32 32) u96 96) u103 103),Z267,Z267⟩,⟨Z1129,(R (R (R (R Z5717 u32 32) u96 96) u102 102) u103 103),Z1129,Z1129⟩,⟨(R u108 Z2175 108),Z6448,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3045 127),Z7131,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5179,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1364,Z5962,Z1364,Z1364⟩,⟨Z2381,Z6632,Z2381,Z2381⟩,⟨(R u63 Z3237 63),Z7258,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z755 79),Z5296,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1550 u96 96),(R Z6114 u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6803 u88 88),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3500,(R Z7512 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,Z7719,(R u65 Z63 65)⟩,⟨Z1016,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1016,Z1016⟩,⟨Z2038,Z6312,Z2038,Z2038⟩,⟨(R u118 Z2888 118),Z7006,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4625 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1186,(R (R Z5737 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u108 Z2269 108),Z6492,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3101,Z7176,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5211 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1398,Z5996,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6708,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z7334,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z888,(R (R Z5331 u90 90) u102 102),Z888,Z888⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6146,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6840,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3564,(R Z7536 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4148 u32 32) u96 96),Z7755,(R u65 Z118 65)⟩,⟨Z1051,(R (R (R Z5551 u90 90) u102 102) u103 103),Z1051,Z1051⟩,⟨Z2121,(R Z6358 u88 88),Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z7062,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5093 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1282 u90 90),(R Z5799 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2327,Z6536,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R Z7202 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z691,(R Z5238 u102 102),Z691,Z691⟩,⟨Z1479,Z6036,Z1479,Z1479⟩,⟨(R u49 Z2514 49),Z6745,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7399 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z938,(R (R Z5366 u32 32) u96 96),Z938,Z938⟩,⟨(R (R Z1813 u100 100) u103 103),Z6190,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2691,Z6884,Z2691,Z2691⟩,⟨Z3658,Z7577,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R (R Z4271 u32 32) u96 96),Z7829,(R u76 (R u72 Z184 72) 76)⟩,⟨Z1084,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1084,Z1084⟩,⟨Z2153,Z6408,Z2153,Z2153⟩,⟨Z2997,Z7098,Z2997,Z2997⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z5144 u32 32) u96 96),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1300,(R Z5830 u103 103),Z1300,Z1300⟩,⟨Z2356,Z6576,Z2356,Z2356⟩,⟨Z3200,Z7228,Z3200,Z3200⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5277 u102 102) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1506,Z6072,Z1506,Z1506⟩,⟨(R u113 Z2537 113),Z6768,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,Z7445,Z3412,Z3412⟩⟩,⟨⟨Z967,Z5398,Z967,Z967⟩,⟨Z1874,Z6230,Z1874,Z1874⟩,⟨(R u113 Z2744 113),(R Z6932 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3722,Z7644,Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33199 ok33199)
