import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s37690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056431) (lf 8707709969688055742500) (lf 57349)) (node (lf 121508719730837) (lf 100065759117336) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630279) (lf 105013293342740) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1062972122370768988) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325703) (lf 3440927) (lf 7674692309255023198258) (lf 92919001325703)) (node (lf 10847144907794660253702) (lf 7896161312436369653788) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 131405532717255) (lf 945860934504169484) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846266603) (lf 8707664918298619166728) (lf 16846266603) (lf 16846266603))) (node (node (lf 5435957261) (lf 3195219) (lf 8707773037675025088580) (lf 5435957261)) (node (lf 7583834159) (lf 113262583201856) (lf 7583834159) (lf 7583834159)) (node (lf 64327672045589) (lf 1062972118612672548) (lf 64327672045589) (lf 64327672045589)) (node (lf 1990771) (lf 6936777489418304241676) (lf 1990771) (lf 1990771))) (node (node (lf 5838659603) (lf 8855193839290336739344) (lf 5838659603) (lf 5838659603)) (node (lf 1581209) (lf 8265069188806141919290) (lf 1581209) (lf 1581209)) (node (lf 53332555816989) (lf 1004423675799896124) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621122665) (lf 8117369114535909539860) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1409359877) (lf 8657969249) (lf 8707800041680603316260) (lf 1409359877)) (node (lf 1269903) (lf 7896134288639582126104) (lf 1269903) (lf 1269903)) (node (lf 7181295691) (lf 738665112055087112) (lf 7181295691) (lf 7181295691)) (node (lf 15369543845) (lf 7748263089678137262088) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3244331) (lf 8560181060790966075442) (lf 2885804043)) (node (lf 2751782921) (lf 136350717116456) (lf 2751782921) (lf 2751782921)) (node (lf 132506252353743) (lf 801722101760671764) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091621) (lf 9002893888271801679880) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 3514795) (lf 8707773038774536716358) (lf 1204243)) (node (lf 12282388627) (lf 119860592590926) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 1004418176765280294) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846315731) (lf 8560172032700990390284) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677893641) (lf 8855220860888101011472) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 9150593972437638709312) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218709) (lf 990899682979577924) (lf 139103322218709) (lf 139103322218709)) (node (lf 8255135803) (lf 8560172037099036901396) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 7453331373773036159014) (lf 11074183301)) (node (lf 4362346513) (lf 9298140881439586730008) (lf 4362346513) (lf 4362346513)) (node (lf 5436432397) (lf 1004418174752014344) (lf 5436432397) (lf 5436432397)) (node (lf 15503777959) (lf 8559955857719852957704) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 3522871) (lf 8560280139982768406578) (lf 9887580933094851559428)) (node (lf 15637749897) (lf 8265069178910537269288) (lf 15637749897) (lf 15637749897)) (node (lf 12470512453668838203410) (lf 990896931314827284) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16175194319) (lf 8707854069482969071624) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 3309933) (lf 9003074071839315427408) (lf 12013756563)) (node (lf 1351829) (lf 138553498501216) (lf 1351829) (lf 1351829)) (node (lf 5839167513) (lf 1004423674591936554) (lf 5839167513) (lf 5839167513)) (node (lf 16980549875) (lf 8707908114877520871436) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537361547) (lf 7084252369413516525592) (lf 10537361547) (lf 10537361547)) (node (lf 12953559227) (lf 136354072559706) (lf 12953559227) (lf 12953559227)) (node (lf 1827031) (lf 1004423676470984774) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 8560235087493820203028) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 7231925411090868355114) (lf 11208351879)) (node (lf 1315106069458231300) (lf 6862972507520915324956) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7315628045) (lf 1004392886252634124) (lf 7315628045) (lf 7315628045)) (node (lf 132506789388457) (lf 8560036922513145774088) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956875) (lf 3293509) (lf 8560199080687033729084) (lf 9731956875)) (node (lf 25841409253391) (lf 136351119769646) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433491) (lf 891817740586237988) (lf 7852433491) (lf 7852433491)) (node (lf 8657969257) (lf 9002677717688710758412) (lf 8657969257) (lf 8657969257))) (node (node (lf 117108525670547) (lf 3539325) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282290327) (lf 9298113871936450363438) (lf 12282290327) (lf 12282290327)) (node (lf 104576584825608357357961242) (lf 1004418177570586674) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798679) (lf 6936741465019331723284) (lf 7986798679) (lf 7986798679))) (node (node (lf 51131384569877) (lf 100065759117336) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 8265123246295321624660) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 1004418179583852624) (lf 942181) (lf 942181)) (node (lf 139104664395965) (lf 7674611236765148987428) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 155655) (lf 2023647) (lf 8560172045895129923620) (lf 155655)) (node (lf 8117414157133615939732) (lf 7896071238244798824472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1468220762757849094) (lf 107764958093380) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7852564549) (lf 1062977070374420584) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001391241) (lf 3195173) (lf 8707709977384637136946) (lf 92919001391241)) (node (lf 127005338443943) (lf 9298239962830412316700) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125297806) (lf 1044940126306500620) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 7674692286165279014920) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059469) (lf 3277145) (lf 8707800059272789360708) (lf 114908697059469)) (node (lf 7583637521) (lf 123158187999296) (lf 7583637521) (lf 7583637521)) (node (lf 121510330785941) (lf 860285396503117862) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852679219) (lf 8117369110137863028748) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 105562780467216) (lf 10268893319) (lf 10268893319)) (node (lf 2039961) (lf 9298239979323086733370) (lf 2039961) (lf 2039961)) (node (lf 6510321749) (lf 1062952873400983612) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554793) (lf 7231970434992514236436) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2483134469) (lf 17249050865) (lf 8707809048879858073636) (lf 2483134469)) (node (lf 1564823) (lf 9298086838244058185752) (lf 1564823) (lf 1564823)) (node (lf 50033081278475) (lf 860280996443275272) (lf 50033081278475) (lf 50033081278475)) (node (lf 7047274535) (lf 9002641686692668473352) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3359023) (lf 8117477217419641045042) (lf 10403029131)) (node (lf 7046766629) (lf 7822203205952626606120) (lf 7046766629) (lf 7046766629)) (node (lf 131956429430990) (lf 860290892853379092) (lf 131956429430990) (lf 131956429430990)) (node (lf 138554573168874) (lf 7674755336560062316552) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5570207763) (lf 3260771) (lf 8560226109981379395658) (lf 5570207763)) (node (lf 1089973376620322962) (lf 123159530176596) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5839052823) (lf 1044957720237375526) (lf 5839052823) (lf 5839052823)) (node (lf 2007157) (lf 8117477196528920117260) (lf 2007157) (lf 2007157))) (node (node (lf 10268893321) (lf 117657408552976) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029098) (lf 136353267253326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520916) (lf 1044942872669577284) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598971) (lf 8707754996888236507156) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1105927) (lf 3285391) (lf 8560172046994641551398) (lf 1105927)) (node (lf 10805813393) (lf 9150666008041444212760) (lf 10805813393) (lf 10805813393)) (node (lf 7315628107) (lf 1044940126038065160) (lf 7315628107) (lf 7315628107)) (node (lf 62129454243881) (lf 6272631650169745866760) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 702640716170477700) (lf 3522875) (lf 9003056040948131495986) (lf 702640716170477700)) (node (lf 1342104577880973322) (lf 8265105207707556298792) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 118211795902611) (lf 1062954525352886292) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911055) (lf 9003074032256896827400) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 3178869) (lf 8707908158857985982556) (lf 1220629)) (node (lf 16443220133) (lf 7822257252446690033710) (lf 16443220133) (lf 16443220133)) (node (lf 8120967253) (lf 846774590708875314) (lf 8120967253) (lf 8120967253)) (node (lf 16980582645) (lf 6567779561946705330196) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698111123) (lf 8264843990133075312664) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 138553498501216) (lf 16980091067) (lf 16980091067)) (node (lf 8657838173) (lf 1062972120894373958) (lf 8657838173) (lf 8657838173)) (node (lf 139105067245805) (lf 8707908119275567382548) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13356032135) (lf 3522833) (lf 7453367404769078444074) (lf 13356032135)) (node (lf 15369314469) (lf 9297996768450533867548) (lf 15369314469) (lf 15369314469)) (node (lf 1695823) (lf 1004396184787566604) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 7305676339897124077576) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222795) (lf 3260743) (lf 8560226102284798001212) (lf 11745222795)) (node (lf 131403384971431) (lf 116560447045686) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 936853736860024868) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107217) (lf 7453223273088327909388) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 1044957721042681906) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130775) (lf 7674611227969055965204) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 113259898847256) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 9298239993616737894484) (lf 1581121) (lf 1581121)) (node (lf 1594336947366314084) (lf 1062972121565462608) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 9445872513900345000124) (lf 7305712384087305895972) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1138821) (lf 9445859000902036996286) (lf 8707755005684329529380) (lf 1138821)) (node (lf 221199) (lf 113259898847256) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 860264503768612872) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 1099008066416705644) (lf 16443580645) (lf 16443580645))) (node (node (lf 756688309476966532) (lf 3326245) (lf 7674728338052042227762) (lf 756688309476966532)) (node (lf 1035927981531660455) (lf 105564391079976) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 6510223439) (lf 1098983321835044876) (lf 6510223439) (lf 6510223439)) (node (lf 9224444023324234301610) (lf 8707709954294892953608) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114909770817677) (lf 3490139) (lf 9002956971651933814852) (lf 114909770817677)) (node (lf 1466419) (lf 1687630) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1004410480183771174) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255332403) (lf 7231970430594467725324) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642899) (lf 117657408552976) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 123158187999296) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 891820491177246788) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114409) (lf 8117414150532183326740) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4630814725) (lf 17249018081) (lf 9003056033251550101540) (lf 4630814725)) (node (lf 8191210140627507527822) (lf 9150539907251877609496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128657491869899) (lf 1004406080123928584) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040927463) (lf 6567707497755597504520) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3195187) (lf 8117504239017405317170) (lf 13624270987)) (node (lf 92919941079177) (lf 105564391079976) (lf 92919941079177) (lf 92919941079177)) (node (lf 131956429430928) (lf 891817739512496148) (lf 131956429430928) (lf 131956429430928)) (node (lf 7584211051) (lf 8117504215927661133832) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570453523) (lf 3211625) (lf 8707854105766852788298) (lf 5570453523)) (node (lf 2007219) (lf 123159664394326) (lf 2007219) (lf 2007219)) (node (lf 135804116066455) (lf 1099000915765919782) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936103172250681444) (lf 8117504218126684389388) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10805780617) (lf 7896161305839299887120) (lf 10805780617) (lf 10805780617)) (node (lf 1548349) (lf 131955623329876) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 1098986074036666436) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846250171) (lf 8707773011286746021908) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764852231) (lf 3424519) (lf 8707773021182350671910) (lf 4764852231)) (node (lf 12953329817) (lf 95667980976156) (lf 12953329817) (lf 12953329817)) (node (lf 7315529797) (lf 1062972116733624328) (lf 7315529797) (lf 7315529797)) (node (lf 13282160193960349040680) (lf 7305649318299359805448) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 85771571798148) (lf 3375425) (lf 7674728343549600366652) (lf 85771571798148)) (node (lf 102816082649227) (lf 105564793733166) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970954121427) (lf 860278799299035172) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1974385) (lf 6936642381429482881036) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046451145187346) (lf 3342709) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1499191) (lf 9298023799943902789678) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272724) (lf 882810542271004722) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139104664461525) (lf 8560027921910960783380) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8043618171440365453450) (lf 6862945483724127797272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 8265105228598277226574) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709890896033) (lf 1004418179181199434) (lf 123709890896033) (lf 123709890896033)) (node (lf 139105067049149) (lf 7231871364596804927524) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 79790579942186610048679940) (lf 3227925) (lf 8560181056392919564330) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 9298023790048298139676) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435743043599) (lf 1004406080392364044) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621449384) (lf 9002776794681489833992) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13892968591) (lf 3375437) (lf 9003002003250161090620) (lf 13892968591)) (node (lf 1071961176664260774) (lf 105565599039546) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820741) (lf 1004423674189283364) (lf 6241820741) (lf 6241820741)) (node (lf 141303419347153) (lf 9002749775282748817420) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10537312389) (lf 83572547584016) (lf 10537312389) (lf 10537312389)) (node (lf 2039991) (lf 136351656640566) (lf 2039991) (lf 2039991)) (node (lf 138003407855819) (lf 1098983324385181746) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781975) (lf 8707628896098669903892) (lf 16577781975) (lf 16577781975))) (node (node (lf 121508719730843) (lf 123155503644696) (lf 121508719730843) (lf 121508719730843)) (node (lf 1613893) (lf 8855446079352376918102) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1044957723190165586) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 8117369123332002562084) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1204363) (lf 8658067521) (lf 8707773020082839044132) (lf 1204363)) (node (lf 1319055) (lf 123155503644696) (lf 1319055) (lf 1319055)) (node (lf 126458200121478) (lf 666607518017028104) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906676933) (lf 6567671468958578475016) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3309863) (lf 8707746006181656166450) (lf 1006739467)) (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 860278798225293332) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389501035) (lf 7748515291257270468616) (lf 8389501035) (lf 8389501035))) (node (node (lf 936828446616682632) (lf 3408225) (lf 8707908145663846449220) (lf 936828446616682632)) (node (lf 1378164162030911539) (lf 1835104) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 1098999269653364932) (lf 1004413778718703654) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 7453367388276404027404) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026202252887867526) (lf 136349106503696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 9150539929242110165056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977949) (lf 936856487451033668) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615723) (lf 7453367392674450538516) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13221568645) (lf 17248821441) (lf 8707664934791293583398) (lf 13221568645)) (node (lf 6509830173) (lf 8855401009271242670104) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212746) (lf 1004411577682149384) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040911047) (lf 7453151213295266594824) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3326259) (lf 8117513246216660074546) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 117659019165736) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618214931) (lf 936853735786283028) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449927727) (lf 8560235080896750436360) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 3342697) (lf 8560235120479169036368) (lf 12013707411)) (node (lf 16443138197) (lf 131956025983066) (lf 16443138197) (lf 16443138197)) (node (lf 1108007568553853078) (lf 891817740988891178) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13724936103172250566740) (lf 8560235083095773691916) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6107144219) (lf 9150593946049359642640) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 131955757547606) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 1004417079401119814) (lf 778331) (lf 778331)) (node (lf 68727732084845) (lf 8560226080294565445652) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9597689991) (lf 3260681) (lf 8560235097389424853030) (lf 9597689991)) (node (lf 15101075617) (lf 123155772080156) (lf 15101075617) (lf 15101075617)) (node (lf 7315529741) (lf 1099000913752653832) (lf 7315529741) (lf 7315529741)) (node (lf 136905372803303) (lf 8560027915313891016712) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301723147) (lf 3547567) (lf 9002893916859104002108) (lf 5301723147)) (node (lf 128655344099466) (lf 117659421818926) (lf 128655344099466) (lf 128655344099466)) (node (lf 1089990970954113170) (lf 1004400584444756004) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 62129722695761) (lf 7748299120674179547148) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512784544503578646) (lf 119858445107246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398278219) (lf 909832140035276850) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298276040563618513108) (lf 8560036929110215540756) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 18143888187405) (lf 7895963151853741735960) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 9298276019115222040654) (lf 532543) (lf 532543)) (node (lf 9445746397716005126304) (lf 1062960575552520266) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224653501) (lf 8560036937906308562980) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740061028098951421958) (lf 3490077) (lf 8707908131370195288106) (lf 9740061028098951421958)) (node (lf 56628003266567) (lf 123155772080156) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405666967755) (lf 1004411577950584844) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742763) (lf 7674647250169005228040) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973577) (lf 3457359) (lf 8707755023276515573828) (lf 1140973577)) (node (lf 4362461225) (lf 131953878499386) (lf 4362461225) (lf 4362461225)) (node (lf 5704818709) (lf 1044957720103157796) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367919587536) (lf 8560036924712169029644) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7822122132367603810436) (lf 92368640737296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282306713) (lf 116560715481146) (lf 12282306713) (lf 12282306713)) (node (lf 9224371956382669815962) (lf 891817742196850748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 7305712375291212873748) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 95667712540696) (lf 121506840682637) (lf 121506840682637)) (node (lf 14228693124) (lf 9298167939321234718810) (lf 14228693124) (lf 14228693124)) (node (lf 1876069) (lf 1099000918718709842) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 7231970443788607258660) (lf 2105583) (lf 2105583)))))) (node (node (node (node (node (lf 90117) (lf 2056415) (lf 9002857874867945439268) (lf 90117)) (node (lf 121508719730829) (lf 7084387477402337886232) (lf 121508719730829) (lf 121508719730829)) (node (lf 47834057990151) (lf 122606687084582) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 1098999268176199772) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432581) (lf 3490079) (lf 7748479285549995622450) (lf 84122371432581)) (node (lf 10847144912192706764806) (lf 8043744272225569259548) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 113813078204559) (lf 1004418175020449804) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726091) (lf 9002812823478508863496) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435957257) (lf 3277139) (lf 9002920942854914785348) (lf 5435957257)) (node (lf 7583686673) (lf 116561118134336) (lf 7583686673) (lf 7583686673)) (node (lf 64327135043605) (lf 1098983323445657636) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 7231925394598193938444) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838659591) (lf 95667175669776) (lf 5838659591) (lf 5838659591)) (node (lf 2040001) (lf 9298113878533520130106) (lf 2040001) (lf 2040001)) (node (lf 8389369947) (lf 1044957721713770556) (lf 8389369947) (lf 8389369947)) (node (lf 8658034805) (lf 8560090972305744085012) (lf 8658034805) (lf 8658034805)))) (node (node (node (lf 2483101701) (lf 8657969217) (lf 9002947946860493013028) (lf 2483101701)) (node (lf 1564827) (lf 8265069170114444247064) (lf 1564827) (lf 1564827)) (node (lf 7181393995) (lf 1004392885984198664) (lf 7181393995) (lf 7181393995)) (node (lf 9003074085041038983332) (lf 8117197971152999383048) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885902347) (lf 3260715) (lf 9002902918560800620594) (lf 2885902347)) (node (lf 7046766631) (lf 138549740404776) (lf 7046766631) (lf 7046766631)) (node (lf 123709085573265) (lf 860285395295158292) (lf 123709085573265) (lf 123709085573265)) (node (lf 1135039063399416036) (lf 8560181037701221892104) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1543675923) (lf 3162467) (lf 8707800060372300988486) (lf 1543675923)) (node (lf 16308953267) (lf 123159127523406) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 990896932522786854) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 8707745985290935238668) (lf 16846315699) (lf 16846315699))) (node (node (lf 2214797321) (lf 8855301925681393827856) (lf 2214797321) (lf 2214797321)) (node (lf 138001260109995) (lf 9298276011418640646208) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890928797) (lf 1004423676336767044) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599027) (lf 8707745989688981749780) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 7674692302657953431590) (lf 13221666949)) (node (lf 6509830161) (lf 8855446045267516456984) (lf 6509830161) (lf 6509830161)) (node (lf 6241738821) (lf 990896930509520904) (lf 6241738821) (lf 6241738821)) (node (lf 9076870068535266164902) (lf 8707529810309797806088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 3359035) (lf 8707854092572713254962) (lf 86321394720907)) (node (lf 1044928033423917192) (lf 7896161319033439420456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12470512453668972421138) (lf 1004423673115541524) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16175194287) (lf 9003001974662858768392) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 3285391) (lf 8560280157574954451026) (lf 14161240211)) (node (lf 2007205) (lf 136355548954736) (lf 2007205) (lf 2007205)) (node (lf 8120967255) (lf 1062972119015325738) (lf 8120967255) (lf 8120967255)) (node (lf 16443662549) (lf 9003056020057410568204) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550643867) (lf 7822122132363240767512) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 138553095848026) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 1044943978019749958) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 9002956945263654748180) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355835527) (lf 3260685) (lf 8707664936990316838954) (lf 13355835527)) (node (lf 1315106069458231300) (lf 9297942725255005323292) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 12249052440094292082700) (lf 860278797688422412) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 136904835899561) (lf 8707610875103090622472) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731956871) (lf 3342661) (lf 8707773033276978577468) (lf 9731956871)) (node (lf 61026049810471) (lf 138550143057966) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704933397) (lf 1004411579561197604) (lf 5704933397) (lf 5704933397)) (node (lf 7584161873) (lf 6125057699778824273932) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295408787) (lf 3359103) (lf 14295408787) (lf 14295408787)) (node (lf 16577388711) (lf 8265105211006091182126) (lf 16577388711) (lf 16577388711)) (node (lf 104576584825608357357895706) (lf 990896933328093234) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 7231889370199221420052) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569869) (lf 102264782405656) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 9150566961834990714964) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 1004423677142073424) (lf 876647) (lf 876647)) (node (lf 139104127525053) (lf 8560054952304818077732) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 155659) (lf 2023615) (lf 8707745998485074772004) (lf 155659)) (node (lf 8117414157133615939724) (lf 8265006119719660945432) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468229558850871302) (lf 108864469721158) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7852564517) (lf 1099005865245966440) (lf 7852564517) (lf 7852564517))) (node (node (lf 6198790635083801870468) (lf 3227941) (lf 9002857882564526833714) (lf 6198790635083801870468)) (node (lf 100616656707719) (lf 95668786282536) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125265038) (lf 1044957718492545036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250187) (lf 7748479262460251439112) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059465) (lf 3359067) (lf 9002947964452679057476) (lf 114908697059465)) (node (lf 7583834129) (lf 131954281152576) (lf 7583834129) (lf 7583834129)) (node (lf 134704470319301) (lf 1004400584578973734) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896979) (lf 8560090967907697573900) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282175639) (lf 1179664) (lf 12282175639) (lf 12282175639)) (node (lf 12953395353) (lf 113262583201856) (lf 12953395353) (lf 12953395353)) (node (lf 8389402717) (lf 1062972120223285308) (lf 8389402717) (lf 8389402717)) (node (lf 16712130805) (lf 7305757411287486660628) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 4630618117) (lf 17249050849) (lf 8560280132286187012132) (lf 4630618117)) (node (lf 1826967) (lf 7896161310237346398232) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694858) (lf 860285394489851912) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449927751) (lf 6051198663690790535176) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3211569) (lf 8560199075189475590194) (lf 11476770955)) (node (lf 57727112224777) (lf 8855220874082240544808) (lf 57727112224777) (lf 57727112224777)) (node (lf 123159329751184) (lf 1004406080929234964) (lf 123159329751184) (lf 123159329751184)) (node (lf 138554371817700) (lf 8560199052099731406856) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3422740499) (lf 3309923) (lf 8707800062571324244042) (lf 3422740499)) (node (lf 1548467) (lf 131955623329876) (lf 1548467) (lf 1548467)) (node (lf 135804116164807) (lf 1062954526560845862) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867123) (lf 8560199054298754662412) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88520954912905) (lf 123154966773776) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150620029082) (lf 117661971955796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329564) (lf 1044957722250641476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846315739) (lf 9002902902068126203924) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2617319431) (lf 3293443) (lf 8707745999584586399782) (lf 2617319431)) (node (lf 12953329821) (lf 92369446043676) (lf 12953329821) (lf 12953329821)) (node (lf 6241738765) (lf 1044909887320743944) (lf 6241738765) (lf 6241738765)) (node (lf 66528037642281) (lf 6567779555349635563528) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79174300680324) (lf 3178813) (lf 9003074055346641010738) (lf 79174300680324)) (node (lf 1342130966965370923) (lf 9150548923247225389096) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 133605361361107) (lf 1062972117538930708) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911023) (lf 6051198665889813790732) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 3195253) (lf 9003056064037875679324) (lf 46731190542357)) (node (lf 16443220117) (lf 9297996778346138517550) (lf 16443220117) (lf 16443220117)) (node (lf 6510256153) (lf 846774592856358962) (lf 6510256153) (lf 6510256153)) (node (lf 136905641205973) (lf 7231862348601457147924) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627467) (lf 9297861658262689251352) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 136355548954736) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321697) (lf 1098987173548294214) (lf 6510321697) (lf 6510321697)) (node (lf 139105067245789) (lf 9003056024455457079316) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 7305658333200028598407) (lf 3391763) (lf 7674728333653995716650) (lf 7305658333200028598407)) (node (lf 15369281669) (lf 105563585773596) (lf 15369281669) (lf 15369281669)) (node (lf 44535523139655) (lf 860285394758287372) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080992019110461608) (lf 7453250292487068925960) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13892706443) (lf 3293511) (lf 8707800054874742849596) (lf 13892706443)) (node (lf 131403384971407) (lf 123157516910646) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 945860936114782244) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192074449) (lf 8117306059743079727116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268876933) (lf 3473791) (lf 10268876933) (lf 10268876933)) (node (lf 1581239) (lf 9298023804341949300790) (lf 1581239) (lf 1581239)) (node (lf 121510733439131) (lf 1062954527366152242) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130743) (lf 7748398204264028389396) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230805) (lf 116558433779736) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601568) (lf 8265123247394833252438) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892581) (lf 1099000918584492112) (lf 1892581) (lf 1892581)) (node (lf 9445872513899808129212) (lf 7453286336677250744356) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204357) (lf 8658067577) (lf 7674755351953225105444) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 116558433779736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 126458200178887) (lf 1004379691844468744) (lf 126458200178887) (lf 126458200178887)) (node (lf 15638241477) (lf 5460866824533992112136) (lf 15638241477) (lf 15638241477))) (node (node (lf 756688309946753158) (lf 3162407) (lf 7748515314347014651954) (lf 756688309946753158)) (node (lf 1035923583082487942) (lf 1376296) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7583965263) (lf 1099000914021089292) (lf 7583965263) (lf 7583965263)) (node (lf 1941613) (lf 9002857859474782650376) (lf 1941613) (lf 1941613))) (node (node (lf 114909770817673) (lf 3539291) (lf 8560280149878373056580) (lf 114909770817673)) (node (lf 32439284424723) (lf 1736788) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510330671253) (lf 891817740720455718) (lf 121510330671253) (lf 121510330671253)) (node (lf 7718199347) (lf 7674692288364302270476) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159239) (lf 119856431841296) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 136352327729216) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 1004411581708681284) (lf 8389369885) (lf 8389369885)) (node (lf 17249018089) (lf 8560136008302017871892) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 9463472261) (lf 17249018049) (lf 9003074047650059616292) (lf 9463472261)) (node (lf 2214830105) (lf 9298113859841822457880) (lf 2214830105) (lf 2214830105)) (node (lf 119860593516682) (lf 882810539452432392) (lf 119860593516682) (lf 119860593516682)) (node (lf 16577798375) (lf 6936642379230459625480) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3227955) (lf 8560226096787239862322) (lf 11476885643)) (node (lf 128104447402149) (lf 8855301938875533361192) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728595) (lf 1004411578487455764) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 8560226073697495678984) (lf 7584211023) (lf 7584211023))) (node (node (lf 82814444134824463330082835) (lf 3228009) (lf 8707908148962381332554) (lf 82814444134824463330082835)) (node (lf 12685041829) (lf 131955757547606) (lf 12685041829) (lf 12685041829)) (node (lf 1108007568553951430) (lf 860285396771553322) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13724936103172250681428) (lf 8560226075896518934540) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 720660063086346376) (lf 8265105194513416765456) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026781) (lf 136353669906516) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232471708) (lf 1099000917779185732) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16846119099) (lf 9002920916466635718676) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764917767) (lf 3457287) (lf 8560226090190170095654) (lf 4764917767)) (node (lf 15100813465) (lf 102265050841116) (lf 15100813465) (lf 15100813465)) (node (lf 5436383245) (lf 1098953083654234120) (lf 5436383245) (lf 5436383245)) (node (lf 13282196222757368004648) (lf 7453223270889304653832) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3154255887) (lf 3408193) (lf 8117450201319434911804) (lf 3154255887)) (node (lf 102266259726474) (lf 1425454) (lf 102266259726474) (lf 102266259726474)) (node (lf 981902380739747986) (lf 1004393987374891044) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 62129856946281) (lf 7231790286609372577804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981044251920580612) (lf 3252619) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 30239992635415) (lf 113261375242286) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248285167640) (lf 1004410480989077554) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980549861) (lf 8707601874500905631764) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 92369177608216) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 9150548944137946316878) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942032) (lf 1004423676739420234) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224719085) (lf 7453232293481722200100) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9739988966106397196292) (lf 3277077) (lf 8707755008982864412714) (lf 9739988966106397196292)) (node (lf 30239321546759) (lf 116558702215196) (lf 30239321546759) (lf 30239321546759)) (node (lf 100949364644900102929465358) (lf 882810539720867852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 6936777487219280986120) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 3391821) (lf 8707908141265799938108) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 1523770) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852499029) (lf 1044925280483270692) (lf 7852499029) (lf 7852499029)) (node (lf 141303419314385) (lf 6936723446222775697420) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 117108525670533) (lf 83572547584016) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953510057) (lf 105565599039546) (lf 12953510057) (lf 12953510057)) (node (lf 120410684874907) (lf 1099000916571226162) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 9002776801278559600660) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223348365) (lf 131951596797976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221260487139332) (lf 9150593984532266614870) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1990887) (lf 1062964973599031378) (lf 1990887) (lf 1990887)) (node (lf 115457138689183988937637950) (lf 8560090981101837107236) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 80273610948740) (lf 8658034801) (lf 9002920925262728740900) (lf 80273610948740)) (node (lf 1564833) (lf 131951596797976) (lf 1564833) (lf 1564833)) (node (lf 1035945575865442438) (lf 1004384089891045384) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906676901) (lf 6936606350433440595976) (lf 15906676901) (lf 15906676901))) (node (node (lf 1812045835) (lf 3326247) (lf 9002893911361545863218) (lf 1812045835)) (node (lf 2751782949) (lf 119858042454056) (lf 2751782949) (lf 2751782949)) (node (lf 7584096337) (lf 1004393986301149204) (lf 7584096337) (lf 7584096337)) (node (lf 8389533805) (lf 8117450172732132589576) (lf 8389533805) (lf 8389533805))) (node (node (lf 936836693155233932) (lf 3440993) (lf 9003056050843736145988) (lf 936836693155233932)) (node (lf 1378164161762451474) (lf 1966192) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 990909030104334484) (lf 936853736994242598) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662515) (lf 7674728317161321299980) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 138548129792016) (lf 1253401) (lf 1253401)) (node (lf 103916399648939) (lf 9298113881832055013440) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766869) (lf 1004417079266902084) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615707) (lf 7674728321559367811092) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 10000375941) (lf 9482761497348356702400) (lf 9002812839971183280166) (lf 10000375941)) (node (lf 2214797329) (lf 9150548914451132366872) (lf 2214797329) (lf 2214797329)) (node (lf 5436432453) (lf 909832137216704520) (lf 5436432453) (lf 5436432453)) (node (lf 16040911015) (lf 7674512142180183867400) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3359031) (lf 8560235103986494619698) (lf 1155085)) (node (lf 11342749833) (lf 123156577386536) (lf 11342749833) (lf 11342749833)) (node (lf 12470512453668972429395) (lf 1004417076045676564) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7449731119) (lf 8707809033486695284744) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 3178861) (lf 8560280156475442823248) (lf 14161191059)) (node (lf 1548453) (lf 136354072559706) (lf 1548453) (lf 1548453)) (node (lf 9076798001593970114710) (lf 1004411579963850794) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 9002956940865608237068) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3959644179) (lf 6198808653873847435288) (lf 3959644179) (lf 3959644179)) (node (lf 1423205656265465914) (lf 136353804124246) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778319) (lf 945864786217418822) (lf 778319) (lf 778319)) (node (lf 68727732084797) (lf 8707800032884510294036) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 8560280133385698639910) (lf 10134560903)) (node (lf 1351717) (lf 131951865233436) (lf 1351717) (lf 1351717)) (node (lf 7315628101) (lf 860268902083624972) (lf 7315628101) (lf 7315628101)) (node (lf 132506789404841) (lf 8707601867903835865096) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3154239495) (lf 3178821) (lf 8707755018878469062716) (lf 3154239495)) (node (lf 1053944579064422538) (lf 119858445107246) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1744981) (lf 860290893927120932) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 8117234002149041668108) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268876947) (lf 3391869) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503480342) (lf 123156980039726) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 67626206978123) (lf 1004413779524010034) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147495) (lf 8707610881700160389140) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 8264898033328603856920) (lf 33537319477269) (lf 33537319477269)) (node (lf 516155) (lf 8043744303011894837332) (lf 516155) (lf 516155)) (node (lf 1153045214564843680) (lf 1062972121162809418) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224522429) (lf 8707610890496253411364) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9740061028098951421956) (lf 3522845) (lf 9003074050948594499626) (lf 9740061028098951421956)) (node (lf 56628540137479) (lf 136349911810076) (lf 56628540137479) (lf 56628540137479)) (node (lf 114912858300559) (lf 909832137485139980) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255266859) (lf 7748434226463977652232) (lf 8255266859) (lf 8255266859))) (node (node (lf 18143082815497) (lf 3490127) (lf 7674755369545411149892) (lf 18143082815497)) (node (lf 3154452497) (lf 136351925076026) (lf 3154452497) (lf 3154452497)) (node (lf 7852433429) (lf 1062939679261188132) (lf 7852433429) (lf 7852433429)) (node (lf 1153054011731837136) (lf 8707610877302113878028) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1237015) (lf 6420223621556246741008) (lf 1237015) (lf 1237015)) (node (lf 16711606441) (lf 117660227125306) (lf 16711606441) (lf 16711606441)) (node (lf 1810525) (lf 1004411581171810364) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 7453286327881157722132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121508719763613) (lf 7895990173451506008088) (lf 121508719763613) (lf 121508719763613)) (node (lf 15302434948) (lf 9298276025712291807322) (lf 15302434948) (lf 15302434948)) (node (lf 7315726437) (lf 1044956072647655516) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 7453331372673524531236) (lf 2105567) (lf 2105567)))))) (node (node (node (node (node (lf 155653) (lf 2056383) (lf 7453367401470543560740) (lf 155653)) (node (lf 6936696433977169445004) (lf 9297996766251510611992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630687883271) (lf 105014501302310) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693637) (lf 1099000919389798492) (lf 7315693637) (lf 7315693637))) (node (node (lf 92918464454789) (lf 3522847) (lf 8117414167024857743410) (lf 92918464454789)) (node (lf 100617059377319) (lf 8265105201110486532124) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717199) (lf 990896930777956364) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726059) (lf 7231970428395444469768) (lf 15906726059) (lf 15906726059))) (node (node (lf 82209907356971112272592904) (lf 3293523) (lf 7748569367438147846212) (lf 82209907356971112272592904)) (node (lf 4362412049) (lf 117660629778496) (lf 4362412049) (lf 4362412049)) (node (lf 121510330785989) (lf 1099000915631702052) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255348851) (lf 7305712370893166362636) (lf 8255348851) (lf 8255348851))) (node (node (lf 5838921751) (lf 100065222246416) (lf 5838921751) (lf 5838921751)) (node (lf 1384601) (lf 9298140900131284402234) (lf 1384601) (lf 1384601)) (node (lf 6241869853) (lf 1062952873400721468) (lf 6241869853) (lf 6241869853)) (node (lf 8121131113) (lf 8707664924895688933396) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 4630585349) (lf 8657838145) (lf 8117513238520078680100) (lf 4630585349)) (node (lf 1826971) (lf 8855364980474223640600) (lf 1826971) (lf 1826971)) (node (lf 6107521035) (lf 860278797419986952) (lf 6107521035) (lf 6107521035)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3309867) (lf 7674755359649806499890) (lf 5033517067)) (node (lf 57727112241161) (lf 6862972514117985091624) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595473) (lf 801722103908155412) (lf 132505178595473) (lf 132505178595473)) (node (lf 1135039063399416036) (lf 8707754990291166740488) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1812111379) (lf 3195235) (lf 8560280150977884684358) (lf 1812111379)) (node (lf 12550824083) (lf 131955220676686) (lf 12550824083) (lf 12550824083)) (node (lf 5839151175) (lf 1004423674323501094) (lf 5839151175) (lf 5839151175)) (node (lf 16309182643) (lf 9002893890470824935436) (lf 16309182643) (lf 16309182643))) (node (node (lf 84122774184073) (lf 113259361976336) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260044443) (lf 117661569302606) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218653) (lf 1044942872669356095) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 9002893894868871446548) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221798021) (lf 3227907) (lf 8707709970787567370278) (lf 13221798021)) (node (lf 6510092321) (lf 9150593950447406153752) (lf 6510092321) (lf 6510092321)) (node (lf 7315480645) (lf 1004423672310235144) (lf 7315480645) (lf 7315480645)) (node (lf 1908841) (lf 9002677715489687502856) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 3391803) (lf 9003001997752602951730) (lf 86321394720901)) (node (lf 1400875) (lf 8265096200508301541416) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 1044940126843371540) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943823) (lf 8707908112678497615880) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 3457393) (lf 9003002015344788996178) (lf 14161436819)) (node (lf 2007189) (lf 138554572243056) (lf 2007189) (lf 2007189)) (node (lf 6510272537) (lf 1098983323848310826) (lf 6510272537) (lf 6510272537)) (node (lf 139104933028069) (lf 9003074034455920082956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698127515) (lf 7895909108658213191704) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472891) (lf 131956428636256) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 1044957722384859206) (lf 1843297) (lf 1843297)) (node (lf 68727329235005) (lf 8560280123490093989908) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208417415) (lf 3293453) (lf 9002812842170206535722) (lf 11208417415)) (node (lf 160535408844804) (lf 102265050841116) (lf 160535408844804) (lf 160535408844804)) (node (lf 12249124504285802479628) (lf 1004393985764278284) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 136905372803241) (lf 9002758780282980319240) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745239183) (lf 3162439) (lf 9002920938456868274236) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 105565330604086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995625029) (lf 909832139095752740) (lf 51132995625029) (lf 51132995625029)) (node (lf 111225898279995991999184976) (lf 6936714439023520940044) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86321931657349) (lf 3383707) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 9150548926545760272430) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 1004423675128807474) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130803) (lf 7305676346494193844244) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280084) (lf 105563317338136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 9298140914424935563348) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 1044949475577888848) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 8707628904894762926116) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1161938600137375748) (lf 1958111) (lf 9002893903664964468772) (lf 1161938600137375748)) (node (lf 8117414155484147122316) (lf 9150449835259330035736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468229559387742214) (lf 122609640030271) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 6778560549) (lf 1099005867393450088) (lf 6778560549) (lf 6778560549))) (node (node (lf 684626317392527492) (lf 3260709) (lf 7305793456577180106802) (lf 684626317392527492)) (node (lf 100617059360903) (lf 100066832859176) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 1062954524816015372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 8117414143935113560072) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417976457) (lf 3391835) (lf 8117513256112264724548) (lf 88520417976457)) (node (lf 1369155863667130408) (lf 136352327729216) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 117112149942421) (lf 860290894061338662) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896947) (lf 8707664920497642422284) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429659287) (lf 113259361976336) (lf 14429659287) (lf 14429659287)) (node (lf 16711688345) (lf 116561118134336) (lf 16711688345) (lf 16711688345)) (node (lf 6510321693) (lf 1098983325056270396) (lf 6510321693) (lf 6510321693)) (node (lf 16712130793) (lf 7453331363877431509012) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2483200005) (lf 17249050817) (lf 8707854084876131860516) (lf 2483200005)) (node (lf 1564815) (lf 8043735262827291246616) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 1004400582565707784) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986798663) (lf 6124985639985762959368) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3244337) (lf 9002920932959310135346) (lf 13624254603)) (node (lf 7046766601) (lf 8264961092519480180776) (lf 7046766601) (lf 7046766601)) (node (lf 131955422773392) (lf 882810540257738772) (lf 131955422773392) (lf 131955422773392)) (node (lf 138554573168868) (lf 8707773004689676255240) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5570224147) (lf 3342691) (lf 8560235117180634153034) (lf 5570224147)) (node (lf 1466533) (lf 136353669906516) (lf 1466533) (lf 1466533)) (node (lf 118211661586583) (lf 1062972118746890278) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306159701) (lf 8707773006888699510796) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10805780629) (lf 131951059927056) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 119860995244116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9298167940976811344028) (lf 1062957277017636932) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846315707) (lf 8117477200926966628372) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764803079) (lf 3326211) (lf 9002893904764476096550) (lf 4764803079)) (node (lf 15100813469) (lf 92369446043676) (lf 15100813469) (lf 15100813469)) (node (lf 7315480589) (lf 1044957718224109576) (lf 7315480589) (lf 7315480589)) (node (lf 13282196226605860044900) (lf 6936714436824497684488) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 85771571798154) (lf 3277117) (lf 7305793462074738245692) (lf 85771571798154)) (node (lf 1342130966160039946) (lf 9150593959243499175976) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 120410819158163) (lf 1098983322371915796) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040714415) (lf 6272559594774731063308) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182728842672787832836) (lf 3277173) (lf 9003074085033454960744) (lf 10182728842672787832836)) (node (lf 16443023509) (lf 7822284274044454305838) (lf 16443023509) (lf 16443023509)) (node (lf 8120868889) (lf 1004406082942500914) (lf 8120868889) (lf 8120868889)) (node (lf 16712114405) (lf 7748371182666264117268) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698111115) (lf 92369177608216) (lf 14698111115) (lf 14698111115)) (node (lf 12953559197) (lf 138555109113976) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095471648) (lf 1099000917913403462) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105067180253) (lf 9003074038853966594068) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1122313) (lf 3178773) (lf 8560172049193664806954) (lf 1122313)) (node (lf 125355601207428) (lf 7822284264148849655836) (lf 125355601207428) (lf 125355601207428)) (node (lf 61028331806791) (lf 1004400582834143244) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117020816129425576) (lf 8560054936911655288840) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745222791) (lf 3342663) (lf 8560280145480326545468) (lf 11745222791)) (node (lf 131403384938639) (lf 131953610063926) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 1004418176631062564) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 8560027917512914272268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499305) (lf 117659958689846) (lf 1499305) (lf 1499305)) (node (lf 138003542139083) (lf 1062972119552196658) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880279) (lf 8117333085738890510356) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186381) (lf 117657945423896) (lf 103914386186381) (lf 103914386186381)) (node (lf 17248559293) (lf 9150566962934502342742) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 1004423677276291154) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 7674647265562168016932) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138823) (lf 8658067569) (lf 8117477209723059650596) (lf 1138823)) (node (lf 1319067) (lf 117657945423896) (lf 1319067) (lf 1319067)) (node (lf 117661570228358) (lf 666607515869544456) (lf 117661570228358) (lf 117661570228358)) (node (lf 15638241445) (lf 6051162634893771505672) (lf 15638241445) (lf 15638241445))) (node (node (lf 756688309946753156) (lf 3211559) (lf 8117450195821876772914) (lf 756688309946753156)) (node (lf 1035927981128999046) (lf 113260972589096) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5436465169) (lf 860277698713649172) (lf 5436465169) (lf 5436465169)) (node (lf 68727060930667) (lf 7453367386077380771848) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 720655664502898824) (lf 3318163) (lf 8707854102468317904964) (lf 720655664502898824)) (node (lf 63225878470707) (lf 1753174) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206549) (lf 1004411579695415334) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896691) (lf 8560136003903971360780) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642887) (lf 123154966773776) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 138551351017536) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890978005) (lf 909834889686761540) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315284712) (lf 8707709960891962720276) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 10000343173) (lf 17248952545) (lf 6936777503711955402790) (lf 10000343173)) (node (lf 2214830097) (lf 8043744270026546003992) (lf 2214830097) (lf 2214830097)) (node (lf 128656686538890) (lf 1004410478170505224) (lf 128656686538890) (lf 128656686538890)) (node (lf 15638257863) (lf 7231790284410349322248) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624369291) (lf 3277107) (lf 8707800049377184710706) (lf 13624369291)) (node (lf 11342766217) (lf 113260972589096) (lf 11342766217) (lf 11342766217)) (node (lf 50033618231379) (lf 909832138022010900) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584210991) (lf 8707800026287440527368) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 3260777) (lf 9003056054142271029322) (lf 10134659219)) (node (lf 12685041813) (lf 136353804124246) (lf 12685041813) (lf 12685041813)) (node (lf 999917328870719638) (lf 882810541734133802) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13724918087124272316500) (lf 8707800028486463782924) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1269787) (lf 9150548910053085855760) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 119861129461846) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 909835989198389318) (lf 1826911) (lf 1826911)) (node (lf 9298289549712696230074) (lf 7748569341049868779540) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4765048839) (lf 3178761) (lf 8707800042780114944038) (lf 4765048839)) (node (lf 12953329809) (lf 105563585773596) (lf 12953329809) (lf 12953329809)) (node (lf 7315628113) (lf 1098983321566609416) (lf 7315628113) (lf 7315628113)) (node (lf 13282196226605860044840) (lf 7674584199774221926408) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5301739535) (lf 3440961) (lf 8560172059089269456956) (lf 5301739535)) (node (lf 128655344124075) (lf 113261375242286) (lf 128655344124075) (lf 128655344124075)) (node (lf 1089988771796639890) (lf 860280998322323492) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7584211053) (lf 7453151215494289850380) (lf 7584211053) (lf 7584211053))) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633258023) (lf 116559910174766) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549304248956256280) (lf 891817741525762098) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980549845) (lf 9002749779680795328532) (lf 16980549845) (lf 16980549845))) (node (node (lf 15944730714125) (lf 7600815246673852039192) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135012671898730652) (lf 9150593980134220103758) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1013431976714698912) (lf 1044946177043005514) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304224719069) (lf 7674593222366639472676) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9740061023700435124228) (lf 3293461) (lf 8560199070791429079082) (lf 9740061023700435124228)) (node (lf 30239724199943) (lf 117658213859356) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 1004410478438940684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255283307) (lf 7231925392399170682888) (lf 8255283307) (lf 8255283307))) (node (node (lf 1187857) (lf 3490125) (lf 9003074060844199149628) (lf 1187857)) (node (lf 1071961176664227982) (lf 116560715481146) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820693) (lf 1044940127917113380) (lf 6241820693) (lf 6241820693)) (node (lf 9445818464107210014928) (lf 7453232280287582666764) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295474325) (lf 9150269686876188377104) (lf 14295474325) (lf 14295474325)) (node (lf 12953510041) (lf 7822284280641524072506) (lf 12953510041) (lf 12953510041)) (node (lf 9224371956933029675162) (lf 882810542942093372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 6936777493816350752788) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682645) (lf 136349643374616) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182341) (lf 9150666042126304673878) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 1062972121699680338) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 8707664933691781955620) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1089541) (lf 8658034785) (lf 7748569349845961801764) (lf 1089541)) (node (lf 1826977) (lf 136349643374616) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 738665109907603464) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 7231754255613330292744) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3162411) (lf 7748524321546269409330) (lf 2885787659)) (node (lf 22542605918217) (lf 123156577386536) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223377) (lf 860280997248581652) (lf 6510223377) (lf 6510223377)) (node (lf 13429788193594314408036) (lf 8560172030501967134728) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 936836693155233928) (lf 3473761) (lf 9003074065242245660740) (lf 936836693155233928)) (node (lf 1378164162030886930) (lf 2031736) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1098999269653364884) (lf 1004417077253636134) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 7748515293456293724172) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910037) (lf 7084333429808762830864) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 8265105220901695832128) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733455517) (lf 945863686705791044) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615675) (lf 7748515297854340235284) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 7231970444888118886438) (lf 11074117765)) (node (lf 4362346521) (lf 8265123213309972791320) (lf 4362346521) (lf 4362346521)) (node (lf 6241787979) (lf 1004413776705437704) (lf 6241787979) (lf 6241787979)) (node (lf 16577781959) (lf 7748299118475156291592) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946263563) (lf 3424567) (lf 8707809056576439468082) (lf 1946263563)) (node (lf 15637749925) (lf 131952670539816) (lf 15637749925) (lf 15637749925)) (node (lf 12470404365078758055954) (lf 945860935041040404) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16175194347) (lf 9002956938666584981512) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 3244397) (lf 8707908152260916215888) (lf 12013723795)) (node (lf 1548437) (lf 131956428636256) (lf 1548437) (lf 1548437)) (node (lf 6510272597) (lf 909832139498405930) (lf 6510272597) (lf 6510272597)) (node (lf 16712114419) (lf 8560280119092047478796) (lf 16712114419) (lf 16712114419))) (node (node (lf 6107389979) (lf 85772107743256) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656064114716) (lf 138552827412566) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1843423) (lf 1004418178912763974) (lf 1843423) (lf 1843423)) (node (lf 70926889558125) (lf 9002947938064399990804) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 8707908129171172032550) (lf 11208302727)) (node (lf 160531382312964) (lf 136349911810076) (lf 160531382312964) (lf 160531382312964)) (node (lf 6241689613) (lf 1004384090159480844) (lf 6241689613) (lf 6241689613)) (node (lf 136904835915945) (lf 9002749773083725561864) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301723143) (lf 3195205) (lf 7674755365147364638780) (lf 5301723143)) (node (lf 1433647) (lf 123156980039726) (lf 1433647) (lf 1433647)) (node (lf 6241820755) (lf 882810541331480612) (lf 6241820755) (lf 6241820755)) (node (lf 8657969261) (lf 8559955859918876213260) (lf 8657969261) (lf 8657969261))) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388647) (lf 8855392014166615818286) (lf 12282388647) (lf 12282388647)) (node (lf 51133398212635) (lf 1004417078058942514) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147447) (lf 9002758786880050085908) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537050976269) (lf 9150341748868272947224) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 8265105231896812109908) (lf 516151) (lf 516151)) (node (lf 843877) (lf 1098989372571549770) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 9002758795676143108132) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 84122371432583) (lf 3359007) (lf 7231970451485188653106) (lf 84122371432583)) (node (lf 10846928735012546469894) (lf 138548935098396) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 131405666967751) (lf 1004413776973873164) (lf 131405666967751) (lf 131405666967751)) (node (lf 7181262891) (lf 8117369107938839773192) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140957193) (lf 3539279) (lf 8117477227315245695044) (lf 1140957193)) (node (lf 7583686697) (lf 138550948364346) (lf 7583686697) (lf 7583686697)) (node (lf 64327672045637) (lf 1062954526426628132) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731804368) (lf 9002758782482003574796) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1677910023) (lf 7084306408210998558736) (lf 1677910023) (lf 1677910023)) (node (lf 16711606425) (lf 136351925076026) (lf 16711606425) (lf 16711606425)) (node (lf 6510321755) (lf 909832140706365500) (lf 6510321755) (lf 6510321755)) (node (lf 8121147509) (lf 7674647256766074994708) (lf 8121147509) (lf 8121147509))) (node (node (lf 103914386137229) (lf 8264925054926368129048) (lf 103914386137229) (lf 103914386137229)) (node (lf 125358554259588) (lf 9150666047623862812768) (lf 125358554259588) (lf 125358554259588)) (node (lf 7852597349) (lf 1044957723861254236) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 7674692301558441803812) (lf 2105535) (lf 2105535)))))) (node (node (node (node (node (lf 90119) (lf 2023663) (lf 8117450188125295378468) (lf 90119)) (node (lf 8117288054694580748428) (lf 105563317338136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1468229559387799623) (lf 122608700391487) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7315693605) (lf 1062977068226936936) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325701) (lf 3178789) (lf 8560136024794692288562) (lf 92919001325701)) (node (lf 96218610196615) (lf 9150566931048665137180) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297862) (lf 1004423672578670604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 7453331357280361742344) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 3342675) (lf 8560226106682844512324) (lf 79724190736521)) (node (lf 7583834153) (lf 119859653066816) (lf 7583834153) (lf 7583834153)) (node (lf 134705007206611) (lf 860280998456541222) (lf 134705007206611) (lf 134705007206611)) (node (lf 7852679251) (lf 7748434228663000907788) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893331) (lf 102264245534736) (lf 10268893331) (lf 10268893331)) (node (lf 2039977) (lf 9298167921729048674362) (lf 2039977) (lf 2039977)) (node (lf 68725718605853) (lf 1062954528037240892) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034793) (lf 9002812830075578630164) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 1409392645) (lf 17249050873) (lf 8560235096289913225252) (lf 1409392645)) (node (lf 1237135) (lf 9150512885654113337368) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 1004393985495842824) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274567) (lf 8707493781512778776584) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3326251) (lf 7748542335944778924082) (lf 9597722763)) (node (lf 2751766537) (lf 7084333443002902364200) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353681) (lf 1004400583371014164) (lf 132506252353681) (lf 132506252353681)) (node (lf 131957302051044) (lf 9002902895471056437256) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3422724115) (lf 3228003) (lf 9003074066341757288518) (lf 3422724115)) (node (lf 16308986035) (lf 136353267253326) (lf 16308986035) (lf 16308986035)) (node (lf 7986667591) (lf 1044940128051331110) (lf 7986667591) (lf 7986667591)) (node (lf 9224480056519836713138) (lf 7674755338759085572108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893333) (lf 116557896908816) (lf 10268893333) (lf 10268893333)) (node (lf 7010609527555859234970) (lf 123159127523406) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053717661) (lf 1044942878508122180) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 8560181044298291658772) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7231862348606289805445) (lf 3260675) (lf 7453367402570055188518) (lf 7231862348606289805445)) (node (lf 10805813401) (lf 9298167903037351002136) (lf 10805813401) (lf 10805813401)) (node (lf 5033730061) (lf 1044909887320481800) (lf 5033730061) (lf 5033730061)) (node (lf 66528037642343) (lf 6125057697579801018376) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 702640716170477700) (lf 3506491) (lf 8707908135768241799218) (lf 702640716170477700)) (node (lf 32438747488267) (lf 9150539916047970631720) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092925651) (lf 1044957719029415956) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943791) (lf 9003056017858387312648) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 9003056058540317540434) (lf 7748434236364146507923)) (node (lf 12684927125) (lf 138555109113976) (lf 12684927125) (lf 12684927125)) (node (lf 8120885273) (lf 1099000916034355242) (lf 8120885273) (lf 8120885273)) (node (lf 139104933028053) (lf 6125057704176870785044) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550627475) (lf 8043483061248158040088) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 136354475212896) (lf 12685107357) (lf 12685107357)) (node (lf 6510321745) (lf 1062958376529264710) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672121417788) (lf 9003001981259928535060) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355901063) (lf 3490065) (lf 7231970447087142141994) (lf 13355901063)) (node (lf 11342749829) (lf 7822257242551085383708) (lf 11342749829) (lf 11342749829)) (node (lf 12249124504285802430476) (lf 860280996711710732) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1117024664621465828) (lf 7231889363602151653384) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892722831) (lf 3211591) (lf 8117504244514963456060) (lf 13892722831)) (node (lf 96218744414351) (lf 1490998) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 1004413778584485924) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507192107241) (lf 7231862344203410636812) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537345173) (lf 3408255) (lf 10537345173) (lf 10537345173)) (node (lf 135801968320663) (lf 9150593962542034059310) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 1044940128856637490) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130791) (lf 7453250299084138692628) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 1245208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 9150593983432754987092) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 1044957723055947856) (lf 942187) (lf 942187)) (node (lf 9445872513900345131196) (lf 7231925407792333471780) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1106053) (lf 1958079) (lf 8560181053094384680996) (lf 1106053)) (node (lf 8117414157133615890572) (lf 9298023787849274884120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504854511622) (lf 122610311200831) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906709733) (lf 1099008064269221996) (lf 15906709733) (lf 15906709733))) (node (node (lf 756683911430455428) (lf 3309861) (lf 7453367409167124955186) (lf 756683911430455428)) (node (lf 819750800968704134) (lf 102265856147496) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1712209) (lf 1062972117002059788) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 8560136001704948105224) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 3440987) (lf 8560235113882099269700) (lf 114908697043081)) (node (lf 1369155862459121680) (lf 138551351017536) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 134704470319253) (lf 882810541465698342) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255332435) (lf 9002812825677532119052) (lf 8255332435) (lf 8255332435))) (node (node (lf 12282159251) (lf 116557896908816) (lf 12282159251) (lf 12282159251)) (node (lf 1116998272919339160) (lf 117660629778496) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 68725987057693) (lf 1099000917242314812) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018101) (lf 7674692292762348781588) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 4630683653) (lf 17249018097) (lf 8707908128071660404772) (lf 4630683653)) (node (lf 1826959) (lf 8265096191712208519192) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 860290892048072712) (lf 120410416439435) (lf 120410416439435)) (node (lf 6912794663) (lf 6272559592575707807752) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3162419) (lf 7748569357542543196210) (lf 11476787339)) (node (lf 11342766245) (lf 8264979106917989695528) (lf 11342766245) (lf 11342766245)) (node (lf 1080987069898670224) (lf 1004410478975811604) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1957999) (lf 9002920909869565952008) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3178857) (lf 8560280153176907939914) (lf 5570256915)) (node (lf 1466517) (lf 138552693194836) (lf 1466517) (lf 1466517)) (node (lf 135804116164759) (lf 1098983323579875366) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676557187077582389332) (lf 9002920912068589207564) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10268876937) (lf 8855364976076177129488) (lf 10268876937) (lf 10268876937)) (node (lf 9224227823600260169882) (lf 123159530176596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 1062972120760156228) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846250203) (lf 8560199058696801173524) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 8560199068592405823526) (lf 2617368583)) (node (lf 10805780625) (lf 8264898035527627112476) (lf 10805780625) (lf 10805780625)) (node (lf 6241787973) (lf 1062954524547579912) (lf 6241787973) (lf 6241787973)) (node (lf 108807751488355205487820840) (lf 7231862342004387381256) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 85771370446980) (lf 3350935) (lf 7453367414664683094076) (lf 85771370446980)) (node (lf 1342130966965346314) (lf 102266258800686) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 133605361377491) (lf 1099000914557960212) (lf 133605361377491) (lf 133605361377491)) (node (lf 8855513644349823500462) (lf 6567707499954620760076) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980732527781374738436) (lf 3309941) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098981675118133396) (lf 8855301942174068244526) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8120967193) (lf 882803388063408178) (lf 8120967193) (lf 8120967193)) (node (lf 16712114389) (lf 8117306064141126238228) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698373275) (lf 6715371531134182948888) (lf 14698373275) (lf 14698373275)) (node (lf 16980123837) (lf 9150539936938691559502) (lf 16980123837) (lf 16980123837)) (node (lf 141302345474257) (lf 1004417079669555274) (lf 141302345474257) (lf 141302345474257)) (node (lf 139105067180221) (lf 6936723459416915230756) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 22541666230281) (lf 3195157) (lf 8707746001783609655338) (lf 22541666230281)) (node (lf 1368103) (lf 8265006121918684200988) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 846753702135431180) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117024664621465768) (lf 8707628889501600137224) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13892706439) (lf 3162443) (lf 8707854098070271393852) (lf 13892706439)) (node (lf 855780147877691534) (lf 136351656640566) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 990896932388569124) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507057856721) (lf 8707601870102859120652) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295441557) (lf 3539327) (lf 14295441557) (lf 14295441557)) (node (lf 1499289) (lf 123157516910646) (lf 1499289) (lf 1499289)) (node (lf 121510733373595) (lf 1098976173398417458) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880247) (lf 8560054943508725055508) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572230797) (lf 119856968712216) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151776) (lf 9298140915524447191126) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990885) (lf 1044950575089516626) (lf 1990885) (lf 1990885)) (node (lf 9445872510601273245884) (lf 7748434241857140441124) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1204359) (lf 8658067553) (lf 8560199067492894195748) (lf 1204359)) (node (lf 1319063) (lf 119856968712216) (lf 1319063) (lf 1319063)) (node (lf 126457663250566) (lf 860268901815189512) (lf 126457663250566) (lf 126457663250566)) (node (lf 16443613413) (lf 6272523563778688778248) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3227943) (lf 8560172053591711318066) (lf 1138699)) (node (lf 1035927981531652230) (lf 116559507521576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192783) (lf 1004392886789505044) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194667) (lf 7674728314962298044424) (lf 7584194667) (lf 7584194667))) (node (node (lf 7674566190327676371080) (lf 3375457) (lf 9003002007648207601732) (lf 7674566190327676371080)) (node (lf 1378133375436873746) (lf 1785946) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 134704470204565) (lf 909832139229970470) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 9002857861673805905932) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905047) (lf 131951059927056) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 8265096213702441074752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 1004413780731969604) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056315) (lf 9002857866071852417044) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 17248952513) (lf 7231925408891845099558) (lf 11074084997)) (node (lf 4362346525) (lf 8265105198911463276568) (lf 4362346525) (lf 4362346525)) (node (lf 128657491845258) (lf 891817738707189768) (lf 128657491845258) (lf 128657491845258)) (node (lf 15638257831) (lf 7305577260705321746440) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3309875) (lf 9002947954557074407474) (lf 13624500363)) (node (lf 15637749927) (lf 116559507521576) (lf 15637749927) (lf 15637749927)) (node (lf 63227757764691) (lf 1004413777510744084) (lf 63227757764691) (lf 63227757764691)) (node (lf 7449960495) (lf 9002947931467330224136) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403094675) (lf 3309929) (lf 9003074068540780544074) (lf 10403094675)) (node (lf 12013838485) (lf 123159932829786) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568553951382) (lf 1004410480452206634) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724936101522781798484) (lf 9002947933666353479692) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3959660571) (lf 8855419019271705673744) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 123159664394326) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 1004413780866187334) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 8117504222524730900500) (lf 2072701) (lf 2072701)))) (node (node (node (lf 79187223900077411688054791) (lf 3211529) (lf 9002947947960004640806) (lf 79187223900077411688054791)) (node (lf 15100813457) (lf 1277980) (lf 15100813457) (lf 15100813457)) (node (lf 6241787917) (lf 1098953083654496264) (lf 6241787917) (lf 6241787917)) (node (lf 13282196226605860028456) (lf 8117306057544056471560) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 3154239499) (lf 3506497) (lf 8707746011679214305340) (lf 3154239499)) (node (lf 128654538793098) (lf 116559910174766) (lf 128654538793098) (lf 128654538793098)) (node (lf 1089990970819895442) (lf 860285396368900132) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 70926084186217) (lf 7674512144379207122956) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10182981046451145187332) (lf 3187075) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11437260579116744491030) (lf 117659421818926) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794139) (lf 1004411580500721714) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 6936723450620822208532) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537051025429) (lf 7822176175558769311768) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 9150666037728258162766) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 1044957722653294666) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224653533) (lf 8117315080136474017828) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9740061028098481635332) (lf 3326229) (lf 8560226092389193351210) (lf 9740061028098481635332)) (node (lf 56628540203047) (lf 119857237147676) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300615) (lf 891817738975625228) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315742795) (lf 7453286321284087955464) (lf 7315742795) (lf 7315742795))) (node (node (lf 9346855575561) (lf 3359055) (lf 8560181070686570725444) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 123157785346106) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433477) (lf 1044925280483532836) (lf 7852433477) (lf 7852433477)) (node (lf 1153054011731837160) (lf 7674593209172499939340) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295408773) (lf 85771570872336) (lf 14295408773) (lf 14295408773)) (node (lf 16711688375) (lf 9298023806540972556346) (lf 16711688375) (lf 16711688375)) (node (lf 9224371956933029609626) (lf 1004410481660166204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9150697582724241866934) (lf 7231925398996240449556) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914654638221) (lf 138548666662936) (lf 103914654638221) (lf 103914654638221)) (node (lf 15302557893) (lf 9150593986731289870426) (lf 15302557893) (lf 15302557893)) (node (lf 133056612319460) (lf 1098993770618060882) (lf 133056612319460) (lf 133056612319460)) (node (lf 2105591) (lf 9002812838871671652388) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 872488965) (lf 8658034753) (lf 8560226089090658467876) (lf 872488965)) (node (lf 1269911) (lf 138548666662936) (lf 1269911) (lf 1269911)) (node (lf 6107553867) (lf 860277697908342792) (lf 6107553867) (lf 6107553867)) (node (lf 16443547813) (lf 7453115184498247565320) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033271307) (lf 3195179) (lf 8117459203021131530290) (lf 5033271307)) (node (lf 57727112241189) (lf 131952670539816) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192721) (lf 1004396185324437524) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091627) (lf 8707745983091911983112) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 936836693155217544) (lf 3490145) (lf 8560199086184591867974) (lf 936836693155217544)) (node (lf 12550856883) (lf 2064508) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 945860936248999974) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 8117450174931155845132) (lf 16577880243) (lf 16577880243))) (node (node (lf 2214797333) (lf 7822203192758487072784) (lf 2214797333) (lf 2214797333)) (node (lf 138001394393259) (lf 9150548936441364922432) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 1004418178778546244) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255332443) (lf 8117450179329202356244) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 7305757421183091310630) (lf 13221601413)) (node (lf 6509830169) (lf 9150566928849641881624) (lf 6509830169) (lf 6509830169)) (node (lf 7315529803) (lf 945860934235734024) (lf 7315529803) (lf 7315529803)) (node (lf 16577781927) (lf 8117233999950018412552) (lf 16577781927) (lf 16577781927))) (node (node (lf 1946296333) (lf 3506487) (lf 9002956961756329164850) (lf 1946296333)) (node (lf 128104447385737) (lf 136350717116456) (lf 128104447385737) (lf 128104447385737)) (node (lf 12470512451469814947858) (lf 1004418175557320724) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16175194343) (lf 8560280116893024223240) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 3260781) (lf 9003056057440805912656) (lf 14161207443)) (node (lf 2007229) (lf 136354475212896) (lf 2007229) (lf 2007229)) (node (lf 8120885333) (lf 990896932791222314) (lf 8120885333) (lf 8120885333)) (node (lf 139104664576213) (lf 8707854071681992327180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537361555) (lf 6862891440528599253016) (lf 10537361555) (lf 10537361555)) (node (lf 1423205656265465884) (lf 123159932829786) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1827035) (lf 990900782491205702) (lf 1827035) (lf 1827035)) (node (lf 70926889558077) (lf 8117513229723985657876) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 9003074048749571244070) (lf 13355786375)) (node (lf 160535408869413) (lf 138548935098396) (lf 160535408869413) (lf 160535408869413)) (node (lf 7315431437) (lf 860277698176778252) (lf 7315431437) (lf 7315431437)) (node (lf 136905372803301) (lf 8117315064743311228936) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301985295) (lf 3260741) (lf 8117477222917199183932) (lf 5301985295)) (node (lf 3154468903) (lf 131953073193006) (lf 3154468903) (lf 3154468903)) (node (lf 5704933445) (lf 1004410480049553444) (lf 5704933445) (lf 5704933445)) (node (lf 7584194641) (lf 8707529812508821061644) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537312403) (lf 3506557) (lf 10537312403) (lf 10537312403)) (node (lf 16577388723) (lf 9150539919346505515054) (lf 16577388723) (lf 16577388723)) (node (lf 104575551798932480008470554) (lf 945860937054306354) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 7986896951) (lf 6567806583544469602324) (lf 7986896951) (lf 7986896951))) (node (node (lf 51129237020685) (lf 95667712540696) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 9150548947436481200212) (lf 516143) (lf 516143)) (node (lf 876645) (lf 1099000918181838922) (lf 876645) (lf 876645)) (node (lf 139104664527037) (lf 6567806592340562624548) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 92918464454791) (lf 3408159) (lf 7305757427780161077298) (lf 92918464454791)) (node (lf 10847144912193109426215) (lf 9150512887853136592924) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 114912858267791) (lf 1004417075508805644) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040960235) (lf 8560090965708674318344) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 3162451) (lf 8560199085085080240196) (lf 44531361882121)) (node (lf 4362461201) (lf 1572928) (lf 4362461201) (lf 4362461201)) (node (lf 51132995510293) (lf 1062939679261450276) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011597586640) (lf 7674611223571009454092) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3691192343) (lf 92368640737296) (lf 3691192343) (lf 3691192343)) (node (lf 1581225) (lf 138550948364346) (lf 1581225) (lf 1581225)) (node (lf 68725987057755) (lf 990896933999181884) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121147497) (lf 7748434233061047418900) (lf 8121147497) (lf 8121147497))) (node (node (lf 121506572181645) (lf 9150368770466037219352) (lf 121506572181645) (lf 121506572181645)) (node (lf 125358554259588) (lf 122604673818632) (lf 125358554259588) (lf 125358554259588)) (node (lf 7047258181) (lf 1062970471157170268) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 8560136017098110894116) (lf 2056439) (lf 2056439)))))))
set_option maxRecDepth 524288 in
private def p37690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14de2e085368a67170429945358b8214d22ebc5bd0bad15e62df85788aeb16fc2ba45778b7e15da2eac5bd0ba9174e2de85d28bb316f42ec52b38c3647f21e8c24b07a1468e2e091a2a56300fc8b75171808645c2957c6c30df94ab6093831b242a0552955c11d00c20a4a954c9490e690bce14782950c760bca43fc87f04254a9e01783f2a54b499c0aa48bd92aa22f2951c6c30ded4a86127811ca53f070c102529d8e6a4a6e1f9929991c2253a94bc12724d14a5612583eea52709441f7529190ea253a947c61907fd4a3634f86a10bed4a2e40882ed0461106e034864108351e8e3d487a306514a2607680e900354a1e2d085d6a50b138427d84f71f394a0e3d3859f0fd14a061f380e5012949fe31b9203001e0a5293ec4ef221949ee0e680e1046149e6307866c90f7236443d527792f20c2c54f52758f520ea21fec03907f949ce31b866ca4df15342a4853f146d38fe35f86bd0bed384e9378e3f03c2078c7094e3f9c7e077471152718c6e19a2937ce331c36077c7464f2f888a117c797522d8c4248b2936cfa509c64442935cfc7222e13b48a25269805e054c933d22f07e5498e3929262a4c3498452e5265999e37e42768db2a4c7051426a5261961a0ecc57d43ab87c60eaa92fc03700ba022a92ec679013a17a4166892d114f233c453525b808a0ffa92cc13b09ad495e8129252a4ab0ca400d82d103960eb2929c05d052949462df85c109a1409631f863b10213d3e3d483aa9e9b40947a684e51e9d409627f84ed2049478e41491e2a49f189c026865300ee493649b885b922a216a925c63705210eb61f183aca4930f8c3d483aca48f1a3c05b82d885eb0f9c17a52458bfe194a921c2f124831b2c36385f6a47b14942a94f3f813a0b3a794c5470a8a2f1a78fcf29247a3c7c2228f3ea47b3ca491e84431e4548fe2ff83f2a47b1124794cf2d1e52116c78c523b9cc60a8c7625239831a14da88ac44b088e445291bc215043e06ca91ac0a5059d238648a88e0a46704a401684ef234a48c68cf815290eb245443a522f91c621de4678876a45b0114136522b8be217cc3da51658c824592914c60f0c6e47ca244c5bd0946039c2445227907209641f7522581ca046a1e8c3d1244720b41f7522190320faa90fc5b71042127c2e6521d84aa0fba90dc6030046099290cc6070cf2027443982cd113a221a90bc70909f6049c0a9831b242b22bc4365213a3e6209c40852118b86170420d40d184ae03422edc8390bb5483e3c68793102148360d084fb02a5482e05282cc915f255c457411f8d362d0208cc11f043204624cec2fd060e26722edc5bd04b2176a904c16f0a41481e0a284d886b30f741ac520590ae2372901c61504d948061ae9164a3ff18548fec03d04d947ee0568432a3f307140e08432a3ef1704354801b037e08c2454c965115147d610d822d022d47ce3d2912b8f4617da79ac25501a3039408e40cd819a00440684f27815a10d278dcf2722123c6c87d4f279e4e111c2228f349e4f44ac22f8f269d531a2c21887ab0bed3a5e74b8eb5088a3aa28f8c1b90ac53c6e22684451e3547be0568436a3db1eac2658574a3d7209c40887a30d1617da8f4c8d7123f248448f51e78076462c00d51e587c61ec48f1c6bd102147862de85a30bad477e02183fa841f039412a8114841b083410a820ea3bb140c0938154a3b7180413151d98c5e015420651d7838e006a8eac29d23a709848e8c075239f222442bc95910ad473636186faa397043c06451c9910e098a8e3c4b30a3147163d48810a38720a43f251c1855609828dfc7e3032546f61548260a37717ac20b51b98f82140439b487380520992424c8df109221cc0aa51b7821e032a49ec953127946d63e18736a36721244a68736a3631b4425651af80220fea8d6c1ab034a08c28d5c5ef07fd46a637686e71021469e277812902a946963058264a3471dd40cb8536a34305548cfc88d233b250c439519b807e0fea8ccc6c10df5025636182f4812702540078092a32f16f42ed51958c6e0adc8c9c3610dff019414a46f98df21fe437f51918d1e02dc21a518f86760d0c7cb518d8f620ea28c5c137026a08c28c4c6130c3240ba8c3c61907f546161f386cd05e9460e23b83fb0bda10d2477c3e705e51fbe2e186cd09191fb63f687f50fdd226e2e18488909f213c44d48eb922a23aa472c95711dd20fe41f88e4a30300048bfc629050145e60029178a2fb23944ab892e913b255c44e517b831a08c2834c6790cee41a2481c849120524c6313840a9087210c498517987261c2418e48b5909222d2473c84311cd45de31083fa91631e143294895912a2564458517592b222528b9c6150c42186c88c51718c3a145c1ff516f8c260fea177c3e705dd45b644a8959113d3d2e7a5833d1ff1224e4ab8892a2d722cc450c95311411ab631486528d5306440ca801a83271ab42f686a8831f064c0c7801aa2d306240c3801a87df0f841f751678df6183c37e516580d20a528b1c07f010a006a173c2e705a528ee2a585490a7a28ea8b0c1c1038a10da8afc2190442082a8aec7fd0fea070c1d5515b8dbe1b8c8795159a2ae2f1424e89aca2af126c2498ba6a2ab1ff43fd915380c201941185151807e0ffa765d15122a6007c0118ecaa2a7454471580291c2545460108027005a38528a7c24507d5) (ReplayFast.packedGroup 6 0x20cc10780e527021fe417a805d107220dc3fd87f50fee09549be92b526f60f841c0836b24a645942f89349271a4e249c79386a71b16bc9c65349a692073c11883ab027a06642628532a693491c16c8019016625749a48578a71b039417a92530be617c48b2805d271a0394168939104620eac09e832f0662495401c8520a723073c21b938aa71f070c9c4538da48e4e2e24684a8a71305d4102538783820b62419d38110660e049c1d38313ea4e162a58bb2a707153c2a48a12a7030954072820f26fa0fbc1e0838106d64e0417a805d24a617c416c801101214e0607282e925e64dfe008801501214df647782ef0d960dfc1b59252a6eb039441b921d012a0f0416c85f10bda1a149ba537b879e488a9bcc36b05e64dde0078015019d4dd69519373856e19b29b8c1c326df0f1c102536d849a168c2ea536b87c6070c118536983860eb29b3c7f50f5a1ec48b385f6a6670b5c36293328ce319c45fe53658d9a03c4245536381564d8634282d6a6330f2c98c52e98f424ba29afc491093a26925ebc49b0ce312445eb466f8cde17ac338535d883212329adc1850ec6084c45f835882bb05740b6801aa6b3131429b53478d9a4d1a9abc8390bad4d5634682d890f308e424d930283cb21e40f248f991f224729a9c1970a714d461848aa0a69f0d649a6c8c11259253640b894ca6974a2417a5349898a06629a3c0f105e94d160e18208a687245c2e648fd90d623f29a0c1c9046121ee41c85d890f321e446341e7836e1e7443d81e6a67f210c442528b81e24a2a99ec03f251d4c461f19310a67700d499cd20d00354cde110811ca66b00e41fc53338d1e226a998c63d08314cbe09e801aa65b095c4159196a657243448c52f1a5e20fca96fc82b25bd4ca641a9196a64f08648cb53258f42251a991c6150cd9487641b921ca59b20ac9665321837e07048b1531f818a47da98ec1bf0382006a98dc18d0a71488e12a9222a633070c92453178eda204298ac41f26271aec23953118f5a0eac38fc71f1021092e125883707dd4c3e329930d90862222985c05f01194c263d883aca60f20f4982c88704c94c0e2c788170b994c064169292a5ff20041d64399836e1e741cc52fd8d0a0b528bdc5c122f54bee41b86fca5f305940ac801aa5ef23ec49452f5807e0fe2979c2ef05ea1b1c16c52f19122238a977c7a1083e158a976c0df08e94bae3d9857892c3093c08a495f807603223e3c69b102a164c0dc879b083e1f1c4af856290f71f1c43d8960a5d306f42b152e78432089c0d952e580ba0a4a4a6c94d0b994b8e31b8292a5c318641fb52df849a16942ec52dd8d82039c37e916724f6122a96dc1c50aed4b663208418a5af1e6c2b1495f919e257a96ac1cf0f6615da969c8070a714b461cc82c511dd219e43388d6a59f039447752cd8b4a4afa965c0e5257547a68f485cca59300cc963c0ad019d4b163d38576a587095c2eb52c184ae465a95fc24d0bad4af6906808e90d321a448952bb8d8623ba945c6cd11dd4a1e31b9252a4f718d4336526d8c260fda921c79b0ac125363e3894d123148fe470887ca443229c440520d80b2016c118520b8c1e19a28f8c2131251478e360848aa3bb182494e51d581d20bba8dcc02f2539453e36182f0a22b18248e4499d87ce4a2a4b7c3e7248525b601191d492d74a149364969804248324b3c6032371259630591b492c716f4943495d8b7e49ea4adc44d22292566012923e8f4b1e948f14957861226724aac3d92441254e33e920a928f16e48f84921805a469248ac02f23b9244630091bc8b9b16dc2e6435b87ba0d6a1abc3dd06ad0b961ef82e491b30f648a743eb87b20faa2afc5b90abd158e2dc856288e716ec239486b91b221aa464c8d91191230646c88c090d3236443442139242084a43cc92110f123d649088f491f7248447d48cf92422442433c92110cd0036467800c9123233c448485d919e217245cc8cf1171212e48a884a90cb24544324905922a2412426c947109925164a3894491f3251c47c405792aa015a099c95d026525364ae895a921b257448648f392ba23ca462c95d118924964b2892490a32594428490b92ca242a47bc96511ed230e4b288c29177259445d494392862532484c943121123364a188cc915b254c456486192a62182455c9591155220e4ab8882907b255c41e48ff92ae23fa3f9c96b0fe524b64b787f29257259c3f9492992da1fca493c9690fe524964b187f28bd324a42f44923924e17a2442c9250bd1220e49185e8910324b42f4487d925617a2109c883042521ae442821290a72204109485190fa084a099c86b0265015e4288056909b214c02b400d909a0032425c84b0019211e423800c908b211400648419082003241ec83d00194ae63018264a56f010c28983fe872f0f6c1cb439987b60e622b2c5b90ac915862dc856088eb16ec23a527f856649fa93ac3e324e9497e158925ea473170491c4f4f87c63d3a900c6412401487e121921ea46b19f491a52b584aa4892903c725240d21ce3038872a3c309348f051bb80be46ea8d5c03f235547b62df91ec812b0f9c04a518d87c646328c4c62123110bc61f382f085ef0f9c17b448d8b861232243c5c3090d122e2e1848a86d30f941b443af87c60eba1d4c3e307510e9e1f183a685cf02bc173453b8b8214ea29cc5c10a71)) (q (ReplayFast.packedGroup 6 0x318ca0293aaa7fb4fdc697861127a233449d5802d04ca223c43a93fb02aa4ff4a008c63280b0774a01c33f1a1950069e88cd104ca223c47093ff07e6343a9ffc51122a14ff62c98d22a7d31c249f48d08a7f704a40938d1f27e234229fbd3d119a24eac0168265111a250c447887527ee3424093870909f64f44668802d07ca0f8439a81530ef2066c1c782c127f3068461253f7a7a233449d5802d04ca22344a1888711fe4fa49f88d1f09de48cc09493f58e6a4fce2a384bea7e30f8c1f293ef828a1c9419453ed8d061a8a9f5c61327514fa61f183e50e021c1c19481451a3d4eae64c833d27560cbc68453c78cf24f1c68353aba75634ac68688050ffa0f841a28d2f0fce1f0c58753e7927a1a729d5d3ab1a194f969e88cd104ca182c9f1c3451a5d4f8630783fa8007000c00282cf22d60c729d5c3e307c22bc49ea93aaa7bf0f8c1f08af127564f761f183e7277d4f6e02293d98c420ffa9e9c04522dd4f46116821b04460cec1a1832d068234346978d0919324f44631820503ba4f4c687922d0576309408a80fd12ed4f4e0ee8709024e245443688af063a117c1c98d2b27aa341a9e8c34119320cb4684833b1a1a0d0c1f193d3070a0aec15e8c2527a24f5468393d7872606844f153d587c60f9c97e53d19a4e34bc6868805101e1ff49e853d3807a0d0c697833b1a1a201440787fd24064acc69393d18dee34ac3f393cf8db64f363e18b44a7974a440a953c982a64a4439a53c787c60f9c339867705b602dc68b53c587264f0e33c8f3ea783001c03853bf81560b4a9dec6272777013420653b9805a4ede0a9919f04c54ed63139244a76718d420c53b18e2604c425f53af84ca1cd49d6c94311194eae1c98d06a75300e41fd53a78e121cd29d2c61307f94e8e3fe880b0f294e861f283e727370174147532989424ca28f1c4a523c54e1e1ed879d12494de645d88d08e4720bc33286f68e3f1c8c38f5375805a09729b2c61d23354cbe129818d0bae1fdc29c531384ae129c99452b58d0a1a8a8aac0df262545260c681b2967748e4593c7f7100e1bda4ead1cf04c527460e787b30ae9273e07080e3003520c62d18831257d07060e081bf11e7020c03e801a90f706dc3ce839690f3096443d41858ec606141ad4833876e2be2135c25507c20394419826b11de0bbc3fc83ef079a0dfc9bc426b90f209ac1c1932f26f623cc9cd487990f223ce12a80e5106602ac9d4837f139d21e61c1932f04d62cf41c0825501ca20cc05593a906fe0dac43c89d1244d21e61358383167e0dfc1358a9d04aa23cc1f7837f01ca20cc05593a906d60e0c99783e10c96275416c8879006601748eb915490f320cc12a838301560dfc07293a9265e21e41b588f307de1fec32589d505b22cec9bd8193164d2cee0728255232a4dac9b24b278c963b1459d834103423f224eac5f10bda1a148a448f384aa039441980ab27520dfc47949d1879a0f049d3487984d60954072883301564ea41bf937b10f2291c4e7d22711e70f341e0836b274d21e61b5887904aa0e0c99780e5106602ac9d4837f11e6273c16c86852569273e135825501ca20cc05593a906fe0f841e0922707de272406281c322a923ce135825501ca20cc05593a906fe074c47982d90782489c4f848f381564e9243cc81504d60954072883301564ea4174837f058a0e0c4ee89db244e0ec41e683c106d626ec92389d122ca273c24683db0f3a0e643ae89d5118a16ec479426b87060dfc43c8381139a0e041c1887926f609ac593869b13ed2c9e1c08383265e21e44f9426b87020e0c43c932f13e62c9c0e9825501ca20cc05593a906fe0dac8b28381070621e4997937b26ca064c135864b13e94d9631b93a284d7074c0559365021e2cec067826b23f94d9689e9365092e27a295ac0ab05b227d42f885ed0c96452692991fd24e22cea593c36b070209541c18879265e039441980ab27520dfc9bd8b2722920fbc1e689bca2930fb44fb825507c226f43fd87f501560394062819322aa4eac0e182d913ea17b48fe9271256a2cec32589f296773b14153902e964f0e041c1887906fe273248cc60d07e523ce359892a83cf0edc0f34879a2924eb4997854f2742205c11f825501ca20cc05593a905d209bc1bf80bb168629742c7937507820fbc3fa836b22ca2bbc0bf858f10f2126c48d8919117a23cc232841d091a0d5c5938311083e0eac0e78b3aa6eb4e1c9ba5149a75a4cbc2a793a104aa039441980ab27520dfc9bd83e1018a0f340c983ef06d61fd43fd91552756070c0f782d90bda49c42c591491d820ab455053ada65e153c9d0869b16854e1e57d83b714b94dd657d81e714b94cbe41980ab26e945563fd87f522aa08c414a932f270d4e869bd838327414eae02e9253003617c40df82d9265e08c29d4c2f50ff20fbc1e092f2a74f0b649d2c5f127470a5400780cea743153c5e651e78156479a9cfc0ab019d4e762f68666a737047c59e53998a9e150c2998a1490670dfc419538182fe1d741ad483390664e0441c8b18a65f0b4499783aa97bb151c2a68bdca72f28649cacf29176d4e4e0cb853aa72315fc4e5538fa71a2eec2a78a14a71b150c2a28a1ca70f17c416c5131837e081287ecf1f12b643f422f9130827f050c09f823090674e041f68832a6fb00e4048534993ee4ad634d89f29067) (q (ReplayFast.packedGroup 6 0x102c03a865108d203d48d8457587c60f9419484db0aea307c6248c2b0c02049c12e888f111a21d44a1815503be310c2888c551a2f1c249f0457587c60f9419483e705b601342ba84371a2e112c04f8d1b009a0f8c1f283291a4620fc41e840d0252049c29184d91abd346e11487fd0436202c67a8cef0a221e5468181b31a5515d626d82290ffa086c405857503661e546978d1b19ea34ac6814d2f8ffa202c3ca8d671ae234ae0d087851439346e0938d1b23b6098c3058e0a9a37221c447883d10ea02f40aa4c1187c60f9c16d8c8918ee304462f8d1b009a10d48ed8469110e20fc4984d278e26220a691c88726e9345e65a8db51a7a30ec6728d59013a01340938d1726e9346e6448c5b18ee31ac63d8c1118be319c093804d014a476c68bc84b111d343e247822d101e334424587fd04360fec01c803f23ea465c683d35f174e12544d54575900a088c28585110ae933461f283e719331904034829698c70f941f38431086617c4612c015052d301634191ee81af201411180d7193230146918d071a1e010c6128d1b08aa115c21e8d2b18c6345c30c80ad0d060ffc21b850d0ae930966838d0f01ae32646128d270c26477a612d3d119a21804612888d1286341c6878c051a46035c64c91711a5e4fa427993de984b4f446688c2518c6035c64c8d071a1e21cc6958d098c32477a612cd071a1e301469180d719324f4466892b11a4e45c43008d2f27d213cc3c2873512a22244684810f184a008c8e04d0981ae32646838d0f22e234bc9f493d119a24ac46938601180a348c27987850e6a254444880431a12008c612933502de05d4689c08d1a1b00540644d09a7a224446684d07980a348c06b8c9927a2334440283e304460f9c018845b08ba110c6958c631a2e1a0c01d80ad23de0b6c2ba8d0727e234249f2888d119a344c06481d303fa34341c983bd068a1f146974d1381ae32649e88cd1180a348c2218d1708ba318c22d8d2b0d06113c68d803127ca223c42d8f2708ee344c07a810f184a01341538074980b301469380d71932500c68793e3180a349c06b8c9927a23344a018d0f280f00c430693f8a807184c95b4d1f88ee4642602cc051a3e035c64c93d119a24fec68794018086144c1fc53fb8c0200c426f93f9a5e20992602d3d119a2180406b8c99180a4adc687803104ca223c47083f327c713dc9f14c0581ae326428493d119a218042f792590ace345c5378d0f0062099444788e127a23344018860107e613dc2228d2f0c2e34aa537c04307f1035e06b8c0514dd4fde2b391eea78f017c20c4c0581ae136c27c8d0f103318741fb46b58db61a7206bd3fb27a233440169401110e223c44688af10ea250c0aa815327f22064697940328124fec9fb8d232802221c457888d12864f44668802d111e21d40aa815327f2206469794071a564f1c445893d01ae30141f183d707ce0ecc1dc869d10460cc468483170e261c44386817f1a3e0d6c28388bd16921ad44935409a7f6500444388af111a250c9e88cd1005a223c43a815502a64fe440c8d2f01ae0cfc68683b3063a0cc4684481981ae08dc9f487370e6a0ee440c8d0d07d6235419588bd1a124e0418d5407a7a2334401693fb27ee348ca00888f10ea055444388af01ae0f8c3ee833f0662343468483b307720c745c187130a0e347aa02c70106394fe69e88cd1005a4feca00888f10ea054c2fc860d1a1e4ea49fc5401a7a2334401682650bf2183468793a928014ff610183d4a7ef4f4466893f71a5e24849fb8d2f27d24f44668860b27f600b4447888d10ea250c9fe53f7a7f64f44668802d27ee5004447887502aa0784a015401984a4f4466882a726e94fde9e88cd1005a4ffc687860d27ee223c13253f7a7a233449fd802d10ea05540f0845b1a1a34ac3ef93f6a7ff18749d453fd82aa1cdc3db93f6a757080c1f183e10fc20f52537c4fb1a5d035e9e88cd101ae349c30093ab005a0994446894314de34bc9f493e18f0a13ec39a53df8f0a1cd2537ca6f28052e8e0e987b707a929be1f093ab0292086c11183b114de081463181dd14a929be53793df1a1129be53783311a5d2dde30e93fe94df0ec49e88cd101ae349c30093ab005a09944468943111e21d40a483e307c21ca49f4834f27e2347c8d384ef0e6e0edc5784a6d911a250c39840d7a7564fec9e88cd1005a05241f080d70bc2183430586071a1e34bc6958b771746055443688ff27fa4f84536875514dd4f8610d8223040e00fc9f04a6f9a461ff410d83e114da29c428585d71a3e29bc2bf84c0a7fb0f842888b0297474f4466880d70c1634bc3068d0f0bf24eac5d193f71a4614441fb53f783a60f8c1f081e107aa34325d1d3d119a2181c695860b174634ba5bbcb7701ad2e8e3ee87df1a4607846864b7789b64f44668860d1a1e17e41fb4b69a75206ca06bd3d119a24eac0168265111e4fdc69793fd280221d49fd93d119a200b460283e307ae0f941f383e102a605541198b7717362dd45a68b690e9206dc0bf8b9901ae4e025bbc87527a2334401693fb02aa054c1198c0507c60f5c1f283e707c21d3c3aa8ba316ee2dac5a89381036e05fc06bc8bf0426036c06b884aa7fb4ff4a00d3f71a5e18449e88cd1275600b4132888f10ea4fec26d84f91a1e50140a691512801501626d81a109f230949d28d0ea803) (ReplayFast.packedGroup 6 0x140c94b4c4f806237641314c3b809a01da42cccd110b236446d38cdd1b5a189ca158c330556502a42cce0719a221643848de5189e33846e38c3b0556508a61dccd11b8e1114a148c3b0cf2505469c4c4f9bca445467e8c63189d376644488432769318e01886270e120134155941727be20fc44183f3081613f42758469084237fc6f98dd90ace318a88acde50c4e1c241f183e507ce4454a158c1f009a4cfc14c828f052200542f882db19aa19e4222887d19ca23ac9f18434a67f189c2228ce5282a335433c941910f9445638483e307ca0f9c88a829905560a3c14893a1285200542f8867905b630a26f2c3111bc92166703885919ea359c01893f11a1e37bc14c933e90b3334442c8ce11aaa371c01893f11a1e36ec14c870709d6098c443888f111a23844a189590e6e507434cc69911052166a1993f11a1e0a6442c8cfd1be600c499fc4eb247f4bc413148599a1e0a649f8862707c60f941f3911519d61c1c2758859052e17c42f98329003204e416d8c9519aa00bc33c923f07e521661f183e507ce012400a801700ba0ca460f85f512b20b6c46d885919a9343e1f183e507ce0a3c14880171a1d4456018862704c64454447888911c2210c1f993b50ca21cb434b88829c0f33441f183e507ce381c99f9433281e005c02e83290be61c6c1488db11b9631546818e0f05320094a08540fa8660f941f3828f052e0a64312940f19ba50c46d6540f87c60f941f382970be60ca409c828f05324fc46689437281e33846dd9435196150de67e8df3199250d601891db09da4bc2a07c3e307ca0f9c14b85f3065204e4312828f05324fc4a1a8ceb192a13b401783f3281e2372a1ac031282150ce66883e507ce35446aa8cd71ad600c4a1a9433051d50d6018805d18560aaca08543385325046a088260a67f369c67a8e0b1ace00c49f883391bde331427693f89c0f0c4499f8da71bcb37947038c48a80702ac16d4e0799a2370c0268cf50062381c1f283e7054e0984443888f107e216c03a80f501fa11146448dd5015a500c14b800f0195500e2f886251e4e4f8e234840a9bcb381c1f283e70452088c02e82970be2114422d845f088a37946fd8c891baa00cc056810f23de006c064856703fe051a99fd33f27c65074a018c331b5a4e8414c94318db650be5be825ea807500c627cc4f28570ad49d05403806250742228c3b282a50ac33c9403185150ae2228c3b28521c4ca154c3b8062507461d9403a7420a64a01542d90861942a15c3e507ce50ac14c828f05224e8400a85f1187e10dc2b3845b188550ae018941d280550a62228031283a221444088e71122509c14c91daa84f33441f283e7051e0a449d08049002a17c461b8c3b284b10d42348930a83b33441f283e70c4a189c14b805d186d4f8e99f8cd107ca0f9c66e8c1f19c2340c67e93a100ba189c14c82970db617cc328892f27c6111467253e3a82a335433c941d11054cfe66883e307ca0f9c99f829905560a3c1488cdd19c2340c67e8049002a17c42f9862505b6335433c844519ca10d4234893111ce5074442533f99a24f8c99f8d9119c2371ca11c03104c2223c444885b11c2210c1f986db07ca0f9c32886570c4a0a5c024854d00ed4cfe99f8cdd19fa11146728627282a335433c941910fa1c04a0ec713283a33aaa10c40d283f151c03b541d87ca0f9c22d845f19de317c2838567015a135c21b8017283717c414b5419804a189c02688eb10b6238420680770a820fca99fc627009a008c99f53df80464f7aa08c6272821505e011888723b550561f183e728271a3c05b82daa8232224a07c843281b1b6c32853e39b62372c681803127c54f7e9ef88e2a7c7189c026933f84c2221c4478889107e216c421840d00ee151c32948598c4e4cfa2bac0d70aea17e431086130c3a18641f383e50bd60a4414b805d07c617b400a85ef002e0ca4024800f10b20fe299fc83f110624c433e867908d210d46ec4b71910e097a42cc3e307ce0b6c14c8cd110b231546278c37189230a461586790c4e1e14384933f0ca52166668880b045214e426d8299101e1ff49f188590dee2dc431387851a06383ca05c02328071b6c4888b7da61a19425b8ccf51c16381c6b380230e120984447888d10b6250c03b87370a8e1a6c5dc48598ffa202c3ca84db07c60f945dd8b7d16e21494a018cf51bde359c011850d198a068442c540387c60f9c16d86270ca624bc41f893108d210d4a018d711c1e351418a94098cf2220aa01c6270ca624d44a193e919d6339467e8cd70a1a14142248d1719814fa631393e58ca624e44488d2aa7c7370c6708d551b96008c38487850e6a4eb48ed53df9122476a9e8c01307fd472641e91c8a6bf17c421a4d0f8be60ca22bac0d71a1e0fdc2ba83faa61f049c68b91f5a52225a28d8c54f17d5345e2fe8d169b6b103425f8d5f920623a269ec6011a5f4c3c8ed4d2b8046476a4dcc54517ed26d60b781b29367151c2a789b292eb26d44ba85451371348e2dd80df04252166093807710b246740a94d1b8e9e1e52608c1a100ed15d626d8cd107c60f941f3800f0022004c00e80430072011401f828f052e0a642f885f30c4a18dc1948c110aea370c61b8cb119c2355430081271973098444788750342054a2bac575198a32e460b8c950c0201341308887111e222441f885b1086)))) (q (q (ReplayFast.packedGroup 6 0x382aa0dc2c10a3e506aa07d40f04c5506e27c8ab6a8334fc46628cbd066233342759419182e0b0428f8ab6a8334fc465e8331199a13ac07a80d7282f012c63b492d8c1e24b2a08c29b01ad500ea018c72a81f1c1c27781292817221c447888d11fe21d44a184bf02a6151c39a51b589de1c1c8da540381ae0f9c9ee8d3505be2b4a9f2c29b04c54f8e16f830ca7bf0f8c1f39402a40b13dc26f8df69b230cbc6c893f1240a32f426f933f8062035c14f9221a5e2476a902cd910062035c14f91db1bcb223c4708dcb89f20fca6c8c0d7053e097c6398887111a222c44e8893128622b46f28c331b22372c6d64d91806637cc69a8d9101ae18a414f82df05020c3c02480f5011e36661c2808c9b2337cc69a80d70c520a7c36886e305be36641408953021e01546ca8d9108ee12b26f2c887112631cc06b8629053e012c1408de51b5a37cc703c2df1a6937ce1f183e70d0a500a6f2c88d1286372e6e58dd9866236c26e5d3f11b3a1c1c195832f1aea32b427789649b8701d492686509b7f1b8c32840038726000a63dcc67282a31ea6ddc6db0c9d35e63138650986f1de41c7412b8e32135206bc0d7186e04aa6aac1fd019d34e6093812919ae4fc46754d0fa40a0fca668c09d013e34d4a0a8d9499631a0c30786ef0d4d31de01283f3240a01d2621c031247d30de1f283e7056e492a496c6ef0ccd04ae06b892d0255302e475887c973319f49109234817b02f441e4b798c4e5032496c3e507ce24b42f5826905212d7e2f886aa925b0abc1f283e7051e15d6007826c825715d409586b18d6218042ff8cdc8d63369c3068cf4825715d406b8cd116be04ac6d38dc3006250ac624804d0d62098c447885b11c201dc03a83f307c223041c3892d0a9a2c32496c3e705fe153457048c187ce0f8442cca8b05fe2a42358c2a7189104ae06b857516be2164358812a8e5b17c435146b181ae15d4396877907c60f941f3942b070e0a3c1488d0f002a17c431282db11821ac41558c55185630a43a78345067e305c61784f907262de2358c0310d6123061f380d707ca0e1c14885eb285615d46d88c330e920aac621472d8ef20f941f3942b070e0a44312872d18660aac9f2472d8062372c358c263111219ee42192448257035c2ba8b5f10b22e646dd80311b96098c443888f111220fc457885b11c2210c61b895909b6140c27e8c77248a19443bd87810e5a220c358812b009a508218cc547081904ae06b8cd107ae302c9ea8cb11a720cbc19e867b1aaa35e4496839311820c7418c812b06b531de66883e507ce18943138291052e32c46df8385001e012400b817900ea03f40ff8c76986f21645af80311b96098c444884307ca0f9ca0e8c3700ba0a5c2f585f1189f194436886a6986f334461b8785189d372e01883e307ca0f9c14c82ab051e0a449d08d0f283a00542f88c2b05b61c246148265110e20fc441867d284d36ee2ba80d71b76097c444884301ae33442ba8d910c4e22c25ccc0d70aea2d7c42c83e507ce2e6426d8dcb00620fcc471889104c60a641558291274217ac2f88c550eaa1aaa6e5c57501ae36c430b8755188636ee14c82ab274230ca621c0d719a215d46c886271886222442186510da2064a621c3e507ce098c0118c330d560174a0d4b9981ae15d45af885918862e6449c889104bd310e1f283e707c20a6415582912742343c62a85eb0be630cc6158345071e1d6460b819b0fba049c62184ff24d12e6606b857519a22e646c886270ca2035c2ba8b5f10b236c430b86d11b761d043ee86a7100a0f8c11183e507ce17c43418685052e36542bb8d350092005c02e80a509ae0ca4619825f1b3a35440118887026220f26ddc6170eb217d43514b9981ae15d45af885919a200c4131888f11c20fcc5cc8dcb1b760d146584dbb8c2e13b427f8dbb1b7e1c646f24b9981ae15d45af803104c6223c47083f309f2035c2ba8b5f0c4e00c4131888f11c20fcc42d8887107e2e646ec942b182d3766a15834518a9371e2f58d278be21a9a670c3e307ca04e41944b99809a30ec2a0840c96bf216466e8d2719ea37647038cd119c2189c1f383e127be3254017933f11c621745af8cef09fe2e6414c86512856307c026807506160c0c5a64b5f90b233746938cf51bb2381c6688ce10c4e0f941f38b5f1a06185c3ee87590be617d414886a305321b443284b5fa7be325442c8cdd1a4e33d46ec8e0719a23384281878516bd2e661f283e70522371c2f9819b1be52d7e1f383e1276a2e6417c8b5ea7bf33746938cf51bb2337467a83451a0613dc3c28bb29c0f33d449b88e1267e325470383451a05381e27b89591c0d4cfe01783f309da140c27f8ceb1a0633bc38c91158c2e37963ee87589bb333446708de505323764703d42b183d37ce1f183e524d20484093832919ad379626d8d0f1b8e335c0cd816f252e32526ecc627009a136c4ac88db107e103446e884311c62174012941f2769371e1f283e1071d349e6688ce119ea0f941f38779071250ac1c38c1f051e0a446878025001e005400b85f10be6335c69384db0e9e0fcc68188df0e12250c39a4d2787c60f9c16d8cd5009a189c6e388db107e102c20684690a4610d426a8ce519d619f46934dc792b2371c681834509f232526e3c4fd09d6140c6778ceb192a135c0bc856703fe33942238c5e98c7) (ReplayFast.packedGroup 6 0x34d2163c02d0c160b1c1314313995a13ec19f8db084eb09dc050827d04ea316c27c8313067e3242189c27d18d6049c30680310626035a13ac27509e209d427c8cc1275613dc6664275a7ba09d464e93dd1a66049c306803101ae0cfc6a283138e124f94163c3e307c2223c4468875128605545d1873684eb183401880d704ea0b1c6b3831318560a7491f431381ae0f9c14d82df05822aa2163c60d267d09d61eb80d707c60f9c57a8ad706260b1c306803104e209d48e443d787ca2ba21ddc10f16990b2609882c8862b1834171c03104c90b2638984c084ef028413b82c91ae90b866918928859332a4018860d1bca32f213bc0a104fa035c1648c7318d6316c018860d024e0994443888f111a222444888af10ea2334421834f04ee0c742f2870105c2323417187790f22322414f924485c7185c88a8759190a1edc0f083bc85c322741dd844518f509de093827709f2055213bc39318f6319c09383e507ce0f840f083b7076632142228c8d0fba2dac5a8831501ae0f8c1f3827704ea220441e8673012e0b6a164c0a104fa0b24656802d1aa2035c1a782e105c636b43038cbd110e222444e8843077634d49ef85ed0bea1d6414d87790f22369c3148dba8777035c19ac3930cf20b7c16542e39be6185c69a8393024e035c1f183e705360b7c9ba8aa5110e0e1c45794050eb10b8665680d707c6086c11183e70f6e1d4c3a482e11b5a37cc3ee8d351b4208241c981e105be2982170c02d1812181c65e8887111a222c44e88af119a24f41708d3527be19cc2f8869d0db61b443338da685c3049c06b83d7072619e416582cf063a0eec1de83170d3a0b8c17080a30e1a1c4441181db06a647c2164c2c919460cd427c80d707ce0b7c56b43359a6650546f98d59088a35aa164c0310c1a32f444388af113a0cd427c82c9193a50546f98cb5088a3322164c39314d20b2c16485e715fb002c18e4a6985be035a529c30305010cd6306803101ae4bc49f240a184fa337462f80a106691a465c28b870b0229a219accd70d223254529833494cf250c49f4a53868a340c27b860919b620141f187fd0726294c0988ceb14ce2bf40ff81750fd22e0a57eccdb07260d1440283e30ffa086c57e850919de1fa42eb8a690b1a2e1a57ec0d707c60f9c16f8b4894cf0f8c1f087c519de07fc2848a6707722dd2529c3930e120c7445b88b3115e241445089490e6e1f0c3e28cfd19de48d46728c050aae159c2608cea8d23336c66b8149069e1a440e9802f024e13e40aa886d233a22bc46f93dd19aa0e4c18e85e107e5250618e88b9110121f645788ca8d2313e466d93dd19aa0e4c1f183e115ea294c578875507722bf2050c27d19ba335c34883e307c20cf419f8c951a06049c017870910fa253c43a815503a602841ea487d8c1200bc1f183e10e6e1edc1ea81d32549028668187090c1200bc3db929b0e6d013e050804f00191a4619e833f192a140c68142c584fe179418d427d84fa0cb416283311a050b1613e832d18be0b1419ad3dd19a90b1613e93f1065a33ac3838c8118be3374275833519c232541f183e50652004c0908019005e0b143488cfd180a155c260890710ee21f2348c27d27e20cb467587071902317c66e84eb066a338464a83e307ca0ca40098121003234e439b87b707c246d44b38940858b33ac27587071a721cd43bc82c501ae20144078ce50cfa4fcc2f4935b0c4a18a4348843b19ea24b467453f3805e467448193e3a7e6054a9adc0d70bd2189431484450bee33d43078cfc9a7300bc275894f10ea21f60aa81d3019d0cd69f88ceb09d61c1c2fa93df19aa0cd467e8d3926b61cdc4a488ff0982155c8f78ce5014a19f443e535b8bea17bc3db86aa9bb320f44364d399a720cbc64a487d913a4f7c66a8dd901ad0cd62fa93df19aa4fc467584eb0e0e035c33c887d001634e464a833519b61f0c39b8949113a376616f82cc90fb17d49ef8cd50cf217bc2f993f119d613ac383935b192a0cd466d87c31bb221f29adc5f527e233ac275870726b6253c39b87b727c54d6e383935aa7c70f8c1f087c30f82250666d93fd19dd21f606b8941129e21f434e872f0c521b443bc866719e94d6e2768dd9920a13042ab844523de33926c8c8930501320613e8c810c120cb466e4c8184fa0cc41968d0284fb09f4306860b1bb109f66c8832f2806505c13e8c8106623242640d403065e3644a0b827d18b64fc464080312822503a13ec27d01ae0a6c27c8c429a2700c465ed41104c5300600c801301952d7600a80ca969b00cc689499f80260064064442592ca4eb495c427d80624fc406b83e307ca331465e8331199a13ac383827d0652004c0908017065632a44cf8b4d05320b041318c17110e223402588ff107a250c26089650aae10946648c0519692d361f283e1071e08a410d808f0365267e3bc929c84fb4fc465e8331199a1c1c275831101ae0f9c1f085f527be327413e851f05360b7c5548b4d133e19941858b5c84fb17d49ef8c9d0bde17cc600803101ae0f5c14d82df04c2221c445889d112623fc4568953196a47bc333866d0aae1b4416084c109764f8c1878c17001204bc12080f926b609f2a0cc7e30d55505ea01832f1b22504401894192836505c281923ea82f0cc407a93f101ae37dc62a84ed282d506ea0c803127e20cc4a0d8def281e)) (q (ReplayFast.packedGroup 6 0x17dc312812f1105060e0218039025204c40c18e30825f182c26d888d12861cdc39a88130f3218944498c1518321e1472086371c5a0a6c0974183865638ca097c28105061adc3ae934e81b7015c3838ce909b629a401c80450086007406d812f025238ac60b8c1b1c72182c8d2888d12861cdc39a87b70f0a39042268e430882356471d412f99d2015c06d870709b600e40228043003a003c0978e2b1c72182c04f93050be219cc47f8883107a12fc29184051a0504be674805701b617c438384db14d200e4022801d025e060c6118c1f1ca6027c0be844b120e240c47f8e5710ee22e4006894919ca0c6c7268d171cb209e43018e5b0fc635642208e5484f317c433985e90e6a09ec3bc93731c8d060e02b860b19d21c1c26d8cc0825f060c097860b0e0e136c4838951097e1cd42a3923283072e8c097c045007217c4383801d1c9605f4483887719ca04ba0bec4db00720114007817d097d036e01c804500860074341818301b638ac72d860316ea04be1958e4c81b7060c188801d008600e426d868f0d0619cc383860b01b60994094812f110e223460c8c151c8638bc44e88831286259490c8f3f0e6e1cd435c879d10261d6c49588c5072d060e01c8043118e036c09881291c61036e26d860b001e007401c87070d061a3c132888d12861cd439b88130ce6221c44188ff0be2130425f85b90a461e6c20c892301b6149473440db8ec2027490c883d07be1ae40c180db04f2101442687f2924739bc752809d080a20f2463c00f003a010c022803909b61a3c34185f10ce61c1c7158e5b1c92392c0948603013a231c16682dd02fa12fc4838903117200342f4831b04f20d4414b8e4682fb148c292817c918f17c433988a5114224144258923097e148c202817c83b30c748b593c282fb106472840578072011472e817d1d92015c443887280af23fc44e8039003a010c7228129008a397467484db02fa3b243038cd71d26015c7578c5318ae00446898aa903b207540ef819d13a210dc3478e71013a4f0c90c883d01b6084c43588c7122635ac99284c093a3136c2ab82c906563a0a0bec03900ae3abc0228e5d008639140948c5318ae33a426d8a69003a00442598683086e155c0be889d11fe130425e85e70bc21c0466b85f71d262744738809d1e7e0b3441e80db1a72060c7638911111e21d40aa81d903aa084c4638d6a82fb33a4008803900ae3abc341843719aa011472e80431c8a04a4534801d110e21b43418c5518b2136c0aa81dd03be3a4c76187e30ada1a8c488825d0d823b1c14c91a9241e18cc93c40578072010c722812918aa31640228e5d19d2136c534801d001e1134764844b1d86015c7638b4910da05540ee817c9693027c09488ff107a34e467585e1169133ae094844b1d86315462c8cd702fb3a4c3f18d5908823ada02bc1290c02335c749809f18a6315c67589111ce2221c447867d113a20f443a8f3f12a605540a980db03b207540be821310a6231c6b588831a56189c02b4d6b8e1e1c4c1cb4d598dde1a8c2f886810cfe483c4964b49897e148c2928b489a7318dc31a8e6500aa3a9a699c635082d218e8ce88629a5719f444e883d110609e44a94d13a34221ca681c4191c6d33f625f8cef801210324e8c68519d6274416c4ceb8fc63382674ca6907ed33960ee91a6998348cc660892099c31a143554cdb8d0a1a9a66bc1dd2342099266ac68308693306443888d11fe250c9fa4cbd8e5e32d634d864c992b1e143264c918be20a4a640c68f086d319e986826094d300fc01c804500860074008800f0c3a18641fa86131626138c6338a6898f704bc04d883c98cf319c2708e4498cf17b42fc85eb18ce31ec64084e11eaa3ecc155843504c211a4443883f170a3eac23b8c8d88b23ef2644c5a9038a16ca642c5a90b6607142bc4c819f9a3d4c7d88707055631ac21b8435110e223c2ab8469107e23fc42d8b851f52106423b85231f76130c07f800900e931ee22684e11f9931ae1558d2a98cf13847704c5f970a3eaa62dc4c10aae10dc604c44d1ca52e8e4488920970f22344a193e0970b189c5c1c04d08152dd68da81dd129e21d48d34b6b86ba0a525a8c87712d1213e4278880908345d44204b4988323a9a574c6270a4a2ba42034af592622ba66af84bc955348c44394aa5834248ca534c4e309c23f2a530c7530fcd22d605a80b70759225e3ba93928e1b17b42f58477082e1ac600a84348d5b00a40118e1c858b04c418e82c504c90c4e0168393024e0b3c451889d116a221c18e85e104c90b1e140830f115a225a13fc56724b109de4a1831d122a0edc39b427584ee09d4050827f0c1a344a13fc60d0062136c978427784ea136c050827d1aa231cc6568277024e035c19f8db10e120a6c16342779aa2035c6568277024e00b46ba827f197a177c2f086071b5a37cc69a839326ea0c7413888b311420b2a13fcd751aa232b4093802d09b6221c447888911fe21d4421815502a607840cd8da104fe0d3c14c812709b6035c2838d9d0e2612fc0d0854718660b0435886ad1b4d09fe1f283e1071e1d3c1a7427781ae0a6c016812701ae1c3413f427584ee09d418948958c161c24131831b058b22bc443427f858a221c13185e10bba0c6c44a827e858b224c45782c48e1b4f74703431398e60c4c38683e715ad1c369ee83d794d2) (q (ReplayFast.packedGroup 6 0x2da428f8bac96bf17ac5af4b699c1239a45b44f3f9b06322c7048de51b563a9e30c919a9bcb36ec2218dd6975b360c6458e090b8216fc5d68df1240e2d242699251181235a4663801302421c042f78e0d17c237f428083ff1b5618249344be18b7a16fc99e8de50b5216ac6d587b703a6182439b929112292eb66c18c8b1c1216f42df8bad1c1a1c1c5f08dfd267a16a42d58dab0f6e074c0ff860909d6331c0178a2d02ad2f865d68e0d1b76375c71b855909ce2f825d6ce091b76375c2df8c191bfa156426e8bac983316f42df8c189d4b149445c8dc49b3b1f742de85bf0a2a16a26c1ce091b0637f46ce8e691b5636ec2238dd69cd3186495b4e5582ce16b25f0c5bd0b7e2f843fd88090f2a150c5f14e5182de03725b4c0dd045608745b44de58b8216fc26d850309de36ac6f8928f0026134a6cecdbb1bae0374115821d088e36ac5b4c61916d1360e6dd844b1bad35ae2868b4897d317042df85c3086610c400c8b9b8bea13625b0cb9b17d20c045b04d2b8b7a16fc2d44c378b7e170c05b868f087129063f085ac947b248c70449c38f6e16ba3efcb491be103762df87df0b7a03743db85a91c6e28f44918dd713861d3c4e3c5bd0b7e289c20f89c6944f16f42e18a26947b16f43ef85bf01ba1edc2d48e09144636ac28985110a0a331c7068df1246633e4514c04522ed03762de85c31452382406e8de7144636ac2548de5095528ce1e987e6944b16fc2e18433086200442f683fe944736842228dd681bb20343fd85bd091e1bd406e84910926290a06ec5bd0b86288c24d8a2481b3036406e883c945316fc2e189231bae28cc520841f145128ce4918dd70fbe1f744e1ce370ff616f440485c30f2a270c20f8a279446150c51349c38b7a16fc51e8e370ff620243ca89c28fbf28cc6fe85bd0b7e1f7c3ad821d044a30dc1a28208986f0cfc519cc37198e38346fe85bd0b7e1f7c3ad8175067a2d246c18df10f8a139c5194c379c1a37f42de85bf0fbe1d6c0e9821d044a0524280820906560cec1e68d6919f2049c384802d0c160534436919d10ea22bc446894f0636098c39a8351053230da4e4c5c10b7e481a4e3ca3d1387150c51f47eb939215f44e347df9bfa200c3fd821d044a1fac3ef87e9068a08244e147df8f6e0cac3ef833d067635a47068cc719f2049c38485010c1600b4523c153145b4a4439b47eb90061fec3f5833f0fc91d6e3ad8a2d147a163c5204a2d8b02161c52349c38b7a16fc3aa874124a237c426e8a2d145e16044e14bd18b8216fc2de8beb0b862f448fd8d2a9a7334e46b58d9c9c93200c3fd92b7040245c430c87e69c77381c37b4e379c6e38e26f2ce071bc938e62e185c1174938de6dd8dd71c5f17042df8e2d883e2ed2703c22f043a18649d4919b0229379640687fb0ded36ee2df85c3086210cc6d085ed00220fec6d54da18b7e170c8fd89231916117c7044d9d8b822ee26b5c5c10b86125c5d24d398b7a17045db4d2b883e375a681c01f01fa33ae4ea807a9983003c2f583fa92eb1de42de85c10a9e4e52171c2e3068a25d262dc2df0501294e26d84df1692320a4bac2e3191617fc64984f70f0a315c94e803112ea31845298c7098af17042df87010e0e320c629c13b09b1294e2ff8a5285c7322c2ff8c5d005e13e41f988e311be22444a182e31926345c636832d12423182171cc8b18ba00bc2ff84f907e6238c448834305c6318260cc7dd0b512d262e085bf1691305626d850309da324c6418c098e3249425d1c2050b552d2609d84d294a70d041a1832d18ba324c636802f0a0609de384812707e6236c47188df115e21dc13b4a0386a20c6a4e8c65114a601d24d9cc79083631924bac031005e31841a38c5c924716fc2e189058d0610c2463c5bd0b7e1f8c2d448b980be1052426c7b3039e0eb23f9c3b9076e280a388c7110f3a0c723ccc06925b11d861e48f4e8eb7271c9c889c88d6f142c1fe4279905247120bec1270e12054c097d2150639036e156940c80af04bc02b8ce901b6011401c80431c5604a438384db002205f472d8279120a316a13cc045007205f472d8603008638ac38384db003a00444a789670e6a1cdc72b8c0902521c1c26d8435086e155c2ca84c1120e21dc8d381530a9e116434d80bf1caa2f1425289aa82fb011401c80431c5604a460f8c230e0e136c534803f003a004413c894f02fa394c21a84370aae13044838877234e054c0ef819b1cae166c2ca856d0d461b0435c8e590dde46a490786331caa04642fb81010eda26cc4ba417d84f2253c0228039008638ac094870709b600742258e570d6e3934672886d11fe12fc0be85251ca218d472c86b98bfa4f8235bca69283109e60228039008638ac094870709b629a400e800f10ea241467291a7098212fc72681d303be155c2918e570fc61a8c2d7817d0a4a20d435f8e51082a18d425086fc825f007409780570c1633a426d82790e0e502c490439787220b62141c875120a4f8a13dc055050109e609780570c161c1c67484db0072010c00e800f04ca221c44688ff128612fc39a85230a4a1e1471b93b31c8104be02b860b003a04bc98241838cd619b4360920e825f036c02b8ce9008600e409481311c62306c60b812d0012182c38384db14d20074132888d12861cdc39a87b703061f0c72186a30f0a390437386ed0e3e) (ReplayFast.packedGroup 6 0x12d26ddcced069a37e225ac5c10b7e2cac59984b5167133f640687fb0d261bdc06e842717da314c67e844d1ba2339c02086db27b2365c2758b2a9a5b08042d54c8b9916237267ec42717da144c226845f1b2d192632488829483290428a845f1746365a67cc62900960a941404cc79b92106c6964a41840216f42df8515148132ce34282d898a714245a44bf98c52189c5fbccd30836338a5f6ccb717da111c6574bed97ee2fb2511c5bd0b7e14445118ba297ef20343fd85bd0b8636ea5f6c4411975109e2138cf8937317042e186290c4e326c20d8cb290d729ec2c08bc6884f26e44358427089603746ef8bf70f0a2fb25fbc7fb10121e525f6cddf1ad6374427389c38b7a17042df8bc1178e2eec5d9938d0b0205a453d48fd8b82170c31486271a32106c6db45cb91fa11ca2e4c5e70bc633f225cc4b9080620f22aec5c10b8618a4313855b9a22106c6c94471998e04c44e14427937221ac06e87fb10121e546f88d971b661e14238855b1a22109c2de85c10b7e2fb45fb8545035e28fa213c6290f0a13cc2fe85591b3e2d2462984270e0214a22adcdb30f0a301c2e085c3083611bc6c9452991064aa2237c5bd0b8216d42df85c308dd11c606e8db30f0a13cc60388090ff61e542de85c10b6a16fc2e18c35003e2fe4688841b1b2611be5d48bc717822eec238846f0b9617242ae855b0a52149c8f84bf99b661e142fe8629054a012c3298937126a216c4a1807717c22fe428c4df188ba26e26dac29f23b52f4e01a81af056a29fe02e8090944f17042e18d3108363732213c5bd0b82170c2138bd517a616042a28a7f02d2289a629c5c10b7e314a5fcc5c10b7e04ec26c87010e6926e643580dd0b8216fc6e98e05013e17f45fc84db1b6a26e46d18df11bda481c6b287090f0a4a726f8cdd310d6027c5fc80dd1c0a36d48e389b981ba38142fe87fb101235ac6f687950f0a375c2de85c10b7e170c6f385251b82106c5d68d25188a012c1528653125e24dc41e885b097226e403b4de78b8216fc2e18bed083e2f4a6dac4db1bae0004002802b003e368c6228d6b175a37b46e087070a4a36d25fccdd31bce2fe4021928e9bcf11347004dd78b82170c31486271ad3349420d8dc090d733e48b8886b1ad22fe26d5c0490b82170c20a4d69889621ae4358dd299f3330c2258cb6998f15641644c8b908619325fcc4471b4521ae22e8d968733111c6d740dd97f236ac1cc8cf90c1a0374645802b10d6136c9fc439986860e62626c5bf0b8647ea06ecbf91b5621ac1cc80dd0b7a16fc2e18d691bfa145466381a1189a47ec6eb843b1b8a379a6f2c83f11fe12fc25e85e5083e101a6d0c5bd0b7e1f742d74d6997f237946d54bf990d60e6406e8517198e06849ff8c4c97c32f742de85c117be15145f34bdd8b7a17045e8c54f17b92e8e5bb85bd043a08942df9171174521ae1cc886b1b562f448b88cc697a30e644358dab0c3a03740d083fd1899288e3f085a890d70e646048df109be21aa489c0550c5e102a435c0dd0b7a17043efcbab0a8a2eba1ccc5bd0b8216fc70683991b5636843048a231bae382422184471bfa322c43587df0b5616a40e981ff0f6e331c01788c91be2481c9288d690e022f82464c707145a469a435c0dd1192313443583991b562324626802509b636846eb84471916110c6fe8e0d0c1203742de85bf0a1207fc6f885af0e0e1edc1f988df12861cbc2a3854f17a123261cc8dab1b42375c21d8de70b8616f42238dc519150e662de85bf0b860e646f38bf9191647ec6eb89131c1211246fe8e37119231346e2c10f0955244e2e185bf17f2322c8fd8dd70c324cf49d48c4d122623246fe4bf981ba2fe46eb844d089638246fe8e690c32331c9d481a118992fe62df85c3144a248c2188e090bda11849d48dfd119231321cccbf91916110422c839897f303743fd85c1101216fc2e191fb1bae10fc21e8e091bfa4cf428288c90f2a2fe46f88c4d083e2eb46e2852517a2153c5e94dbb895638ec2544a3d8bda4ea24e1c903108d244e06e8bf9034215646638d6b1be1232606e851310d706846634711822a12aa2b0c1d313850e6651e8dd6809f1c2443b8609122a049c39b8735046606e4388831d0636161c2b083b702fe243c48988bd119221ac9c0804f07312fe606e87fb0b7a170440485bf0f2a2da44dc8bec96d316f42e085bf0a8e46c206ecdbb1bae2da406e84451b552f9602f92108fbf140c27587df198d03762de85bf17f22f942d485ab1c92037271bc8030ff616f42df85a90b56360e10187e697cb2fe47528df11b0638345b486931b76375c40187fb0b7e37f43f284e70ab21f045f24bf99d4a37c46c18e0d16d21a4c6dd8dd71c6e200c3fd85bd101216fc3ca80dd0a2637f43f285590f822fec2a18bf881bb3a946f880dd1c6e08ac10e81b30a4a2eb46e24ea596d236ec6eb8ea50a0a11246fe4ea58b7e170426992510bde4f426c1cd831be239462858c089b07037471b822b043a14946e28bad22e206ca5d6c5c10b8622e25b4ce091b06322c5b48617175a466c6d54bad96d22eb46dd8dd701ba38dc115821d1ca206cc7528507088637f2752c5c10b863a946f84e519ca22eb25b4cbad01ba05bc5b44f3fa366237a5b4ce0d1e7e37f45b48dab0c122eb426d85c10b7e331c7d49207252e35a27d4cf3f1bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x34546ab8cfd9406313a677c02d101a08bc0d08c69175a00e468a8d7b056a01749728cd7003626cc05588ee999715741a193fb1745331e0ff85aa997b189c31484db198e289c6048cbd18e2137c2ae4cc78c4e18a432284e109e613ec6388dd718a60e6265ec4db0c4e18a43228c0918e2138c26e83371bae2ddc4d94cab80624882653c0312539327e6ab841b1a15325e9e593e098e317042e18d21083636f2634c5c10b8630e420d8c26936717042e189b298af0bd49b14c4f856a494a5fcc89310a92fb614f82ab184d2f662fa85ef0d552e8e2e085c317f12cce16f8952964302ac16b4a41907e33ba463c85d11d91a461a283988a53143c5a44423855203721ccc2e3066e037462e8c970732332c21186010a5232bc018869111c6224448846918b7e301465b83f30886136c60c8cc28a53185c8cd4423999e0cdc62e8399199603741718c970c02290465780310a5217bc348842307e51a4626d84eb24a232fa294cc970062333c34885bf180a32dc30085c10a520fcc22184db09d6330c65f88c7240e0d3a294c5bf180a32dc30089b911b6237444188430cfa14a464f4a41866e31741cc8ea71995289630082a91b7d14a630089b90d0a0aa4627442391c622448de439985c6325c2948399199e1a4406e89b90c022214421833718ba289465d842301ba0b8c64b8601137216f42e184af0f0a1b443264a258a5226e46678691110a210c36c8c9487330cdc62e83990bda1874657896d088a32da4b6c5bf0b8602b421c45298cee19e465b8c37193d108e4dc810f01b6306a1ccc33718ba0e648cd8cae873316fc2e1844523f632da171c34306820b8c01e839901ba200c112852919964acc19d837f065a0aec1c38cab0756306c2119177195d108e14c8ccf004a1e1434885fd0b7a16fc94e926109b6108c2d445298d260d042e182e30b7e333c8fd8cb701ba1fec40487950f0a0cec29446918b8216fc38387090cf732fc9038ca68a53332c66788030ff616fc2e18cab0fce1f0c5ec841f17f5108e2fe89b90f6e169c398933d129619ec65742e387320cdc06e8c5d05c6323c2fd842318f20d346498c570d221e1436d85288d230d3464980dd084631e46298c830ff6170440487950f0a14942708bde88470b8c64780dd0846170c2e0841b18ca25b42fd8c531906315c2708691129228943c2872e944b16f42df87b70f8616b41008c7092db18a42fd84db0a2a324c3c28c570d2224bc34ac94919791a4631485fb1106109c33b8c69186e31f2294c62718a6320c26d85250c9a24bc41f88ff0b92220a171c2e31cd231d2213c5fb2811108e1a68c9287330d0c19d83370682333c62e803d1986200c10e8225041232ac06780ab193e0eb41968ca710061fec2de821d044a16fc1d887c5072608243f48690866f0e644918423066e0e6406e84270a5211846614529999e1e1461b8c9f0cf226e42fd896d09b61a542828cbf0e0e14a2440c4f707e5109e1cc8423066e109c440896d944a1a52440c5110d2921962838c088d2b117c65744278846109c661464f808a0fea213c461066d108e19b842307320d04213846119e1109e213845f19bd12e634a864c866f108c1cc80bb01ba332c68084b90bfe0cdc6d744b981ba0e6466584231a022fa46fa864f017616fc2e184310ce60cdc6d7802b0972236c1f984eb19f90cde2df85c3086217b461b92b7066d1ad616f82c6866f38046a188030ff616f410e82250b7e0d3470887e5068e0cdc1d68d8b041635b41c987c50d21193e2e085c30c52189c66344b991061c4c3838d6d0672384225ac04b12d9109e2898a2488470e644918399101a1fec2de85c30dee108c6658459095232ea211c80d0ff61bdc06e8423084e289425a8e0108ba36ba25ac45f08c2368a213cdf1110e00a42e085bf0b862fa42198431012e005433985f12422109c36d8b3316722c942308ded09723702213c8910c0238046fa8dc908ba189c6d788810a2e1c1c7084423901a1fec37b80dd0846144c40687fb0dee16f42e184a9101a1fec37b80bb045e16f410e85c3023645646f4845f1b35108e6f8888b127a223c43280290c0216f42df85c3086616ac2d48431012e074c3db8673018203d408084af0d6a37a21ccc0dd084e2fb425a86010052108c6f88b210c9e376c52088030ff634ac3f38ba3073129062de85bf1a59193e06e86011be2222442182a90db6113447e8a410c9e377a590c88f11c2136c28983f31b2e11346d7442381ba37c444689431a5e39a43008c530b7a16fc6ce85a90f6e108c2238dd11bbe1c1c2758736884737c444386010b7e170c6cb8d9f0aba36cc3838883084610845904d2f81ba136c28a8d2e8c9f1e143274d2f9cd200a43008d2f07e639264718dfd912237c601489109a5f00a4300855d1b660aa43c28d2e9b7712a46cd44b5884e2fb425a802b1be200ac00e8dbb1bfa00ac2268d969bfb144c9ed844d19cd36ee7528d00896b109c5f68c5301ba12d46dd8dfd1bea3404383804109c23924752cdaf0a264f62724c7850bfa4a7271dc4a91b9d3836098831c9c1311ac4894dfd884e2fb46f884470682339a6f8ce690682337a6ddc42717da12d46dd8df11b3a377a6f8c4471cd236746d94dbb9a0233f61a68e10896b2fb421380dd101a1fec34986f719fa12d428a844d1bbd12d66298dbb0db6) (ReplayFast.packedGroup 6 0x142c3ca450f8b8216fc2e18337073231946b58c4d1a4234642928e2d174903661a485290ff6202432285ff10d603641cc85c91a422d24629850f09b634943ca855b1385172629284df07e6236c41f88ff0b92220c38387131a620ce468540d98c8a21ac2ff8349180614a42de85c10b6a170c1fe83f311b6238c46f88dd107e23fc43b89431212210c3ad8d2511fa1fac6908525097e12f45d28bb7081a1c2c3cf80d900a622c40a7923d0f0e06e411c821310a224a448b846d0b991fae2e085bf240e21943f548fd8b8216fc09481271a42481c68548b1869214a42de85c10b8619144ba864d0da222c45d28bb7092e12a468e48b18ff616f440485251e52348443287948eb716f42e085bf0eb62ed42be8bb68eb715ec322886b069217fc1fe83f311be250c0a483f10b7a17042df85251a42481c3ad8d0b0a42049c934874f1e5121ae017803105c6334a3adc5c10b7e19149038b491812342c3ad83988fd7342c3adcd171a611ade99e8e368cfb06843f5446f80720ff40a487fb0b7a170410e8225101216fc322867d1a4a11bc68c8c4d18ca081c0ef8a7314ea29e453b85430afe21ac53e87470f2919f61a487fb0b82202432285ad0f2a156c5d98bbb0a0a149469045ad8c3a14441ff446f8692300c0a485c1043a0894692846f1a6218742d686b718ca081c69081df0a4a29d2237c7fb1012191439487850f2a11ba2d6cc4d1a3217042df8b770c3a349435b8d210a4a15645da455b8f0a34c21fec3fd0ab613e427d8db28ab7138c1fe84db181213e46cf441b8c3e2fea1fec34907fa188426d85ef24a218742d686191c6e4cd433e43fd89b60ff426d83490b8216fc20d855b22a219f49e884d28cfb19f462084ef1446316233ec1491d9619f42718cec8cfb180415581a11876215c44491c08b5b16b470284ef1bd916b628084e91bf1156e26d855b181213d427d8e048ab713d42718dec8837136c92d4397840a1f9c2d643499162280c20d85ff0ab601142fc83ff083617f451385ff0ab619144588a0305c605241cb8c690456170410e85c30a2206cc6b481a10a2205241a4441b8836289c33e88fd09b619144588a0305c626e41cb8c690042068464b441b9162280c51f88fd072e31a432282e3029208ac2e0821d0b8614440d981a10eb6106c6e083498b7a087411285bf06911d6e1cb8c690c8a22c450182e311fa28fc0d08149043a08ac0d985110b7a08942df8d2506930d243aa82090eb528fe2ad88fd09b60e5c63486451162280c17189b9034249a247ec6451162280c51f88fd05c528fe32288b114060b8c0a4839718d208ac10e81b30342284a501c5c10b862fda458c39718d2008c30091c11406289c1cb8c69055618042948889108622c2501c6450d2223f41cb8c69055626e401186011971156e2e085c30ab526e60948127147e31c43928a029367467c67748fd89b613ec27189b8872f2eb41cb8db911fa17c42f585bf0b86327c08789b308624ea46db84471b25327e5d683971b722e1e2de85c309550e5e5d68397170e0d0c6714b878dc614a430082a9285d28fe2e085bf024204a426c8c70872f289c33e8bad072d19f62e085bf0e0e1c24638920714050e5e68a805d144e17f447e85f10a52191451f8b87066e0e644d9803512da36dc441867d1a7602ac00d812102720e5c5014b87993e338c513802d0bfa0aa45c38262994f0f4c0664a3f8bfa25249f08a3e993f345447e85eb17f70ac4543c03704d923f647e8a8714052f9601980ab23952e8e2778734872f02ac4578883063a19cc1cb48fd97ca34546278a3f1746338c1a18a270bfa345438488fd115e25249f04ba3947e049c1a88d15056a01742e085bf0c0200b41548263112a221c4478a27115e21d447e87010e2631c460484d909b6004c0a9819b012128fe68a864517a60e62501c5c10b86327a4dcca27181231c247ec35106ba355c093831a8abb00bc1f988db115e049c18d938124d114a631386290c8a32f42948a2711fa15744dc8ca705c62e8a47ec8fd0c4e18a42948a270f0a202432287fb0f2a32f450182e307322e8c51f838502de06bc56382ab18d128fe5188513147d280e47e86270c5214a45138785101219143fd8795197a18940a48a0317f628fc2828a30947f16fc51f85bd148a15f46eb4bfb845608740d9838506de2eb49298d14940723f431386290a52289c3c28cbd0bba179439a894f10ea31c4094896919de054c6348ba3004e188415d91fd136523f631386290c4a23f40d08a0318d22a1e5d68d15056a01745b548fd8c52189c6658c71101219143fd85290f2a32f45f08a270f0a200c2df833705c60e644d98ba3067a05d4653855d0a2631346eb87e911fa1564543859317f5329e3c285dd0bca329a665c6270c5214a45138785197a17742f285c10b7e19149038a0305c60e645d18d6b194e1572501c6270c5214a45138785197a17742f28735129222bc31281a118d22eb468a8d57189e049c50149b98f0a17742f291b88a5332f431386290bba179431285c10b7e332c63892070a52302428587191372157426c802f0242005c1f992692422236c0d08d151872355c4578cfc99df00b40a94ccb999612cc65e86270c5217742f28625045608941a1834506620cfc5d189b9028e00b40948cef02a621b48ce88af111a098c1558c69175a)) (q (ReplayFast.packedGroup 6 0x236c4578d6b152515763848503005e47743bd934d0ab93a9602f84168f03477418e831b0e6e1e043ae855d0f3a4d326c5d00110021fe454f8d7b85460ab47ed8d7b1b161d143f34e378e12049c18e4e2d8bda0cb468e4d6b86823e54400880d0ff20a8c1568d6b208937d640087f919ae2d141bf833116160eac1dc81c314b5379e3fc8cd7066234726ebc2dd05d2254c7f24dbf88fa46ea694c5ed0bd634a26ceceef1ea636740ee8a4a9b6f0cb41d54d9da52a2a4493b83b502264a7c5474d8b8bda17ac72d805d25ca2dac1748d1d1fea3f941c98af90c962bea6bdc5ed0bd61fe472d805d25ca2dac1748d1d1fea3f9466b8d0307260c1c5784d6d849204526b5ce9100ba31c45b583512112350e093846e818f191440087f90c3e00f419683a9075602ac10a81c3018e0fbc0878d3b05460ab491d93cf1cc934ee5518a4b07722a42698c305161534be638810f06de497a696c2e91641335e5a28af919ae0ed494a8b0a93a3012c46d88e311ba224c42e884313a134ae18186509477200445a83a907560b5c0e786cd147534a617482931a47005416b4d1d90020ea41d582e901660b5a689c35d18e1342e17482d49a070fbc94a8cd7061209544bb8987076e266a67ec2150755339617e8b1a99af296c4198b4499a717bc2f5835d16d6005c1944ccb837e051a4e1c0231385232627788c8858b1c4c1624cbd8052344a554c029155132e64009366995717fc6554c9f854e340a64bc02919ad2dd63018b7481b717ec06d4c71a742495a632c4f7169123f693788fc986300a41304c278bfe4a9a13cc3e304f1300e0138ce497ff0f7c6914bfb8a9e4e125fbc0df26292fce0de92ee8cfb136c33e46ad80621ab243dc3b710f52fbe11c930297d720ac4b148d9904a23624e2c0371389219e07391e281b30364694449586fe0f52120c49501aa09044aa886702092f6e36d8a9e8b9313bc2e44bb5813a19e41664b498c120fca542c567086d2a0e97982d294f31dd49a94a778c6218cc40843598eba0d62539c0ab014e23ba23ac5cd11f211d2522c019002604440fc80c8947f201c40087271c7d28ee3438438946f0b040494a358c72105a513c0630461288612480e30461285e1858afe94070aec04949c786e20e1c14849c5857e480a4e1c29d1373275403849758b86039c118495d92ba116c22290de92bb434c22490ce91fb28ec5228a3b0a822fca458c6c50bed21ae12c93568fd702d42b784368f3f02ac16c47878ff220043f2475b904e1e52387c24f12ba23cc2df93408e17095c253811a8d2306d411092d08cfb138c27d84f91b6630246cf45c9805a23222accddf186e351a237c7090635106e20d8e510ab211bc5118dec88df15641a4846f083614a432285250c3a08ac2e0821d044a288c8b88399040e17249d481b3188a06844e245c9990e009c05f85c9275231122e4c04d0342103446380728ab30d24237841b0b7a170410e82250b7e15ec2ac852522e2081c2e4858d0b0a2faa2e4c5bd0b8216fc541857d150915662bd846f0836394430e821d044a191464183370292081c0a481df045616f410e85bf275206cc33e8c4088df106c30e93a90c8a106c1a48e5116ee45c41cc8559188200840d0821d045606cc30e85c90d2231346e889c70ef20d0c676846f0c02493a348c399045616f42e0821d0b7e4ea40d986911881156630e8e5116ee45c42e48399007e0ffc6268525275245c411585bd0b8208742df81b30ab230f4348c1a1146a15f451b45598b7a17042df855917d628d42c58b6917de1d1c6f345c98732313411585c1043a16fc2e18ded1ba614949d481b3188a068451a841f1441106e322841b0d2115fe47f84be8aa314949d8441b8662154420d83fd0bfe49a4090857f0252049c6b0457f8b8216fc2adc71909b1154606c855b00ba106c1fe83490bfe00bc1f988dd108617042df85510e321364009819b12ea024414c93b48aa3106c1fe83490bfe00bc1f988dd108615442a38525276a0d0c23745518aa2106c1fe83490b7a17045db85ff005e0fcc46e8843033e236c41f8529080e103402885c10b7e153c32686b3092e20842e6891711ee38b4239455188360ff41a485ff005e0fcc46e884311be24240a485c10b7e15ec28d8bdd276a0d0c2bf85510afa2f6a2bfc3490a4a11ba2adc41b07fa17fc01783f311c621dc0a485bd0b82156c2bf857b0b92146c3ef45c98b7e1c642e084d9024206840aa81e1067e30c22bfc55b0afe21940d08c448aff156c0a4821d045606cc1a4841b07fa17fc01783f311ba210c46d88ff107e16f42e081a1188214940948bb7047e100429485b510124e640d085450c9a31045ff8407097e1acc24b88210e161c3c49293428ab7052410e822b03660ff42de85c1142a284c50c874f2719106e1a4822b0b7a170410e85bf0ab605241fe841b186a06cc0d08a151426285c50c8525271a367c3a38865143e15fc6d1441b8ab617042df841b1b3e1c6426c85c90686337a2e4c12100260ff4300802d0b92036402e819b056a024220dc55b01b204a420d8cdf005a18041a4852507fa17045d5874f177625d42e4c2a9276d156e32286908a1f47ec6cb446f855233b2158c2b1011d03661a4822b0ff616f42e0821d1012191406c8d110a1e05241fe846f184e06cc0d08a1914262854292938d1a42) (q (ReplayFast.packedGroup 6 0x34ec5518a8b075a0eac3e286cd205a2a541978f530a062a5c8c8859d2032107c54d455da05e1cac3fc86af0aba3f6c57f922707de094412a86e5054228dc72d46e595462a744bc87bf0f8a487c24f891d128a1b922aec8010ff234a47f28aff07de08541d68d030ab9218e40087f90fce218c5a28cd7065a0eac10a81c307de296c1dc8b0a90c718547d4917310021fe418382fd0612218c82e82a11d8a0cb445083ef19fa340a450cad113121b340728b0105de22847a09191088e44ca450c10f092644f2431cfa90c2a1fe46948e2d20f2334c6818af10726431a395d0f30c2a4002238c2ff15bd10865488aa3076a2a3a063c0c7084211c2370c0e504920472210c6db0bda09a4210861d10c61d4c6fa4485890a40142268ee6890b117c2228ee888431cac32285ed10021fe43f38623168a33fc3e184850dc2406c2268ef1007e108460180ab0ef60b0a242c801204610fc22c901b1de222d401f8f27090a1082395c5ed0ff21cac30e88630ea6335a431cff908be11142288ee51ff63bec7fe472b8c8a20043fc88070fce335c67d44858d9a12149994471818e11c439548458156032a238c2690c3a402c80086450bde17b44008385068a1d5c3a983311ea637d47fa802f0dc640844228d1d14760ea41d58fdb0586406405981cf0386071c6df877b09ae16c48088eef205240b47a68055013e11c2422c127005e17b44318fdb0586344c6df90192022015442284471ddd21163bd879f012e3f9442288a11665218e15a8d0b1cb64f5c7f2472b818e09a4322862310c60b0c01c8fdb0c5240cc40087f90fce40042f785ed0bf20e1c1b6838506fe361463786e320421b846bd90191dde3624192832f1ea6077439583a114ba01fc0899255040a29441808a5494bb12b404686cd1a451cae1c88fe526d22e6452e872b14bd362699a88010ff20ea41d5834f042a02cc0e385130bae458c2584d858c8a188c01c8fdb206620043fc87e7200217bc66b86e32042344c6df93352032404426d80551af63bbc04f8d851ea60d3c01381dd065204846ec81549b0b05d43c292609af7043c3bd8d2d802a0232431c2690c8a188c15a8e5b133a408480085ed0bd60e1c1b68863072234741978f5300421b8480c8c031dde03f40ee809f0182217c44e8dd7246a0a5c6918fe49807200401f8d2d084126763718b1a90c740cc40087f90fce40042f785ed19ae1b8c810899d1dde007c07e8d0b1fca02746bd8329065e05147a9902903ba300c43180c0933b191431185ef0bda17ac400880d0ff2201c3cf803f1fca35ec1948019002e04f40a080cb052e04444ce4d7ba06640047fa83930f0a2bea6b5c21504420452697d11d226e111c7a24d138bda17ac23c92470d9e475421a4421875a4da40e580ce818f031c21086db153e0a8c15685ed0bd634bc689861d1ad6114421f84591fa2393c8028d851dcd35ae30e85ed0ea61fe46f38cd71fa23f5422286e11fa5344e400880d0ff21f9c5a28cd70f863f7472e8d131a3934be2f685eb1f9e393497286cd19fe18747fc845f088a3b947938ffa99ff19143fc880719f7400c3ca8c6f8f0a2d0a210c0c718de10843718d8a98df400440087f91af52fe6012804b19f22fe403a47bb83861e0619883aa884320043fc8a6108411dee087803301951b864008479116a10d22aeccd3151e0e4c7fa4421818e400440087f915463b2c6b58a8f07560cc43fc80c720023b2c4008aa31ad62a3c1d683ab1b161b8481086450c4640cc1f8832f0842396c6ce803918dd108655190010f8a1eec3fc8ecb100235ac54783ad08423bbc2ae80fd12f1157677790011ea60774525846784920812210cd291fb618a467f8cfb0bda17e435780bb0156119c16b88f105ba1b344928cf9152a464438191752032108444240c790021fe4310861f0fce031c371855d153e0a8c15684510ef62d1466b87c31c5a41323bdc5ed0bd6114422c843f1d0a40f47888d85219d157606386e30aba2a7c15188010ff2187c3f386210bda335c716904b0876437a2aec6e30682187c31085f921ae43d47ca802f0a061e041f9904511ba18a4151942c818f20043fc861f0fce18843bd86db0aba3ea45a28cd705461f0c716904d20ae117c0638efc8abb1dec40087f90c3e1f9c2ae4c6f815646da2aec6db0c4217b454f8b4505460ab42ae903d2086111422f90411df63bca2aec3411a5238b46698af907b61e7430f86210bf217ac2ae90d121b2419c83e8e850e1236fc9728d2f219a0b74788862724b9157630f85ed0bf21abc222845f1b1240e43de90dd1da231bc2ae8f00a1bb34bc77d8e869a5f200440687f91a5d40e678b90e51df711e47934d898bda17ac7448f1321ba361697286cd1e4d1e0631090d706823e5401785f90c3e43d428183f311be250c46d88af1b123614357826f1c5a334c8448709024e1e023bdc8010ff2187c3f386210bda1dec7d482a32072335c71690552096031c77d844721bf0cb451d9050a07320043fc861f0fce1dec7d482a30682188432590df20be3d6c19690392096456601785030e12477286fc8010ff2187c3f38fa9060e192c32288071c5a340c3ca8b0c9f5320043fc8aa31ad62a3c6db8ecb954635ac547821503860fbc69d4d6b876a0edc548929514951dee31090d70bd6187c87a83411f2a00bc2fc850307e6) (ReplayFast.packedGroup 6 0x347454f4a6184d61b3a372c6e513e5249e016826084a320043fc8a60846b026412889971a5a1b3459280d50b7622843578fa914b608d41c0838313e62d0c715854f244e2cf2128c2511a5a1b344508309131a16ec14d86af07020e0c1b58d851a46261440d83dd0eba153c9c08995117a489c49383c1079e261c3ce855c9f5322843fc83db879a4a52128c2511f520f6a40ac7c715350f6e450838107060dac1e083cf153e34b436686af19a625e454a855d151e27345508a8d046a16ec06a881507b637d60db879d1be93ea612883cd1141094645087f9244e0fbc1288f53870634c654e89cd0a9e2a82669ccd3149534b66968a9f132e0bec56f48a191422a7c69889969e9b105c07682ee9e973bc403486cd14692fd62a28bf49e8f16544354f41815a032a777d00b1dde111c80c4efd8a8a2ee2778c0690525391e72382a31cb13b2e3c092bf019934ee0748d3a8e57207c11e872a99fb20043fc8cfc9cbb1b6c8844e5b9cba396a762c6cd0951397637186df1f91396e7dd86db1f713936254811c9c5b095c2544e2b87820f3c1e6836b15f22d1452d8aed07b606dc3ce88131beb1d740bf91f09bcf46541184d0d801e343204cc099163537662a189ec9baf26541848a9c9b7f151c5984d9d952e0c244c74d2d9a5a0bf418489829b17277c17e89cc9b1345b41404d7b85be4972696c97906062a2a44ccd2d0dbe2262696d02f0dc64082681c1a90a7133de23e8069082d33ce05481ed019d31de2568c2184a6465a60eca171315226636d901e90670044696477d86062b4a395d38126f20faa1a9ca1713ce02244c540c7860e2bfa04cc833018e0cfc19e832b01320dfc1e083cf07060dac1c08353139a0bf418489df04d625c21a9c66f0bda17e4400880d0ff2188c1a98c710efa1b7c36d901f20623fcc7ec8dbf26fa1cac384900f002a024c17e862f05b2043c7f1925d1dd91df68c48fdb06ab0a8c549435386a61b6c6bd8f5086a7362c7a94099818e20cc04c835505320b0415b838513ce17e41d8833d0132184c1a9877d1e9638ac7a3804b15fe0c2c58e854d18ed1df635783b1067e0cf419580990c260d4c44c86dd0342308460e8e5d1c9e140c57f823d07d6234458e854f0efa2c6458989250a421ee42d08b1e99af095c2f685eb01a2340a44cd00b20663d4c7fa8e5b1fb600bc281812700960684694815301ea21bc42b80708ceb040c63b4355818e20cc04c866f06a70e1c04dcaff060e2a4a04cc3b1067e0cf46c4832b0d5e33cc8178cf70c4640c47a88ff30dbe049c80f8d9d19ae0a641b6838506aa34a44f289e101ea0c044ef86cd13d219d415a8dbf021e3f648078eed00aa0d4c31780270502226443a884b029a113404d8099046e172a33ac2991cb20b0c01082e91fc619e44b4886d10de227442b93c105990d5614c902f0dbe407c818870919ee33cc2fc86af1af60ad46df8fd9201e0154317835515fe0c041408547113223ac8ec43558dba2c345778301047a0fac1aa828111a224948ba8675110935ee0d08e5899af36741958ff3067a3d4419f90310bf2203c400880d0ff2228468e80e519ae35ec1b7824f1bae31bc0d48c71046222d41ce80b325e5375e4508d1d01ca1b7c80f85ed0bd600fc77d9017089240ac10180cf002a02ac14a82ee99af335c093870903360e3c1a8831b115e252434d854d0e6d367619f82ea9b131b6c8198d890f0a2c726c5c1a11cb5362632282ea9b0b25c418489cc9af7273418389e49a7702ac1774d2993ca0c2c4b84d23a6a2266268ecd1d06020c1c5454d1d95220bf45684d13931e0c2c5814c6f98de342e11381149a07047407386ce99ff493403a4cfd8b421f9267dcaff06022b4a66bcb0d060e2a8252ecb0d13370c2c4cc48338676031a3ddc7bb06060c044c447bb95a20c2c4c14781840603323a9cb0f0616266a30fc13f09b10bae3fc88070f29031e06382eb10021fe452e86110c3e3ffc67d87bb16160fbc94a821514b61d4c3c088328f77187c3088fff0f761d4e3a98b448f7720043fc87b70772335c3dd8a5a99f7297467d861d0c3e1844804845f1dd933ee52e86110c3e1b7c80f861d201217b477d8445202d334e184897698df17b42f5880f1ad604544ba80e50d9d300e07e898a94bf0cbc1024a5d90021fe43f389449477017c699494596361a6c58f48a1914226241838978923b153c4ca48a186120c2c548486383860eaa395c69b15451576551830913350bae06382eb0c22187c81742eb9636031c39588010ff21f9c2ae826920664624805902f06fe2bfc15b83010616218c175902f056e3f6c1608e5b00960a6445042eb856e3f6c1608e5b00960a641b6838505d5228658f918920161cac1dc8a571cb617e440081c307560cbc7a9850318ed0bae72d88010ff21f9c2f785ed0bf20b543cf82d911420bac08a8011002a00641249255069e05e426d8c7690c724749b4886314a20ee4571491d914222d457183b5159d22d607282ee9143266c1da898690c70eb411082ee8abb20043fc87e7018e1cac407880d10c640cc2ae8b45153e335c4508b0b060a0be41dc899715be296c07293690492070c69482d104620eac7ed813d065e0a841028e5b018a4ce2450d22707de094459e89f30f7f0e0c372c54f168515768c4900b0e5620043fc855d07d20c1c1808ecb0842)))) (q (q (ReplayFast.packedGroup 6 0x4161c081048abb131c91c41058d861b343fc8b8b161e096491383b115822fac8f0886b0bb615ec2ca848f102a15744cb8b25168a296c59c823b00de03543cd80bf083e251c43481048abb0c242ae8cd3131a1f1c4c94815953e2a54551881514952b061c186c3159a2b042a68b8a961f0e0c3618b0f0d862e2c2a78acc971736144f94b0f9bae2cf2566cd2316852b066ce8b2a93074c4c47cc35b153922a64cc82ff15c11d7e4548ad2847f400c4ca4099847e0264361875f206508fe11f88f5870a2a4a454c2ff13151d7e1c0823e8ea3347454e423f93ce02644c1823f0d4222a433086f9094e123c3af86c10d862b043a88afe8fcb14e447a85328ea308f440087f916322c44412854b16261d443f2857b0b36173447c8b1695832b742a78eb2955f02bc16b48f991f22fda556cae315460be4587423f847e2c7a527c4911715246e1ef8ac1159a16ec4098e2b06d60f045278aad1bea2aba11fc09913064c4c04c823f1152198437c86170ff2201c3ca9029163922a604c86c306ae1d7e8148383163908fe814823f070e2c7211fc0990d8608fc1ab462d96420b5c057811488eb2a84586839585f22b821adcadd05f22c221abd033152508fe35785f901321b0c3609029091e08fa172c2a90536398211fc9e716322b4c5888b1d152616dc40b823f0b160f7c06f83770b9a11d4573891b122e05fc13888bd115223dc428835b06ae0b9423983950c5a1d7c5cc5029930602649899028a0732c642488b10a0672bfc811c2f915a53f567ea90228ec709c43ce8762a05b273417c89dea053279c2a78b18a047407c14d9052a0434b949554df581be08cc6fa4fd585520a8c7ea4fd9855a0a841538fd89307262c04c898305fe1b0c5694241817e0ee4120498393062bfa759c7f9100e3acc570501b8b3e4b6a80cc9df05fe2792801cb0905fe2b7275ac0bf14ad260e1bf8eb490b321647f2898905f2260a7f2c97910b3216418282fb15a13b160cb83689d6b0264549898b0d860bec5694eb38e8a1e52715c3cd049534764ca82fb15b9335e4b882fb13bd0bb6550899905f62b8204cc2ed0702335c04c89f299af0bb41c0809905da335c1bf8d8499af09ac1bf8d8a90f31f8c43c47bf9a764bca04cc09903260bb43df922719ae02623dfcd1d167a34743df82ec9a3b0bb41c18d1d1d660dfc6918e2b15393ace68e82ed06fe153c6914a9b8b022a6a715c3091239231e02693bd118e01d268ec09905da4dec0c94cff95260bf45694cd78fc621aa637c3d103251d8e1ee8763269a0612176c2ed1635285e2a78a9c9177168429042ed85da026a1a9d2cd03250bb660e88bb05da026430786170ff2201c0c9879504ae1fe41a98b1d0a9a175c2d08b1291eb064426b48bb8132185c30787f9100e1e5458e82ed1632153c1a942ed85da2c6a18fc31f0ec1208e80482a71d390bb6176809a88cb20948f488d885db2c6c17684650616262a232c2ed142e2622176cb1b124a026430d860f05860a1413786cd0c2e1fe440382ed19ae095c6378aff1622064c41184650f2a2c72232c0bb091e185c349838510021fe44f38fe5047a22fc45d88f511a20fac1d887e90af6165c232841f162d335e1768ec512490bb604c860f0c2e1fe44038795124a026430d860f05860bb49508cd719d72c644f3854f16391eee3dd899708e311c45854b719c56347458582f915bd249667d8b1a8eaf27944ef830113e51d2e67f8d7885d3462c0cc4235804633aa04ccb1b05d2400c11a8099124a0c0456987570e962c623abc38704ae1b342f58ea50112279c160825b0ff2201c58e85470a9a175c58a875716251d2e04489e705821fe44038b71163a152c3ca874b16252dc60448eb4924b2bfc1bf82348eaf1d5c29985050c450ba61748b1a8f731ee449242e9a0062dc424782e918de086412a8aff06022b4c3668e2c9cc70c0456e4b71a00608d404c811919ae398c58c849716221b340738ad3023a0c045b84881839e071c26b42e9813208d480182e9056e184c30888811d662b4a440c5ed200603d411a8299013217e440087f9116a1e7c440869b163e0f243f34881a0323b2474f803104c2223c4708880a033008c25a826120be412c44788e118c9398e174866319ae2c647318b1d06022b4c07292a11d6b153c4f342e985d23ace1808e629cdb04a425f4e6386fe2bfa5b8c25515fd0ba612d82c301ea0a64759811115a617b477d85eb19ee09bc2fc87f90d9a0ba45b886db1cc639b47558953113a221c130801d006200b474e8e4107f212a428985d69cc7008c1308887111e227442d8075009a41c44a9911e96e317b477d85f91d6a2dc47314eb580460984443888f113a216c03a804d20e6254c8904eb381ea2b4c12d82c3053217b42fc86cd050e0ba451a8eb3227a3ad48919011804631ac02691d0a017319c6bc5003846a2c6c1bf8c1c9ff700c41314d919b22221a7fac0170119398e73782e91cc53f964f3938115cd3f8e9f3888a96e33ab44a9889d16e13ace36d8eb320ee008c1308887113a254c793912884f718bc13d4ae5983a2c6a530c217232d1e1e1018786930b2b941858984846b08d45308fa89fbb14fc8ec4a6196362a4c17e8a610d9a2b4a530c5ed0bd629827ddc8ab111209827d4c09b163508de11b83b912a938b608a8e2d0231234e48688d29c57) (q (ReplayFast.packedGroup 6 0x27a62238fa293c3008c8e949df8046474412e49bd8a7225524c9c54d0a8e2eaa4c8ca13142a14fc50e41e7a70623544c1891b03cd263631c84129313085c685428b93122922035c015001e0a2c0c7806a9313283418089fe9307290c505830113f925569c793969153085c45444c78e36131a4a3cb6506022e7a43ec87d16c5246e7318bc4921b150c5ab48f98d0e10d246bc0e7095123565fe8ba106022d9a43ecbf106022e72434c0a9014e08c2431c38110b1214e031841690a302a4434481f8d120b5a40ec11501ca2dc23cdcea51a051d8e05982308ebf05ac0b380ce8d5f07a4067455f8a8628aa2aec215266d131e566851e88e3293c5c843d9803205e20f3c54f03cd0de610b885086af1b0c36441e78a9a2e5a069c3cf244d026e1e3832710c5026606983870136034c04c838d06ad026604c837907b2026c23889828133131c4f383d90d7e1b0435e8099100e15140f38b14898f034c04d8475205a0e0c4f244758a962c4a238c38301a50de604d855f15a5037e31c8cf681a7026c069837901be0e1423a4379898e034c4c4809b0ff21abc06f855d04a6258c2eb91970b2a0de4989835886f3123c56f8b71161611c45a28b3907be207c4cb85b90f360de42518aed164a1d7497b8bf68abb131c0698099100e1d7c35e86bf0ab91d7e06f80d3013616de1c28b708abf262c17d8a928abb2c642a185f70aba2c52263c0d3047a026c1ec931307d70e041ac43d993122c6a11ecb1d1626152458c40df8702034e06f898913e6034c04d823d2626131a11ec0d301be08f44c4931313e508f606f809b06fe264a06fcb1d01a61fe406f91e10d95037e06980df0d9608f4989809b06b31d7c57f423d9312026c04c87f915be2c2c2388a5b047a265c12b86c9128e2d141dc895511ae23ec2eb91970b2a123c2518b3917ee2c92188c5bb17e61e842c8417b96062b5c17f898e81bf034c3fc82590d96258c36580d31312026c04c837f16361af435f817b01be151c18840df8d7e1b044038b0f01bd0c464c88a9905f62b620bdc4a70d5619b437c40df8d7e1af404c85f681a7279c58e80d31312026c04c85b70a9e2cf447c8b0915ba037c52c86c1164616ec71f881f07b220043fc86af07a605ec3a092830fd22bdc59b857b17e61e8446787631251037e3608b2301be38fc11e881f07b220043fc8741102a2074575817f06221fa41d883c907d62bdc46b81b717fd0c463608b230b7615ec2cd8b370372107c43f8853121a22f42af835909660c4451f481d9c7e0c8c6698dbe902f21f41de4813a3fa09b401b81188b6f034c4c4809b01321abc2a78b3d161223e45a086bd0d82207c11e8e3f164616ec2db817b15ee0ed41f588d1270e1d8e3ae836d15d516de2dd8b09047a207c5a08add10021abc52c83b907d6235446b88d1117a0db4575817f0eba0d645ff9387062206d40dc8af7166e0ebc16b80b70af2132c40a417b83860f1c0bd440183960b5a069c0d326f6204c4fa89f1103a16dc04c898913e638fc04d89df0ff2034c12a83ef0d5e27dc1b589e1102a0dfc200832b19a627344f1876313d9204e0698813102e4dec5a3481790260dac5778b3f0b6e02644c48b431c7e026c57087f901a609541f786af102e152c596837f08020cac6698aa115f61d8c59a481381a6262404d80990a9e2cf41b5937b15d61b0459185bb1c7e2b743fc825507de1abc5a08813102a0dfc200832b19a6246c57b8763166122a6113811c90a3089c08d47518b4e134a069c09b01a60bb411f84c7a03225c2176c8a9161908fe2a7823e81a7026c069837f05d9034e04d80d306fe1d4224cc4c70a6d034e3fc83db102a153c06944018ff20f040bd8243842a0fba0bdc80107560c9c71f40d3903a16dc4c4809b013227cc4b889df137a1b0412180d31c7e27a424c8dd9098e05ec48b858d0b9905ee1ef86af100e23dc97689ef080221440bd853a902b20544fa8bfb167d205640a898d1651264e66b89cc9313262404d8cfa9313026c1bf8cfe930b19fc35249478eaa33f2495c8010ff228ca2c8c90d125507962c8887b076e06dc0f248b1860229423e3c02323a231aa364c67f0d4d164e36488b08477296c1dc8b4481371b0c04d8b1a83cf2c3c2fb409b81360e1c5c580990ff2079c12b823b0bae1f1c8f085a10d861b1c35386cd0b2649023e3c743128e1d4e58a8b1d0a7e2c4a2c9cb1f0d362bfc52b83b90b261d4c2ca91ed21de073c1ea475396221f1c52b4743963a279c365c54d162508ee13581e797161b0c36687f91326079c63b8d2883cf264c52e881b01321b2c36385f71716026c36187f90a9a151c68991e10d4e0db43a1898519fa05fc3a981e7131226444bb823d19a60ee418883eb26f20d620f3c69b061608ec5828a5519a602fc2c9832703ce2bc23b0c1c30ec127be40086af042206d40dc847313de1074267857899a7200440384c70e861c9a5c5cb8b1631307619d8db69717264c04d86c30d9a2e2c60e80e513ce093c0448e4c97172b0436386cb0d9a0264403854b0bee2c4c587c4c70a6e14cc0ca8416959b1c942fb4ac18a8a2c524c9c37f0135263640a8bfb13d5251e12780e50d961b3440787f9100e45ec98d85d71d4a105c08a800f002a21a60f780ce820b00cc048409b8d862c6c04d826b02091f1e58f87c7162d20562a6854913e1) (ReplayFast.packedGroup 6 0x38fc37e51b98c6a104a8d8c511103107360e691b0a1bf00cc86f51b7831a1ece12381b28af3095c2ea4487890e15e444d45778f5e17dc2168576839f073c3d983aaa36b18d49e351b38c221d628a9c61722a546c60e4801a8af3088424185789cc320ac73051a59b6e20428d0d3a9023146260e792ea8f5f1eac3d785f6a2ef182c27387c515d9357e6af8408a2e702d421b43d980220f62319c6330eda17da8b6c03f015a03228abd1df0a39454e34185f6a26f20bc72f5123802e05e2890c1ff12bd43f6284925892eb04344ba50eb8532097a86fc0ad00354376055801aa0f3029c056889aa0e720d42e941bb8ed248e2051c89d01460b3c0dd883c86371c4c18d456b8ad6135c269876d263541c630693e4a0bf007c03a5057910e31aa826c8ed112231aa67dc7c30c061a72232c24508c90ac601b805d0561164e39d87450b2533861f2876b10211c2e41a92cb094e1c2c8e6916701a229cc67d8ce0990302dc6405045831a1c3c9505041894a039404a8fd780d23f5a816c3d30fd940a632f86590bed406e8a982969faf190420b4717906e1b0c38b92a3244e0dac1bf83cf07822d7c7df8cb31fad40663b885388e2f489c1e087169fb30e7c9aa4f1f8d86025478f82f08e2f1b0c1c1837f20063f642f586370e2e3c7c04a50038be217b43364ff98c164eba6f3cde701293f6691386c306d60f047df82d91faf0bc447780ed05293efe00a80e9052a02527ddc7210e3a204229dc76d10221c8429d4f4b99aa464407488ee9e5b14149704f1f81d20b62186cfbb06193c7631b82948e2f0bc44778061056e18dc78d837705291c5638b871510213c6e15b9272875b47bc3d8868f07593c660af817125113bee41791cc9de3183c3334eb38ece1d942fb4e6387120e143374e618b42174a72fc7690f29395e41a86fc9c9b02ec1024e478492119c3f182069c7b00d404881c123592ace10380bb04e901ee3b4853880f301ec00080789303182448a8709145925ee1e393688e17039438542ff92f62aac4c082ff1565021e02f808723ed2636209898d154f18f4408497d94ee199a4bdc97d06160c044bd497d954e0c0c4be4e358f320bd4366898c9c1b006c944805d05e9156e290855b0a3537d60168263233e05326ecc98f16060c2c5954dd78be6214a396c5eb0e59372e02f808e9b7f1a2c21846a58d021a92331c7f50ffe1e5232ec6630cba47ca6dbc65f0cb247ca5b1c65b0cc247ca20dc41b01b9055e41786fc80e303f45b1807082a3055c00281509b3b18d43354d858c1e17c4340920f0cd11d2e02686db0bf60ab43a54211842211ca6acc129024e424a691d1690e1d34760108dca8b93182c2e44d138c0646d25bac02716e92d9e3748b6695df07fc5774a4f8f52293a24cc76d0931258e129896298cb00946324c318c0e30c235bcb770d6d026e3d6809a9a171e9c80d4d038c823bc267fc6871df5172e2dd85ca850704a41414adf8c1e35620c1c5c3030527ae4f58adf178e14f45dd4cfb8066043c67d463b8c763d2a67ec47d146918c6373863099f74b7c0674cd39e36334c2288459087e3c6267bc10f0df1335e009801701212ece01b8bde946328c45f34adf93d6152456f49eb975e2ecc2a18baa8fbf1f7c4f549ed8a7a152c4f64cd399a61104229910099a73c8c21d8f2c98ef1e145f84bff80be28d25fec1a9046125ae4b5928509f2137c7e14bfb8c1e1a9a5fcd2590b3e23525fbc61927512cb602e8b2c97eb13bc78e4bf3a07a3fe414f90d497e31824017850325361ce25efc61b04d92e2e072811496cb2e2c5b282ab053a416a5eac63b05212f4628293da959315045644ba1a2ae2c6a316c24f022a03943164b9f89262f525cec52110291b3e31c847d0d9d28be5178b08972f093c5c8c9890365264e4c98b0a9717397c72b829f1d7d2d9e30c86c896cb40ac1528fd696470b7c59142e59fb20b947234b63a39e09725a3c35d071d2cfe304903096730a9c4ef4b37849e06ca59ac12909da49a21aec35d069d2cc60118073239e0992596c63b05252ca614f8d3c964b00948ee4b23854a2fe2582c7070e1239ea57dcafb1c6a38f42758e4495f72bec28184ed1d792bee75084ef1d312be6384873695e300249344aef8076142446a4aed8e0e1cda575c34503652ad658e853f1629124655a8491157518c6318860f0cd52b7e29f8bb69387012c4e14741976e150450c425190021fe43f382510e8238fa56ccabf1576150c55c4a998e921d6a532c02f0a06477252fc3310fcd28263928a0894bb2bfc52b83b315e5293e1e483ac9327293c52d49919322264c5d98541177529667df84eb1f3d28be5178a5894632f7c2a28a30949f0ecc57c4a2f87662bda2afcbd124de157c5174401a4ea10047a74a49828a147a521c329069d28fe9ac85ae9473087c11380b922d128ce34384790861256e78f90fd12b6118422e91009457166495f4a1d82ea0832506c5a10fd1282e3a0834e9413051426b49ff806602324eac9d500ed27f63848e0c93f7110c22e8f2a93eb1f7496149f18fc64b0a4c1c1c314be0eaa4a3c25701ce128c08d47e58fca255246ac13b02f121f61da8a648517251c145887d1306150c51c428b928e23545fa828a928f251c43e89830a86282418089fa90fb153c2a3887c928f23541458545128d27be87586db21d1))) (q (ReplayFast.packedGroup 6 0x32f6854870d213d32b66688fee899b330c1fa84c100360124309861d0c42136c0a48459089a12cc05e8feb1fda10dc21a870d0aae11a465640bd8252009c4908cbd017a221a260ccc30c26187431085f90bd6136c013844d08c2133426090a71fd642ac692d0ad15d31c1c3c28ff88983005c0908149086e10d42ab81c908d2064420c8cad098242fc8648ae9214532b67f98fe91fde47443138525195a2402260c921110e223444488ff1286210c26090bb213a33c63c28627192d133628284cd086e42a266ed0ad150a4312668cff1150a3faa661ccc300260fe2661ccc31625053e43b885d029e02fc0394cc39986113423084fb09c6334466e8c87103242b266ec8192189334640c90be998717bc1fb4cb5a162429454290ae995b239c2034c97996a1ce2643c56709ad29a61fb933507f217b473e8e77002229a45428e7a98e71844309909a850b0a1417a4c57904e1bac8d24c458556404261bc2df176930ce16f8cf8983f170498b4c0f8be617bc3364c098e3e0ca25c3c2270a692e062908a850a3d2dae383812927912cfe1e98ae38492082252fc0d70542307a51ec21b045206ca4dbc57d083e1734995856290f321e491349af8f9e20424d2cbd524961bf23b1c2d3015e1d8a4b6c96d1e8a3c942288f36863704c418d496d92da114c22f914092db447422c910a85d30ba411848c58c0a17fc304914c912b17fc59f487b8be217b433448418bd610623a5c5f12739178e1f388350d862042214ce3f0ded0a06420828087fb11dc51d43d787c60ff46d683d7248e4f74639844d1b290f5e1fe8d3507ae10a46ba833d085235d46d6833b19ba486413a442987ce0f8c56783e115a220143fe83b1076a0e4c5718a5f1aa10ff61f1821b04460f9c1f083fd07624f5469a83d715a22b3c1c983b31aa229441978e4d04f9109e314865087fb035c1fe8c330542012c6ba93d507ae34d419d8cdd00460cf42f1827487fb4f541eb80d707ce0ff44e28cdd05360b04545440388ee10d21fecd7507fa0cec6ba93d507ae34d46688da719ba37c419f8887111a36c444e8943059a179c19e86b919590ff619d833d04e9084e67b89fe80a7084c622805319e20aec21384031c020ff40298cf123fa17b44b6843f1ba5109e0298cf10426311401b8bdf0426311402982bb19e1100e70083fd08b2321a109c05319e2084c17180211ad201b48f180dd0a520ff4247880d045e1fec10e85bf0b861bf408e86e3055a040c4d78075136e215442e883d127210a406d92151ba5084e2018da307fa114c1098c8688070ff42018c4d1246321c22c8e008807374c2018e01087e0ff2201cea7084637041fe846b043a08bc1fe848f0236321c2e1810113490ff66f1874b07fa368c0298cf108060b8c01780dd0a5217fc1f988db10f6349420d8e0523d20abc44a8dd3186e248c6a084271c0122560298cf1088e111464392b31c0121ee1fe8da3101a08bc2df85c304de21ec04b84331ba6111c22280a5190e380462b8d408e97014c678840305c60ff46d184db09ee13b43a58e0490f70ff46d1805319e2100c171802f23c620f46d580551b81100e1fe8da30806374c6269221190d1d2e6048dec8807014c678834300a633c419d83fd1b46200c3fd87e908061bbc0c943fd80a628a467841d581fa1d2a029c3fd00a607546d18c4d1ba616f42e18ea71c0210fc2548de2884717042e191b887fb014c0ea8da3007e47540ea8da32562014a0eac05307fa07542df85c3042647ec6f18dd30dde100e2228e0083ab0ff436881d5188a183406e84230a522df463543fd83aa31146b4860d0062014c2de85c30426378c25780f5054e474a109c5bf0b8610ec109439b8b7a170c08784ae83ab014c2de85c31b8a170c02985bf03aa084e8fd8dd283ab10ec6f14053990e084c6d1805308460a641cd83fd03aa19ac307845f1c01075602981d508450ff6643822f043a117c70086ef02350e6e5c385bd0b86341c6f14213a422311402993eb0845075631b829b1a49014e9088c450b7e170c9188da300a6374c51e843080a7484462292311b46014c30093eb01b9014e643809f242231149188da3175a37040148261111e07548f1884b00aa084c5b580531c09084e26d83fd274a03720ead3eb066d014e8f4802904c222344a1888f10ea221c47f889d013e303c2de85b50b86478c4258c972772055439b8ff900aa014c0288d810466075443f8213118a22fc2a79381112a359443d89c9246a37b46a084bf0736100c5c04b6b910e23fc4478bad1b8239446f685251986478c42584bf00920154389841b1a4a359431b82b916d5330e66183370a2e4e92918cc87088e374c910c45f2429487e2f691aea42b248c700521180da321c11785bd043a170c08a92111ba611042558de29ad317042e1804b009a35a2908c5bf0b86248c21884331c0217b4008845f07f6368a901c525277947b62de85c31b89355601d8d54a3c704a409391e2a3d31c2438391e39aca27246f651d5901a1fec8c386f6a3a33d247fb8fef239f04a427784c18e0e13028e6d1cd1f0e13ac7bf51cd8a0613b485f4d898c324fb22f1c09d0bbd07260e481468bbf178c2ef85dd1b120b322f1c2611b22221c2f1889d0599472630082ab27d136466c88260a38f20dc37b51c59a0603c47eb51c1838a09342cc8208a37b) (q (ReplayFast.packedGroup 6 0x424c2b3827f146617bc7dd871d0de6173c33391eb0b51028e22f800d212e2f4c07b81810145068e2b68dbe8303003422f844d211e118484a8d5307ae1164848863701ee0adc1fa818108be068a1fac45f0cda068e2708c72814712cc15b863708be1164006909107ae354c2309095089a423c0519273030319ac37986eb03021a2c3478ce1052a492c03088ee83031bac37986371d6617dc62b88110f563aa425085a88147003422f8e75014631ca07bc45f08b2003484883d71aa6118484a844d211e136c28a85092136424c301870701ee39d41fe908d0a4a0fd40d185ed0fd6060481b82b90807017401a92e514fe023c07291ac830318bc0c043f5801a117c226908f08b242441fe908d0c4a18dc81b8181889a117c006908f030211a48c88d7b20c1068e006845f08c242542849093089a423c22c909101ee39d41fe908d0a4a145484d870709b604cc2348bd3206e0606226845f001a423c3178055081e23b447488a7120630dc25d90610aae3202099c00d08be1134847845921220ff484683d71aa646447549061025a19b433586eb241d04b604e829905720afc81b8fe700aa0b7c01485de81ef117c0068461212a1424849851521361c1c26d84592122113484780f7211a347c23b863520c234cc7eb8413002a40dc29184330aae12ec48380fb914e30da07bc4db08c2117c00690950a12145484d90930e0e03dc1a08fe681ef117c0068d4f0259028e22f800d21261c1c6a784592122113484786150e1a3f9c096908c801b1184051800d01ee29ba006c461089a003405180fb1452100c6508f831f023d2493685110a0a136c7c38f7f0e0e04b6153812c81f729a407b8f8327d638c207bd1df0a26184c86040a3880600342268461014629a407b85fb1f0214442828f8706223dfa051c461089a00341fa8a29080603dc7a480a3080a3dfa07bc5fb22e229bc289850d218a0c4485c40a38806013400f800d08c23e046528ca1096614142b393db19023d247af809d0cf2311482b904d107a03ec07b80a3277a0604099887e825b1494026802908b211346188887111e20fc47f8c7b10b6103420484bf187601d4315812d034603dc2e54405a09a480a188c5250c4e1e1427087070622002420688e9107e239c4a1892f110a12e43974403801a1164226846107ea100c02b90b128023df2201cf792802427a1fad0a928023dea02bc70d08ee0fec007801126be105a006c459089a0034008805707ea0fec30990a121661c34855428185be0a021fac461089a1164661800d0022015c1fa84db004e28a41fd861d0806101438690b715d23fb2202c4db154a2ba47f44403804e34947f543f587f60fd4282909d215e1c3485343f5997a42c202bc3f51452015a188c7070c4e180c2928785097e240447f88430d29015e18886031986015c282800d09b611347f78feb02521c1c292814f016e12fc7258fdf12064fac33c85e90c4e3fca1fac3111986015c282800d0022136c4908887111a222447f89431086100c20381290e0e02f41fa8405097d101e8b790ba8807180c67843f58c061c1c34c8aec8623330c02b85050a22003426d844d08c242b46b790bf016e04a4292814f20ca3a0c9f593a9219217e431086271fee0fd41548c311af2194c44386d70da61dfc44e883f11fe4f0c203831109790fd66fe893880af0034008846100ae431430e83fa80af118466184db0c06015c20186210c263fc486089210c4e2234444894310861e1464b405788c2330c26d804d14523fc40d084cc801b330c26d8459089a11841fa85f100ae0034282850b215242c486281a10982427c02684cd14523fc2266c603099913064989182801b015c260800d1986118485c81a10a2242fc3018a29193e3fba006c05707ea17b42f88cc309b61134230800d07f6003c0a78aa5082e11dc85485112159053e0d08129004e01342928af50bca10340a788ec954b427c28890a2801b015c0d0812907ea330c26d8027089a1c1c5548aa51452003257ac1a10252009c0268525097e053c483400d9fd63fa43478fdf013a0032552c5ed0be228a41fd8feb1263003c265c477082d130602b8cc309b61164857812903422aa45148fec801b0134292800d120e12fa02bccc308c20fd42f684030a0a14449d48e7b00ae0fea201d3a91cf90fd6661846107ea100c9d484c11cfa141473d44c19452100c66184c10a0a11842268511217e180c0d08c9f19591306230844d08b2100c65a83f51986136c85490b9086e10d4265846908ee130484f44cd92422cc444780bf10ea0542260c04d0342009c2fb8625081623b443b885d00e602fc0a8440387ea330c26d8459089a11840948403215242c421b84352752155c23484771cfa427c02685250981100e661851102520fd426d845914520fec02b84031fda068455444039986136c2888a2907ea0fec02b84cd089a24c455290ad0806428a498cfeb08063fa2266c129089a013449880bd099a3faa498c04d215a133621b84350a4a155c23484c19abe12f21faccc309b6116422684610c3a184c1fa84c10036012426690ad216e432466e8437086a1c3485f855708d2428c094852515e9133666183f50982006c02486130c4211642268461099a32d46568921110e20fc498850521524304a128cbc9263184c85390bb086a1c3423489312139) (ReplayFast.packedGroup 6 0x4cc73a804b00d607248468d1f20c104ce006845f014640dc02081951be23f9c15d8132832b010415186db0c5217ec5be41338082003422f80a3206e0a8c36d844d211e116484880370266006c0478091030e0652099c00d08be40dc226908f009201640e490610d1e04cc8c841c9854630dc16f889f22ea45fa0cac3d702161c3c64084330302418423b886705be2aaa051c0410bf6113422f800d211e116484883d7017a423436d806b1cea017415a80f701463f9c01b82b114fe0654085870e814737c415480a2832b45a453f412d8462044c0d8809281ef10dc0c08c90814702f4846809d8c4e2df2035c01f03a90106006845f089a423c22c9091013a40dc2309095212e01040518637056e01ac00a80b705260264477406b88be003484b8041013a40dc226908f08b2424415b8461212a028c1eb8d53017603dc02e806b022a17441a6812d241e053e345856d086d04b6801866f094a10d207bc45f001a425c020809d206e1134847845921220adc2309095014618dc1eb8d5301760a4c14a81810ace15b42b7814f232a0724118801b02261744023834d0c2a483c93940bd88ee3f5a035c00d08be027481b9097056e01ac006845f013a40dc034908d009211348478461212a116484890970082028c31b8f7707ae354c14881810ace15b42b780f7212611e4216812d09621bcc40881830cda18546398fe709de02f20c1c65f1d650606640928b086501ae006845f013a40dc034805d089a423c230909508b2424484b8041014618dc1eb806b029e10cc21b85ed0d16060a0a7c45f001a11348478461212a116484890970082027481b80a31eee0f5c6a985670ada15bc84980f708f211dc846812d09621bcc1b18810825b18dc1eb8d530b9e1744408823109c60d9c0a786ff057239d207bc56f0ada18dc8c888f9095a12ac47786f30ba2406c40883670461028e7bb80bb0442089c03080b108f603ec6998567211a424c0a3801b014612ac2ca85990a6a14942718a81017e26c2051c0610c6e039408582930566011a04ec00d08be01047bb802708b242442309095089a423c07b80b108f603ec21a91910ace17c48308d5910a602748468055014503de22f800d04de04b407b9061089a423c34780b70267461416b40f788be11640069091089a423c096847908d203dc84680550c5e01047bb8027212e0f5c6a98461212a02740c086f3186e2294475884b081e04846ac85230ace04ca0c0c09d08be11640069091089a423c096847908d203dc84680550c5e01047bb8027212e0f5c6a98461212a30dc16f88a5113e23ac4259175081e04846ac827b0a46159c14c84d90cde1e4c7dd41339f761362096c45f08b2003484880f7211a04cc256844d211e4644830809d00aa01047bb8027212e0f5c6a98461212a02ec7168c37025a2294337884b1ab2159c5198dbf241d04ce006845f089a423c8c89061013a01540208f77004e425c22c909107ae354c23090950dd630dc16f88a5113e212c8ba8d5904f6159c14c84311b7e483c80140f7801a117c0208f77004e425c22c909108c24254226908f1a3e11dc69990610092005404e84330ace3564051c84b114a30da020c45f001a425c22c9091089a423c05190370402010407b908d08ee34cc00a843281f702c423d843281ef003422f8201206e118422f800d212a116484883d71aa6113484780f70b9e0104519818121261494640906123b203ec4764041801a117c22c909108c242542e885cf01ee0f5c6a9844d211e159c2b6856f0b2e1664849813308d211dc23d908d231608c431780550a4a069c207817911da010444888731fcd04ce22f800d1aa60f5c53b909301ee0524226908f23220ebc0ca908d00aa149413f8227016214d421a85ed026639d400f91d917562dec53a8bbd11da02fc0f2885d046601ca13fcd5307ae06548c5823104fe069c0bc83d91322003c47c8ce105d109fe299917b0ed21d0a0caca77131a34cc429819504610806006845f206e116484883d71aa6118484a844d211e08042b6834d241e117c0068461212a113484790370402159c849856d01ee116484883d71aa609fc53b83f508d211dc23d842d085e423431780550a4a103c47688a711221014337897d053218546188fe6880b003422f9037012a30dc16b906087eb117c22c800d212211348479191095212ac83086d101ea0b7c61b889f11560c3c14c829b0cda18547f3434d8dd611e4254427f8fee1bcc25484770a6627aa100c0f708be1164006909108c24254226908f190216a4830867907ea080437987d50952426c23484770c0642343178055069a424c13f85f30bde199a1a6d08d0e0e1012100c00d08be11348478c8120c219e4230909501ee16ac10085a908b2424451983d71aa60604849834d10221f2c6df909b08d211dc3018707211a18bc02a8405910a1494473840e869b117c00686930ffe1f9c1a68fe705be48621fac46108be003484a80f70b5608042d48693104e0fd43ff87890fcd0fd622f800d089a423c23090951aa60f5c07b8459212228cc2d488270302424c64090610cf202742d581d310221a2c3e58dbf086e426c23b847b002a180c383908d18ae197431784b1110603d471e885f1cea007c06041819f7609fa051c45f001a425c07b845921220f5c6a98461212a113484786370146)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c0828947060e09ac4f28b090a9e2bfc1bb8b1c817b1c6425c858f0126017c0828091007200d466b937f036a1e648b281970f2e14dc7eb89470c7619048e283e7175a017c07b8231023602f4267895b03e23224283835c899f20dc4ad40f784d614dc4a383e7042a044c124889b01ee20dc9ac84cf0aee15c4311874d107515c6408857108e11c660da84b922ca1e5c31d83e7175a1c640c988eb8fae1f344084837947e16ca38cc1b509724714320879922ca065c3cb85370c56163c049805f020a024401c803506e214847eb8947102918ae38c861710a5163e25c879922ca065c3cb81b51fae4a2c31d91c5175a14dc2c08375114116061f3824f010608c409f80b31c1912e60da83e7175a017c9a38a3505ea088410c80e5257a00cc01c84b90b0212b42c745c59ffe0a8c7e7458f88a63f520dac1b510c6024a238cfbb09ad0d6e41a92be8377129437c41b586b617140da81bb1a62017c0da8091006e00e4082858f1a0612e42c0847108be18aa238c1b5037602641ad85c508e240ca3cbc63d0eea4f1a238c05f012200e401a810507c2095423887f70c7a0fbc9e3852b067e133628f881488e309545d684710f2e13342f58ea501ce046c25281928f2f2eb444f8837032513363558471905a26bc911435b80be06d40488037007204142c78d030f2e16041ad84170bd617cc58c847119ca2b4a1adcd030972039c4a384cd023609541ad44cd88ee111c266479780be06d40828797128e2a723cbc7971539239e3e78b5e8f2f06d402f84170be218f42f985eb037602642c78d03175a11c443f83e110722044913937b07821ed47a3874288e3129c41a91bc86f3251c69841b595a62a4c17e8b1b036a163c5d6805f114a0de408584a5237622e420b863d08e240cc55844718be60f8441b9293102211c43e7842888e30634041824f102245ec387922b11ce475a1bcc8a5049e163c37c86fd0ffa0de407382b311d6046a1bcc8a50b1e1bf441a92fb036a340c55884710df22ecc7ea41b58b1e06d41bc88a50a93129c72b43799a060fa443f41b58a92017c47688a506f2163c37e84a5082e18f445c818d0dee042c247824f175a09144128a9305f223e48bd870f102206d43cb8b53136e2d6247cc0d705460a6c5d98cf491db0fa45b8437987d2340c1bc887e872b039c252811a86f3163c47688290ffa020c127805f06f21be408584a51172105c8dd93a9031a45ec2f8870f263a10c42d7895a86f3093c0dd858f11da1bc408d80e71172020c4e783790fee14dc26488f9072a15265ad82f915750e562a48395157d23e655b82f916a923b667b81070ffa1fdc041824f175a017c47682b311720634434801b027e48e2476c1070ffa23ae0568c050106348a2c7c1bb00be19bc31a8a3b200622949e3866d01ce0acc25291670ffa20d441b858f020a41148f7458f81ce046c12790331a6108e62c78239129909fe31e8769278d06ee0dd827e91d315a43da41bb870606ea453c581099a111c25cc8a7053612e2453cef905523b8a0ddc1bb094a129c1c488a691cf45ec40881cb2455229e4178a3b1172229c455c74f1cbd229e8198a9d139a152c54b41bb837609fe1c18b708377017c41788a50dfa459c37d863514764f1c07382b30d0609fc12781bb023630149fb84cf0ae615da452c6c117fd09fe417810506f2046c814827f04361c8460f489f8cfe1a04408487f90fe2dc2442c719069d12f625e83ee90ff228442fc0990699101e361840690a749042fb868511dd1cfe3418b810c2e454c39f86aa8e4f1fd4393484b8cfe1a1496747aba68e23e43d547cb838a1ed23d5d19105e11d1638c84d68e771cec3a285f68f271e4c3718e5c8f27441c36f91188dcb1b9459e4789961a266c5a1477f8efe3e2427b8f968eff13e427d90d88e5f456c4f746d79f4a13cc7cf469989f213dc7e6469585be3bfa32ec05f006643722efc4510bbd18ae31582a305523f6a315d02f053641722f4c6db20a9177e21f90fe8b9716cc2d785938ace147a1fac68507e916062c08fd1054640222c0c2a905364122266c4cd05520a6c82744cda02e0a8c7e944c18c12318a25cc2a31dd911e64ab84b908f112f610c82f489730bec17c89a288f326841828b4e885f0aa4655442d8a4612fa207c6f901321aac203c8290df9075e53980ce824b075c0928154833b1fdc40386fc824706740918cee8507138c141440587262bf416743f599660b5405782f486cf1834621434d81ca0bd2174cce907f10ace07386c1094a226a13fc7690a6d080611c85810b9907260e4875a83cb1a143cf41d5a652128410c889b0d0646620e4c5930e8a484a0cac18b0dfd04ce9338150816b026437b40b19526262c03789e681471dd476240419d6a262a006c00d08be1a4c226908f08c2425422c9091008219140518015016202d4846806b1cea06c40ca40b58ba2085c23b8cfd082a105c25584a90be218f412486f708624d6441485b28163003422f844d211e028c05b9061008202c473a80b5206e012c0e440b5801a117c02080b11cea11348478459212202f409940b1801a117c226908f014602d405883d71aa608c40d48195801a117c226908f014602dc830804126fe20cc14c80f50db60ad481b8c3705be227c455830e826701ac84640a3801a117c051903700821164848844d211e) (ReplayFast.packedGroup 6 0x1d42de85c30952112c21e857c88af10c403a85bd0b8612a43f844318b7e170c4918473086110a603a85bd0b8610a46cb844f1c7510a603a85bd0b8612a43f88dcf1d4e115c63e43338c321a9a03ac80d0ff6158c37b8563101a1fec37e83330b8616fc21484310b7a01d45358d9680eb0ccc2e185bf085210c42b180dd0a521b442de845d0bfe31f425580f5021e30f401282ad0ca224dc42d80750b07012c02683488ac70ccc2e185bf085210c42b192b111e2365c6ed844f0dde373a2b1c56318fa1bbc22b8dce8667170c2df8429086210f4225844908860ccc2c186ef0ac64ac46d74583901a1fec2c186fa8667110c225843d085215ec40687fb0dee03742de85c3156631d46cd84ab021e30d44888cdf05c60d0430d803d25660ab407a82250d560dfc4e08d37149e029459f80210b82170c9bb84151b26013403a8a5d10aa35dc41e8333024e354a4e0c1e501560f2c0674911821e30d415680f50a521b443008023122234dc9b190411b2601346e1491180462444622888713820d22559c5bd0b863a9c5358c7e8b07366c2becea718fd10a621485f10bea4a342c185bf0b1615f45e14ab1801e2d722c1c4290be217d494685bd0b7e2efc2c18bc894d7381c25549c1912630ca4dfc7070e12242e6cf89c91aa510a63fd84730ac610a44788ddb088636ba478c45b0892365a3f8c7f108aa11246e747f19bb610f46f444298bda17d495884288ac7158c647844b1bb5158e230844918f911ce2f685bf0b8647ec21991af08e636bc2308c7488e7116c22e8c8e88c70f8c2de882b0f5218e20dcc1b9083e118c47888f7121611cc3f8856290fb21f453547f38fe626fc1da89c0955749049a5408b80220054059808b03622ff23a6c58b08c91cf63a6873d0bed28465d2854514212a9e38486030f8619e439b8949113a22bc2024aa5825213b425f4a8186520cac42645878b0e08da518c4c50a6927b6111821b156523f68b481b28fbf1f7c3a0c9ed0e81157e2af88fd1461289e0338a2694eb438422490ec840f4c741034a69816e1a3c16b43cb83860f2c5714a5f86c61dda4adc0ef0035234e9bb81148f5f16740e2895a846f06e492188d3046d120634186190c6a0fec0078011082e106421b84810c661ebc8d488110cce209c6c44a3f800200240a946b39816102a357c03b01521aba108c5830d66084232bc6e3020601e442e89390cab195c2ee8654946b008460846398c722a9a4f7c7210ad213624a0c1270e1225024dbc0a3071d26c640086fc8c57088c31544c78bde131a26ec4f309b9163e019858e935f00c4838499b8eda266a4d1d41114bd225630688948b7302ac7ec404f8b72013a263c5f3098d26862848bf893070f1c4c147c785561f1a4cdc5f3161d263627c813292fb0034781497781ce226a2ecc2530bb1258e41a8c2092bf20d48f0495d88923a6a4adc24702d20822001c71300060b124abc7a70fd1253612b8bea9263183425a49298c6e0ae4929491f87560e9c3468b20920707fc056895e92031ba437887148ca718a4300829f0ca523ee01c808e91f303244af803322911ec63d687b1205123b65828e830e263af226ec4f709c2443223cc4f309e2137488841df9e26439c0ef8f8e85ff11e417f46a38c1e1a8a467c7490b5120863ff87e88fdf444c790844b21fd16ee6978f2f2206113479242e18b760b823f0c95d21c6435c22190ee8f2f3ef42758f9a892720ac4b1428581ca0a12108c8fb119e124c20f821125ad1c661e393448d7720d425386fa85c31aec170470b8b460322098c71302611a46073848c892f093c91242019042125c3598929123e080231dc44721c915fe4a480050afd18ae11288108c4718347fd41318262178e1c9831d22d648d22c7c2032395160604c92ce8aef147c3f0851a8ae31ffc3f344cf8b4e1d543f643c38d861c2a0e4c3c3039112e61b18294848720b41e282431e9d121610f821704110dde0c6853486eb03c43f741c9a2ba4a520dac24702ce0822096c1bf02be082207bc3b50f3a1a42048c091152502f6123936a812302f44528091238a06d41f38bad22ca1e5c07b8811105e178c0e4812d06ea0ddc675437581260dd413f40f7914a04b434680f6880712147774091812206d405e9347250228ec37c92a3106a12aa13fc98b060a2bfa048c1b5017a229409683e7175a017c048868504fe20bc40880f7268e0fd4201841681ef229409681c907ce2eb407b412da29e471447740f7a38a19048b2819701ee0b6465c83a5025902460da80bd114a2eb404885f10c7a190478f840384f22d7a1bcca55060a25da048c0bd175a22940da8ea5268e45949458685039203c407b82d9032e0f9c02f8379073a08c4201812d0362226c04880390e7e1d0a1bcc1b51d4a4d1c8b28797039203c40cb8bb317a614dc315835c83931e649a388b8817b02f433781b514764d1c1b8928681ef2eb4008937f06ee372a05ec05f036a12e404980e5039245941b881051fae03dc05e8379012512e60da84b9268e0dbc8b244b9836a017c7eb81c901ca0e044504377832e16048d140f7975a017c01b8dcb0122039471a818d039203dc7eb41c9a68e28d417a40f7a5161b348b285810f2e14da05ec4b90b1e02f407b8bad036a0f9c7eb864122ca1e5c0e4809300be04144a386e481ef06d47eb91650126)) (q (ReplayFast.packedGroup 6 0xfc403a805308d6137c33e88650af906f60de806f17ee06f411b806f175a15449f580dd08da37ac6dc8de9072e37842fe8310872f06f42a8807500a616f42df8c530a0a1adc2d485ab07a60e5a236c1bd00de4fac3fd855110121e5440682370dea03742de85c308da1b64708878517ae2e7a236c1bd00de4fac3fd855110121e5440682370dea03745d685bd0b8619c43c28dcd1c2210fc6ef8be91a7214946fc423780de00e42de85c327d6475425442258b7a17041b8836f12a906f62a8806f0ff616f42e088090b7e170c45c8d93037a25543ca82c1146e335c1b889291a2211b41128a151402274c29282711b3e08dc4fc446d8ff6154440485c10b7a06f44aa879500de0dc44948d110582335c51b85c31172364c2df8bb716de2aec29282711b3e2d6c11bc4d9250217cc2f7866a844b0dc4406822f0b82151455c8b6d04e2087617a8b56837b0dbc2a88db3037a01bc3c280dd058215840d7851f0b7e17043bc8c0f09b2004c00b808f0b7a2b6433789291a224a0410e8b6f04e22d6a10ec543121a09c45b641bd8ac2154403781af0a3e12cc4858caf0aca066c2e185c11172364c2358db3137e301c03a821d044a16fc1c4838507022ea45e08bbb172606f439a87330c16180c11b8cdf1b5e29ec19d92b3271106f6412812700ea16d44a4894f115e21d418e8151037a0ecc3d0846d08c915962de8389178d15862a8846b142515462b2819b00ea014c4328a231b3e01bc1a181af19be32bc094867d005a33bc8ce888d0ac2288c0378565035e32bc33e834319be066c03a805310ca367c0948cef10da23fc2e18a3b1b2615441988d528acb16f42e0895500ea014c2de85bf0e9e233a2b0c0dd1b6a106a239c07500a616f42df87491ca9108e4888a64850321946de422b80ea014c59a8de110ca27246f584c11ab901be037847318b2108c115828118461de43c880dd08361c4429486531a7a159449c8031183622442c88c34845708ac2de85c1043a2bac2af4473884611cc60d84fb142511ce1408c230c161ca4211807500a6314c620870709c211cc39a8951112215842c8c281184601d402986b71cd2304c4398c508ac30a046118c3500622742239c77908e5108e1408c2309b61d0421194071869013e0278b6888470a04611860b09b601d402985130a0a306c620802d0e0e04a42b084bf0a4a30e4634842301ba14a43c285911a79158626d807500a616f42df890711fe21dc4a491a70ac22bb23a0c4db00ea014c62c8511186a0a04a038c228e230a0406e8591083519ee0d084c08cd317bc33445838b8216fc33d456380ea014c629832f1ac111ae03a80530cfa11ac6d98ccf09be314c6fc446b8cfa01d402984f709c232bc6298d9e80df1fec4048117142601bc68d89b4822f16f42e084db13d60e243a0406f845e087450989b5022e02ec08a85bd08d626ac1c48387143201bc55d446b81fa11aa287c38907062e3c2a28a0688d717044d48545071225ca08bca13136a28442c1804d045e16f410e85c30e22158c247846b0a1e045c6834563850229f42de85c30ac64ac46cd84ab01ea2ce22b1cc750ac631fa287c5bf0b864ac42874a118b7a17042e18ba70712284253ecc612562337a388ca13136a1e443bc8281004a1c44682891123b926d611585bd0b8208744da8954942716f42e089eb175e2eac4d3c3890a8a284a2c1c4230502338c2c18d930e22108c2de85c109b613dc4f587911b991c4615383668b07108c3098563233636e403a8053045e08ac2de85c1043a31e408b80ff135626a429e8545134e25cc28981b28ac708bc2de821d0b864ac4388455989c6054a140c343161e0a6415e82e3055e036453e80dd0bfe00bc1f88529045e203417a834116522bf42c182a30a06158c932855924a230545f485f51642377c1408d4695fb31642818afd18b217fc586870918c62f745324b29961e0af417182af01b229f406e85ff005e0fc4294834109b60a8c62c851f09661e148ac8b0c95fb1c1c09485ff005e0fcc9348a6511b623fc2a38aa494fb28a458782bd01ba14a415780d905c60a641a0880d100608942df85c315fa30d42c1834306760cb46a983ab024e29f44828d9705020fd469b4281814a0a0253ecd771b66037440688030ff61bdc6d78a7d0fce4f321cbc07500a6200c3fd85bd043a08942df8396961f2c3c3fd880906861e54115821d068206cc2de85c112a92c3e19d821d06822c3c19686150ff60fbc115821d101206cc1c78f1b06d12c3e117821d07060dc48ff8115101a08bc93f82f510b1274661a91dd18b10a8e15189d0961b17042df8c2d240e31024e8c9d112b12c1600c82d8944701d451180528ab303f459184470ab12bf657e802f004a306a57eccaf004230d233ac2a10ce92be6539801a95eb09bc20d86110f223c6a574c6370cd52ace2948c9480070e4c0014a7d8db636ba535c52523b1293e3058af892231c1c384891119d927062e085bf1ab6481c6e849119392336243ec87d14f923c66c793a71a991fc66d98e11088a377a2c8c26f17da0a94611457d866e320a2b2c02d1651158e2e085bf024204a42698df888e716f42e089ea88db1494235852708da16442b24457a5621e5221ec03316ba023a218c015011d10a62fa85ef0d4d01d621880750b7a170c214843d088636ec22b84310852) (q (ReplayFast.packedGroup 6 0xb8e0278ade857f013c38f4281809e4daa138c04f23cd04fe027813e846f013c99d4231809e4c42117c04f241908ae02787a4844b013c812421d809e31c2100c04f241d06f602792128293013c8d44133809e479208bc04f23150376027881081b3013c1184075809e3eec30f406f80de01d45628545158501d62a58ac880df275c4ec853d13b5014e0278a27082d013e02781bd08a6045a027c04f037a01bc0298a5318b9014e0278117037a3134100807500a616fc2de84db198d01be0378133189a08740d7822501ba05240de846d06ce0a6406c806f006629fa112c5c300de28ec03a8053189a052410e8c53037a00c4019880d06ce246446d88af044a36f414d8d1500ba24a41228351063608ac6ab4225829206f4018891911b622bc41f807500a6313410e8c53044a37441178a6b1a3108be03a805318a631346e8806f0066203402e8929048a0d4418d8d5b045704e457c4225837a10ec08b421d837a013c08b8201887632da0a4c149009e0b8c117414980de27141174133822e06f42df85c30266323c482843b18f904ce0de8451022d013e11581bd009e045c099843b1bbd04ce1008129037a13b40a4802f022e01bc03a805308a2114c21d8ddb18fa04cc6d0822f03a6212448c4201809e045c0de807500a6114421d822b044a21946e8404f822e06f4100843b045627040de8609005e140c1f988df1286236c45788e30e121304093846f14ca0f740274201837a1824017850307e6236c47f8707166a08045524149837a03742ff852902920a64017811708a2114c21d821d07e62374421822b1bb631f49598a25045d08ae0de811708a611444918c4d191d08962df85c31c2224146ef421d837a0fc433e4149837a00bc08b807500a616f42df821d08a2052406e85ff08a60fcc21d8c1509b6140c2d48c4d1bb61f746ef414982920894037421d829201bc46e884304561de410e80dd044b08bc15f8224845f045c0de843b08a216fc2e18d01120a339a10ec21d037908ae112811700de16f42e085c312aa02246834225822e16f42e18490843b14a49224149837a045c22884530292323c21d8c4d1bb505262e185bf00ea014c48281bd022e0d9c26d8503087630646ef4133857e4aca08bc1bd07e201bc03a80530b8216fc2e1821d022e1494099822b02922194112822f0ef20b0411b937f19ae13642f987010bea17bc3358a6508721bbc3f842378266087408b8525045605241128389045f06f41f8807500a62194235806f0b7a17042df8f29058219bc60786ef09b2048493486050c123842112c1bd07e201d4029814910ca11ac629828100de203411785bd0b823174667858300561c248ee87790a860894160892916de2b6464d827105ea2d6a0a4c281037a0fc42de85c1190600ac0a48cbf046e136c235853d0a8227ac2398a18846f06f403a8053046e14546fc83110ef247743848562862316f42e0816f12a9052603781bd07e216f42e0867d029208dc3a782c115ea0d0c56c8d21053633b211bc5bd0b8227ac4d38bae829306f41f8867d0292147c509422b843a045c2928de1043a045c0de807500a6219462989c91bd6357465d8709098208062a38a648267087408b81bd07e201d402980dd046e04cc4328c5308d60e6461388dd1086080403a80530266314c1cc87fb101221943ca81bd01ba17fc10e81170b7a08aa100c06f00ea014c2e085bf021e0c440668c010ea104ce11b8201037a03742ff821d022e14941f8806f00ea014c3fd85bd0b8220246f08ced021e00c406681d303fe0e6433e81330692066c3ca851f0abd08de10e81170a4a01d4029823707320cdc6298c82846f06f410e81170a4a080411b834901ba309c46f8943072e0e6c682878508450e6e0de8e49184d0d2606e807500a6219420d846d19d9080606e821d022e149c29281bd07e20b8c33e8c2711c6237c46e88771286210c1a48397068606f41f882e30cfa00bc1a080dd0bfe1fec4048795040237e44e48d73024e054c0aa8547073508060de83f10cfa00bc2ff85bd0b6a16fc2e1878514ca2acc38287010a1e147c6068be1179e2f9c5f182010265143e0de83f10cfa00bc2e085bf1392136409081550737077419d88f0872f01d40298c8310ca27246498d1718d90d260de83f105c619f406e821d184e237442185ff022e01bc40187fb0b7a20241a182bb0f2a4acc19d87e7062208ae794822a862306f41f8867d005e17fc294806f00ea014c2de85bf073616bc36881d30c9a151c099421d837a01bc18880dd0bfe0d241cb850f1b72087463c846d19c60e6c17186d1005e0fcc46e884315660d0c6e6450f975a01ba1cbc31100de2eb406e8349017608dc236839719c511b60de829f06cd0e5e06e81bd0bfe00ac05d823707e6237c4a183370686373468b832d1aad0c4603785c3147636e40de85c300de28ec1408c790b7a12a4377845f1b910a068f6806e843b06f41f8807500a611ac26f8280822f16f42e08bb70b8216f408b8955062201bc160880d045e17041128ab9070224a45c782f904390c460cd806f01ba0c440d78398862306f42ff852907e219f461392691482236a122c05d05724b8a08bc5c1048a045c5d5424586e238e4717806f0ff61704404874f0f2a24a42878075101a08bc2e08825048a173448b82f511ee45545ab4237837a) (ReplayFast.packedGroup 6 0x3dc1c18afe81ef2efc07b9313028a11d456087470ed244dc2e6902281ef4c4c6758145094e2b043b480f7178211d424783e905321d3c89b85cd05f22ab43a68adc8b9b1bac8208b430a71051614c8145105e269496586c31df6212c957916717562ce20a2d281204503de07b8bbe826717ac2f68fbf0dfe0a0416c40f7a62603dc1d88475026620bc56088ab105e1bac3154133853220bc2e683ad0cbe1964409878d0f2205d428f834f0e4a0514566813306511c6612492cb01ca4a047df86ff050232ca1d6c0990df903de9898ceb11864c4c23a8175049203dc0e1871926e215ec2ce83ad056640e42328b1891874c4c67583c701ef092423a874f01320be458c88d91582234489b88c3163e2bcc56983e701ca03dc21c467d8f522d72315cac10ed22c7c33e862a93c71e9c06e43b593ee0ed44f14ab3876a2bda315c3b515e5088e111862b03862aca5e0cb1f0772295a5dfd31319d523ce1a781cb0651071e0e388f29583279c5608b18947b09bc148822581ae089244bc80b147a28ec36240a38146340c44b447593ce11d458c489f90522d6c14841bd837a49e2082c033020a227c00d4bbb8416083401a931c976f0d3c3c5d26312d51cf63c5873c975f185c3ac41cd839a45ca5d6c34f26e20ca2208c41110cd1cf6248873c961f0f743ac446b88d640642fb46438ee2190a0c8c191161d2cb63618b2c8ce3020c8bd83810ce12eae759867c9373008c4dc4ba9822e04fc28f4ba7875207425d2c43f1e552e7e0c79169071d19c603e81c10ce20f525c9c5eb0be61d625c7c5c1204115be056856f08652dee026804b207d15d62f5857496df028c7eb8a7896db0a44660828e85a70b5490f82d2961b030c06281ed161914be297851e93df27bc28f4b6981660b6416b81c70d8638324e5c7f313952d7641487e6958b18848cd410d820e043443382b3278e2b149634b5b8d3e1a848f9876e96b31f3c34086aa96af1da40cc4b55939e35b25a9c17510292bd60868af4969f183c3554b43844e465417a4b3985b23c7c31b8fbe966317d43cf43af875e0f52594c37d24a52c8605982d8961f132429a4b0da2d2296257ec8a903652be64e792a095eb041c08b916295d727247e34adf87ba106c28f4ad98c6a4062564c1630035227e8b4889e937f041c08680330382030c4df4ac581864c7a55dc033015a437c354813f0a6d2ace24887b4954b20a437b4a7f8846033a4b9c01512e529f64e088e7082d08b610d822d022929ee1728d3094ef026437b87f7137926c63fa89b094d715f414749e9844a0e6a3e8c7d113d12966088810901b11dbe3b780dc94a70f9c17888ef00c2289a520c061052921a600a8868931b00bc4c64a2f87ce037417a876f0c7e0a52516cb811029289e112829494470d8c06e4a21822e08da50ac4ff09c91616272850324d506e62c281b8875f0cac1d74869801e21a2509cc1f0ee217da508c5210a3e16bc2628954940f00f40eb4a01807a2112276c4ed0a063cea4fcced31dc213ac76c49e98fb603724edc9e91f6127467698edf088a3b524e4c4f909f613d488b49c18a4e105a3b9c61b19b51dbe3b9876f0bed26fe8b480d8936b0b642fa8328936717b43cf49ab8f161e3c06e49a987ea0bc24d3c6850bed25ce00c819892a30e740598cb2929f1f3c3ec80dc8d8f17b48fe409b8d8e490404d82d88357019c0d5494b843608b408e4923848e081248cc7fd101e1bda488ca2d02a9243689586aa9217057c4e74901892211cc35548f78eee11ca478cd6b08cd233e4678f1291d702ac48f82d28c3f49d48c6861e919f040407e8e88897318fc25c48038c36200a44fc1c701b121ce517854f24c121a600b8e0c90cb07e40f780d890934a2c257482587ba0afc1a74407880e1aaa40cc2b50121204630b86ab0e3f1a84414850f0f921c7a406c6190d55160e63287850b0623720deceb303792026018860d0552402a401c84b0d4d103e2f585f1081d1fee0d881a901b11fc631f82788f632d7c14b47a5a3260a4c14093768f4309e45af4763988a436a3a8c36d1931199e3078d270ccd1d0611282968e6b108c065471f844a17da38ad31d01b11c464d993748d8b4c6c2a146b7827a0662352c6070c163f322a2cab9157615144e943a5874a0b6233ec3e30f6203722a1cb1d162a150c58c46718396475a326c94b0b07210c32a41ab8a624cc20d2c03b034a06ac2118583019207a4117450b8a16206231cc33726ed187e13486aa8b9b173437c92b127d604622e6cea70c3246822e1c3e5031603620b5c15b02d64a222e0c24f01ca03622dfc2d103964bfc47745bd8c32214a2dac60f1b39164615382a91d8d160e211803b25f203222bec06500c20362245c22123f24584362848a8acb0e8406c45638c124a9a273c503122a48bc5a444e58ac613947e184fd1f39139627284e71f49158e52c8fc686f7340c1bd8c988ac31e3480145518166036229ec11104e114ee30792290d4914a6303825e809f013c5134527809e18e2045c04f0115120602784808a1f013c4804491809e227a238c04f08e102f602780bc88e7013c475446f809e1d8a236c04f181111ae027853a8873013c6f34423809e21a220dc04f1f750f7602787148737013c80d4399809e4af21cbc04f1b090d260278ce0866f013c5104311809e29da13cc04f04f1)))) (q (q (ReplayFast.packedGroup 6 0x156a401c7a30fd1152e2a689d882bb05742a58b4115662c22191c32314151f4e3e987c90e3107ee0fd81f101b11fc6070885f16e11f2e0fb81ed01b105066c589f2827b04f40a044e59142129e04a8858872b0e542728501094d1dae3b587948c972a4c58e864b16351eb64e889db089a117c7cc47ab950a17d464347a585e622d2345c51f0a422e042b38b9a8d0f1a1c345820110f51e6e41689e28b27164c290478b87c202643c5479181324b3c5b8478f8c02319a3c6c349144d1e2e4a79222827304e452444d389a625aa344c68d0d1226aa235d2d308d51dbe58a89e70a8e2c723afc5a314391d3e08689908b87100c51340c78b86031c04946a38cd61a8a3a3cab9157e151c4e940c78cea2a4c58d826b018d1cf65e08afe8e330f943b7470fa1ce3cc40ee8fb68daf1eac35d46c1839e320235fc09908e5172e2e5848c8d7b4a2c92383748cd717c42f6866a88071a347ec840305b10c1e5d88ab7060e2e3235dcc81039e504a334c5f30cd10ee61dc8b728d6b183c33585f117f50e5e1cb8bfa8cff1e3c39e467595a6339454942f3a74201749cd80e505e519c6290851f0b2a136232cc4db0f15195e6f2886c8c5b17fc316430d8c020aa4186462d99160fca221c62d0886401c2258ee68887110c2238eea8c5b3ba4802845d202918ae070809925f62162308c0e1100514f6084853c8b9b012c33a45c5855a195a038c2a700e1139e01784e683ab1af40ea45bf8a062602263c5f5098d10463d6841081d303a42df45c187ce17021efc5670a0a17b421b80190bde135a112c26f0449021e123808685c30f7c17044ef89de2daa21cc3e7087101c601180708ad7038471641d5906a07520a1c1430ad50e5e33f8396860b2c0c54b8305131d170e07080928b0b0e4c4a0457581e603622a4c4f10a91156e4e486d6811702bc045454989ee2baa28dc51f0a42167426c4431802210c2274ca670d39129e2748a152221129620d85368283050406c4499809618a435a4411864e0ea2037c2e500dd100e1d1834e8787326416143b587662dfa1d2c3a51c3e111471343a588be111c7564395a4d6161493e84e485f3146c09f855a856727bc2904245827e11c20e6d3ef069d06463508829251a47cc60f41338226042c06c410d94260372070c10d01c223d2086c10d026505761da89e482670384549410d870e2efa07bcfed203a404c7f081311ff903860c88747021a03dc127829901c209bc31b919501ae04cc1b19273181e400c93c861102ba1bcc37580dd039a4b2c07284390c5a02ac1d241cd84de035c31b824f25c6038c2be89610f4a4ddc31587ca82bb09bc06b824f0aba2e3a099c1910e8e043407b824f05323c74925800f002a038c9658961019e04cc93940e1832203dc127810d053203848ff8341172103863a380f7049e04344d181cd094e1d3c90e80e102122c341229377043e02a40ae40e181ee093c0868747039a129c4c4811501c2038c0aec1b302ba08f2122c9a322f6150a0e6c0f7049e043408c89a31152108c3af81b283770a442ba828e832303dc1b781bb0e8e03dc086829922ca07341e180e512c2064459386c483231b0c965819116be1fc40f241cd83760a6413780d701ee093c0868a6b051e35ac0078cf3243a40ca0ddc099250206ec8e3903283770a6408682e5068203dc12792b31721064614a871926ed043607b824f053201f40418191021a091478e92cb01ca170c5b4837d20050436086878d032203dc03e824f053206bc98982b3112d043607b829903221e3403e824f0566043440386bf082104360c880f700fa0a64127878d056634cc98981a927d64a044e2810d1052020c0dd86fb021e042c06c870f0532400c0e68d3303760e0420185cd05360be420f9051208e117c77a41bb8532400c414860f07290646086882901ee0a640c893a1165a152437e86f7094a1a8434f88111fae06ec1cac5430d8a1ffc50941bb9d661d6a0c8c299021a20a407b81a90e8e4c4c11e85430932064437b85c52519064640388a50d89043607b808300fa093c14c81910376043412290031e3a4b2c0728b690b8504360dd829903222cb42a480f7049e01f404193a1021a0e5453c8542872b0a640c88b2d0a9203dc127807d01064e8408681bb052a18fc36241bb8532064459693a101ee020c03e882f037619641228f1d032a4b2c2e083490d1a2da20ddc82f0532064407b86f716be2ca2086cfd70c8204320c8c0f70f1a1b0414c878d0376400c0c88b4f0d75064607b878d037606bc14c824f00fa0acc44b8d330352400c60789c5010608f42a186c5032229e431989cf0036184406c867111e50ace07382b310ce12941ca91b525ba1fdc3fe8aba83771e3407b81bb0d83201c35f86c108231e6c989854283771e3407b8411070206ea208c54910161ff448c86fd0a8612945af879a837703dc2a4878d01060a642088bb304da06ec59391bb0d8910462a4878d0a86104414c85c58122190a208c0f7049e01f4041878d0a86104411e84db03521e6c20b8b27033a06440858bf701b219c400d81c1039629745f994070b891046208810d821a0e523c6c0f7071a1d3e94090328e8f0e2407b462b801e15f44288cf30fd90a4e2be829285f32c1c17c8ada8b9b2c0417c8ad481ef03dc5df42238186031400d4145838a088a07bc371177e) (q (ReplayFast.packedGroup 6 0x17c412780e122920e1419d8275036648dc0c3818907120e0419f92090a3e0acc1d7868b05f204742bb8a270fe115de2e783ec85f30f245988577159a0be25aac40125691b5e36b8b1e968344fc83b913d21662a9c8744b3d87020dbc4f780890352038459e85c116e12cf64f7808903522ce60e382f30fe113b6276844d21fd27be0b78b968d9f14ac36747db8c123cfa325c64b13dd131e3aa834f098e148217cd2c505f10ebe1d780990fb6166c03a481d81c2207408c48b98c424ea23b8c8b91d4a1dc491c4b21817a0cac10481bf06de0ca22f8c16f0be12c661f08d6b041e29aa46bc6190d4e1b246e391870d06003c9ae481d91ae0452208c4110bed1ee6070881c8be30e143dc85f1049e06cc8cd83810bd606543f84adf911e0a0c7fc47b9972e17c6044807d06de4ea42f58295070202243f842f381124e6c92982f30b8217c459041c78396071a369c6d30f71226644c83670f2517a62f490528aeb434c8788e8d0b0643b21b4c18f0aea0da221cc859251210e241bcadf106d287658c90d4904728744114b2d9d92116c7614b299d02116c73e4b19a236425c8368aa72231257674f895d1d292c5622d84451f592c3e74f8e95089a3872586c0cd03f21cd223ccdd905a214ac23c42d181321eec1f380dc81db0bd407682d0886b3d2c3418c2508691d365488aa30e9a2a72520d2bb14820bc2168c2d1135121ee0d780c6894b085c25244c78a3e166c263813909b120de41b852110f6147a4d5c617161d14fe29f89aa960f089414b4adb9c363c5477982a38bfe0a8a43dc5af0ad221ea51ccadb14712c1670a8e53088e393a05cc0b90a6920be004807689330a8424c465f8cbe20ba40fc3e5103d1c7e34f871e8c7318e455842a3804a0a8a41dcd0d107528364158a0c82631a04098479b87c21e6a442c36d110906f631881bc820b0f8c0824b0189b62eda24cc6db093120be4178baa903f20a45ad46c58d8a33aa04dc09b103d0a8e31482a295ef03846534327864e0b42579c5370abd2bae3b692588173087c11380b88e1f0bd44d482211e9d077e0ef870e95b7040c0808e2295b302644d487ba88031a1420092fc9427284c0e786bc95ab44c45d64acd8b361362565cc01019a4c6419443a3874603724cac995167a0c2c58449579056165c4ab49dd88e61482467c7f7119d152e19480e9052d15067d984411dc114fe29f8acb0a82277229fc53f0a952b268ef83f70b460832521c0130086290a530c05d11f527968b2837513c914ce29985350fee29820f1c82b23e628320efc1e303bd00d601a81af011922560098ff4909b213444a900d0bfa40224e4c539132123e61c389c8884745ec211931d11f1134e009803509a52b1e2cf8c049077267c86f43ed87da20ea561c82b25850bbe64c928b05dd105671a80ed01e21052177c2ef1fae17ac7a64abb9f1206847424ab980760e140bc4ab789ee13e47d984471dc12ace10d85d6946328c417a41e383c2078c76b4aad82124e2a536c3d706ce0282533c5a7141d297e75080fd1e4905ce1cd82c282c305840b9804e949340644aa43c386e60f0a28dcba90a3528e679880fd1d6128c60b592e6943b0ab41548e4e942b0cbc0e7463b8c764362509d28b19020dd24eccd6b13b2119a507c38510291d463a88d0294171e648d18c98940b3d847c48f931c662c8c7ab45758afa0d842ba42efa5163f5c4b78dd705dd08161108219040927e613780d693b305840b98b5490fb4a2447743b984a627621dac87d076a0ee41c883b710f927de2ad8a5e93df3ffca0390d493cb340c1478bd512b7018424640eb81d6256a367c4910d9e0372263c32f098d278e3c2873293b73b941b38f1090431fdc41049d9947206ca474c4dd03651c8685684471e1d18ee31d8f1689bb07d40f580d882631f3439088e881ef137407b8367026102e605c86a88c17182c5368264936f0cbc0b389b693af18a46c84881a59a12c2278c4f11101213644a860b0c02446a26ecffd280e4342221c4430d5a0c5413286010fdd11e623c84dc876b0ed45ca44f38896117486744f189e213cc86c44df871e468c2af43a9909a28241d444dd89ba445c26f9144910343c427b90d287530ea41d387211101274e8898f3d088e44ba17bc411074e490417b49d1801e448a4e5c53914621ffc5d34131a0d6424487d8131220927261c480c6919f1ffc403880b021922161b780c68d1b282444284d689db111c22f913288db03340b881f30e690e8e34683a3160a11b2029c9f909da2fd4792404f809e036402980eb0035225e46781010206386a128c82904a21bea2a8c017083102be0578550846308c444b46b1882610542f886b0938b2d8c8e146d794ae0edc57940b7816e1b5a41bc51f0a5a20da319c4230191129656c85f70c6612924d5cac313ae151c56349a587ba46ca4c7c6c3269526067f182608fe71fcc4e58a0f076628124b0cbeb0e85250610c84e4923350042eb48f3906a038476548d983fe0332468c0e10cdd230e0d5848c915703842554897a61217da41bc51f0a4214ac41b487b81ba149c3bb4867878209ac9df484b8c2a2ba239cc02500e50bde11082f68e671ce42f087328dff05dc564407ba2ca1bfc03d45738f32156e8d191650a6614d431f86fe85a30ea41d582d123ad0b862b9851c846708cc17045498a92) (ReplayFast.packedGroup 6 0x29ea0bfc2e51525050612b84a301c202640a0817f0f722dc40dbc03f03ad05fe13583c105a5050604c833b00fa038496783a102820dac1e08b6d05ca2a845478a8d1546292c5458a9f152a206c3ae879d036e05fc11941c180fa07022a8c23b12a9041e1c38106898f1fdc39342f985f2149a0e3c2490416057c0b881c6820f125c083807d0e86058c0bb89cf022a095c308411780fa2552083c611092e041c12b803b115204744858a7e820f1844088849706820cbc1b6855101c21abc08381931b8e02647a78ef103ca0b0c967839a820f125c3578a5906fe0d042a8803b00fa041c15b8117098e030c0ba86a91321045e11d80e10e963c9c958811703fe1f8208bc03b01c2033c69d8924820f1abc11d81090222045c01d807d058615f47eb801b04460f645f581068aa30cf424b454b8a421d0a24dc91b1611125e1bf8083056e038404c834d124908ee12b80e7094604720e0ca111029051e40a81470fbd05ce03e80e11436126c50c409b90820fea041c09b01064cb40e0409b8a960cac1bf83870106026c11d8551092e0924161838706da01f43a888a9149205ca2a8c09b01060e1c1bf854b065608ec96087f7092e4db4161838700fa1d4445489c8892f020c04d838706fe152c195823b06fe0b0c3a8855084770a6411d80d10ab508ee26d86e10232034407081930132075c24b803f113208ea2a8c0e10326041a0ccc0670331152e04d82c304de0d3c1d8837f070e0db42a5452f8a0a0ffa134c019064a32ca041c37f070e0db4134809b00fa1544675809901c224940888109069e04f4161807d050e29cc967801b010600fc52c86b70e86148429785cf074515461d8838706da026c161826f0a9701f4293cb1d15ce2bfc39589e6866f20042dc92ce84d3026c161807d1ad626241b683870382095c2518b8b07363f5c134423b84762c2a187c54b00350a2e36d830e84d340643b741e78fa24b0a0e0c3870c21051e3b4875a81370abc0b6803d0136186c1b6838706fe0cec1968099028e15740e082691d4e079a134c0e115c6169c0c941e7869a157448f92c712ee136c07081931b8e078c0708631174221cc87490d120860a8c74441c182da026c19d832d055e02641b6838706fe051c2ae803d00fa03840e08ae30326169440a41c1869a22a453f825700fa03840f3414781320d349b1803d0c3e051c8c380e10852064c088810900fa154453f80cf12e614bc4ee41478c36038435386830d0210a40c98099069a4d8c01e807d27b6051c68581c1043e07bc0df88210fd2135c4158af28383030c070819314b22b8c3548088828f038407a85270c6207040a58a05132617c457f409b82da00f4157833b070e0dfc134832d01361574335857707f61574454807d01c217a457183370b46088c0a384c9051517a626d855d123e23ac04c88a901c229fc0678257015a41e45d08e971682125c4c98793054617a224bc72f092d19ae15780e5069a1efc4008c1c81370cb4134837f067605b401e82af0212026c45a864b81c22492308c07d19d5026e0558a83019e070c04d834d123d1546061851b8a422194354851a8383070452a452781c2149a0b6c55102da166e02291868aa305b407081930aee1484070816d0c3615dc3e687d70b42166c30886a70d921a0c0708dc70852046440e84a90432123428f86cf0aa213620b6ca290aee14841bf82af01320d342bb833b13b2136c4c48d6b023203d41c3832d0c6217042c98a6901f60e9c06c85d110e605b45028adb0342117c748463180fa03843ab45f1860229441d98ace8b830e940d087ac8b6f38640068e808aef0e1c03e87428ab701f440a452781322c0c595834d06022b5a26ec52b0c7a1c743bb449780fa038437242f389fa3eda127c66f0cd6183c31886a31d6611ca0b9c55d02e5071e4e784dc82b71fe440087e6811310a46e388f680fb056c0d4836f011203942e081c7049e01f424b808981c2056c0448674849f0bcc3df410781c203d44a2873d020e40020adc07d0232093c01d815b15f1093e03e824f15f901f603e83e707c203842db44c794ba1cf43d4813390561f9a03ec38500fa06a4099838103520dbc59c4143a2ca156c0a1932e8933149c20c407d8702131c0848385049e126403e824f01c245241c48ab5060d131e1c08385049e1ee224cc1a70d5e03621d2c3a5161d10464e989fb0fdd0e860708790838322c452d41079d221d8c8794105918a17ec301911a810702cc09e83a1136901f604181a9011201f40708b3d038226fc2e083e116e1020e127807d02d227bc06280c311f901f61b78b3d0106041c044807d049e06a420880ab020a0bcc54144118106038404487a50ce90ebe46283af2236180c88c43af8bf60eba0b6c16d21ad0ebe2fe911c85674634208416da1aa3a1481e849920cd020e59e824f070a020c01e826d068223f41c085eb002a0a543f84083967a17c41278083031a45240b68a7f13460aca041c16f070a020c2f884db01c20e247318381098e1cf432542f994ba3d3c39e42b38176136c0d3816d14da29fa0c4c0e104d619d20c3c739004a343a041c16f167a020c0838227166d020e59e80bb0be2093c0c381af0352020c19d827514fd061e0b78b3d030e0cec05580a9003202ec2f8824f229209d41c0833f24120acc1d7851e830f2cf46aa8b3d0176))) (q (ReplayFast.packedGroup 6 0xa4c1b6839a81db0b0c42c407581a60364378807502d603b41b7836d0ed64acc09c40ed81a601d406c816b09561ba43788ea7180203b450092b3065a00f430f8385070e3d04075848d02622052076c0d300ea033406c8e2b02d612ac37486f11d4e2ac41a7882501da0e141c382c3035a1a149b180ab074606cc51683748367137426641ad95624a2c56587b081db20941a7819509720e8c0764195a68e21620b5c0d90dd21bc47538c01019a47048f0847102d503b64f2928b180a0a3c00b8a8081a701d4076836f070a4b9c0e580d3043e1ba43788389046206b411992bb032a1f3c1e482251f7e32ca0cad2e716be06540d98253048e0702119c29111ce28f2118cbdf0376003c00892bb09720a543d08cb2835b01d4076923712460dbc1c292e703960e04069821f0dd21bc41c4834f104a216495d83a3035a04543508253038312ac0e0823c843f1bc48c38a2916da003c00885c3257508561c288a0839703b403a81ca83cf0d3c4128329046249245af41cb870a0e0497384e48263147c09884dd01b904c629081310a3d070629088370b9506b64d3863f074504e61ae8a7a81db034c0768ceb226e2b02076c0d301da0dfc1b5886b0e2e489c3f1833b16be0a440bf40ed81a61ba425086f100ea03b419d832b035a18648c38b59001e03744e08139230e003c25c82e50c3212840e087670eca269c8a78fe483830e3c5b78746827318645ac80dd25c20cec1b6838705861d0411281390bae147410c871d0b7904e63f18bd9027106b6076833b01a61ba42508075035a21640588f4b160a2a4c4118ab7280d06b619d83b106da0e1c161826f0a4d03b606986e909421bc403a80ed0c32461c51492e115920d3c0d688590162070470981c386f2292a0e0c619120216843ff835f101a1a1452941ad802233545148825069e003c970861906da0e1c1618a431fae04e42eb851d25aa085410b920708d61a1498441398c323cb448087ff0c7e1d043bb8b8710a503b606986e90de201d407681390c360cb45ef800f10b206b448087950a9506b63ff84b905ea26a411083aa827303b406986e90de201d4023834f104a216409c838f226e198c5808a5304d219c45894139869e0d74190898e81db01d41c3854b070e0db406986e90de201d409c861b065a0abc13389010ffe03b41ac417b92d605ea09cc6e90de2011c1a7882505860d6414482870e8604e418741a786c60a42069c4b100ea064c25681ad01a6069a0d6c19310562d9c19992e10d0612442d08beb0a3a086446b852b0919069e0c9882b00ea22ec0d391bf0bae08644508193079246fc256836d070e070404c81930f9e371c214894f035a1dda0e0c4770d7a1eea0d6c4790919069e25681a70c36336c94587ba834f064c4ab807511760d3c504816b92d62c4a0a1c9e514f501d603a803b108a11b446c80cd1e82089c06c86f10dd238ac95d8175034e089c1a092bf095612343a881ab05860b943ca89b70a7d03660668353096101d603a814301b205ac0b78389047905ae37486f1065e0cf4675913707060dc4331885914a610543428198828701d40a0c38501d30e1c67540d9896201d619e922701d20504374807506de0e240d681a702de21640b58a3101b2050c3a940758282342425080e90dd21bc41a0832f067a02c40c48779226e0dc433187950ece1d9442c8a41251a3efc7a58cb3160a073c1d586ad042a08840e185d700ea16c447684db1ff21cf431d418983120e3a0a0c0e91141045e161826f14ba149a074c387070a0cf4197834106da0dfc0748193058609bc0a092cd1056175c10a82f881d31bc42508d0901d21a844ab8905022e05062d08742822f0a64368884d0fd247cc312814081d334240e082990da212841618fd704de1ba43788b5f086a045c2e880e907360a5c10f81eb026e00544e889cb0edd070616181c10d42100414481e30e85070614c86d109420b0c7eb919104de1bc45af81170ba20704074c28701d205d43a140e98e861bfc07481c9876a149a0e0c68525fa0b5c0e5839a822f4afc2eb8215042e045c1d587ff0a721dba0ccc4ab0332284c55741998956063e2468a130d7505062088b7d0885045e1da84f10aea13cc4ed41158afa12e2073c11501ce23c408a8249020e038406281090186045c1b5818f14b20a0498e8b71027b0a343df4117822a030c08480c501ce0924083807d01c20e3c1ed826b244e1fd43fc811712f60724140832514d21aa40cc8aac822f0454083807d071e039c913826b018604240628249027a48b48fe85ef02822194354811682830f6c3fb922701860424062824900fa2b8c242812d038a146c26b8af2827b0d3c09e83290be60a4453d40e7822a041c1e6807d071e05041958d6d01ce01f40c4cb6f0edd050606281090186063c3e541158c2204549138115020e01f41c7814104ae038404c8b71140e1ee20a0c35d02fd04563088115079e026408387f11056041c03e838f06c6079a08ac141022a07020a0c33b020e06240a041b781c6234a0a0c257020e01f41c783d507420e741198a590f71045608381410c220f2404c825706c20b4c07281b702290d861e783a084670d840bf4141820e0504119839f04aa09ac43383c1131211ba1cfc0e107da01f41c783d5073e0264511887e8467041c0a0833b07420dac135807d16da) (q (ReplayFast.packedGroup 6 0xe3c03d9165002a038c9bb85810ad6063c348832f0cb21cfc18341bf84de035c2f59193013201f430b860f0eb611cc0df8ac3137906fe03e80991fae1c342448cea8227093430c86170c1e46fc19e87d90a424b0c03e855b15321da43ef4083849a064c08988f900fa2584675406f849a064c041826904f2020c037826904920f4c105408380de0a04134824d0c2e183c0c980c50186020c3578d5510421d6c0df87fd100a1fa20dfc10f020e2e7c52c40838c1e186c134810f049a064c96680c500de0a0403e86190c2e17bc29089ed01062cfc0e28cf3037e208426b875b09bd01be134807d049a186430d86170c1e17ac0c992cd0b4e071c05d81ff03de043c06280c304ea29643548107232601ba0e3c60f0c2e09a403e824d03264b342d3859f0bde0a3472390fd05221f343eb91bf0492057c0b88099139e1afc0e38d6d045e08cc40a4291901608a49d18af2851b09e41344281849a31ba13ccd6b00fa4c84063426984d209344404269832609360708046847b12848cc41df848208dc30d8341065a011c1578035176609b400784b903be08f44778221040a0e9c36b88971315077e9458bb3046e0f9c12688ef08e6081452b8e1303be02c4683882b0bb1093630d83568483186c12083571351090619d861b065a00d417b42378c364acc01e8241046e079434280ab0f520f24126885f019509361438289064e17da120c03d0c3608f4539819301c2032a11ec6c3130908de01e861b0b0230041ab887c84670d245ab4231856e12e210fc5d50bae20d4256421d8ee20dda0fdc1f712be12b20fbc8ab095107b602386f683cf1c24093891083ab0cdc58c41d1906a4ca48b381d5094a1bf20e5c0c70231072603e80c70239070e03e80c6838319e416741b580fa11d20d9c07d035b0b04063419d8c8e1cc2047c0c700fa023a0ccc6350995065604c887d10b10626160887a82f719943a941458cb6185c4d3814482d70e14675414586fe038415b896f06b1050e070919704324aec1ac41418046275209cc41506e900d6342813917be004465987730c360cb41f380e1006a101c361865f1e361c3c5a741398c36336c15782bd0d0a038404a8f1f0442011c08bc9b1183903a6074814081e30cf450a40e986fe2b9402389b1033a20d404c80dc808f00d41f383e106b100d601a86ef0d6a00d437783870ccd00d608b80e906620cfc0238035110a04e41c280f125164d1c366868522ca0662078c047026200d4078413991f233aa00bc013002e023a098c38106fe024a078c8f919d60e1442c40e9808e04c401a84ab110a03a41c0838501e21f3c3ec821d032903c60238035095603a41c28bb3086206a40d781b1069e04e494580f10aca32ca09cc3eb01d303a40494131808e04c41c28381022e22145af8c4f032904c60238093070e00d46754117895600d6023803500662ac46cc843c81db200c1a74035808e221401a8dc7189e03b41c0838510fd03b60238885006a024c1bf8dc7189e12b49a387ba806b011c5fb88850de21ba425088f9006a0e041c28253035e06a42188bb30bae03b48f092cd26e226ac5af8bd91966494c56a914f03f603ce02c80f281db10c466a82530bae2ecc07686a109261f7434f87e30f9a11cc4678b01043a229c54b40ed886233545d9806d16be494c0e188a712f22a545488241154500d602388f909421ba43788bf7110a024c44a8833056a0dfc66a8035049a4afc8f092cd0b322d7c5ec8baf09ae3a9407687ff0eee260c4d49361017205c40bd40ed892203740a287b5046e4dba01ac4a1008e024c1bf82b511f21ba437880350c2e143c07687550f921a7c3a740ed8c2e2d7c4d380d3a29e0d6201ac093056a23e406986a10d3e00d417a89a9043209e45f588cf132100d606986a101260ad441988f926c200d4076876e806b20cc5018895110a017c75289c114fa118c01a87a703a2079a076c6430321034e501883301260dfc15a88f9110a2d7c5ec8ea501a60bd41788869044e00d420180dd0eee14d42598743098a295c58f8aff0b0e2c5a069c09306fe0d62023c0d3008e033403a84b109561bc428786e9022e034c25886e900ea143c378834306da0b0c38f80ec822f38ac30b8345067e045c3a487dd0f921a7c38c838f246e06d208bc61716be269c945885881a7011c03a80cd01b24b34378850f16be4afc8f0867f2229011e069804700ea0d0c16181170e3e12c208bc0d300ea0d0c02382c306da12c4378850f0dd203b630b8b5f0d5612ac4d391530d024a2c177895b0e81034e03a80ed0686034c38f817e81db011c03a83430c2e0cc419f80d30de2143c0768383022d03b603a80d30a1e1bc430b804706860cc419f80ed022f123c5af86ab0956269c8c684912516069c17284210e9903b61a1838106d62d7c25591530285034e258804780ea185c1a18331067e489c023838506da0e1c16180d3259a1c7c3538cdb231a045a069c26f244e185c0c9850f10221d64342918d0ebe0722023c075067e489c30b80d30de21ba402387490d3e1f743e985d704a60e3a023c0d3094201d428786f1067e489c30b834506860cc45af86ab134e19fc8a9849101da011c1dc818881db489c8d8850b0bae27dc4a040d380ea0cfc91388a080eb034c06680d91c5601d419d88f315ee07dc1e381ed09562d7c0f2928b01da) (ReplayFast.packedGroup 6 0x181c034903b0536249ca008f868203037c22690ca816f037c86582fb01be432c05b90c90db601a481d8629047e3fdc303829b16fa08fc7fb80df2196181c034903b0536097a05bc06920760b7c83280ab016e1dec74140b780d240ec958909b05be419406f90cb088a0c3c05b40df80d240ec06f810105ba0b7c9b19064820301a481d829705261bbc11f8ff70202426c4d788871126037c14d8d7104f6428c2da810701b10a5e149823f1fee01a481d8101213626bc4438893113a037c14d810f0066211483282df04f6254c85183fd21590a4e11f8ff700d240ec080909b219209741738e8284bb18a44d788891086221c449860d053633e469584b482033a9c06fcf0f01be3c3c034903b047e3fdc14d860d135e1c844448843196243243149245085e15341698c9f1d05037e84d8d0900d240ec5fb8e83009608fc7fb8f87034201c2034c0df219201a436d90cb04ba040478780fd05263a0a080c0df219201a437190b70db6432c12e830b06061b4407a8101019a064c1e892cd10922b42080c1e5019a1d840c9406984ba03d411f8ff701be432403490cb052e426c18f90b702023c3c217844f0876431485689030d064fdc8e6431f80d2432c12e80f5008d0a5e03490cb04ba2fdc74180fd052d01a618f823f1fee037c864806921460aac1994069863e097411f8ff701be432415486010c8201a419b90ad0832148c40c8e8318d603f444388891e1e112447f884325ea431426d8651280214142f28f871cda42fa19bc06904ba03d402b90b70202040c7878e83007e02b486f883b011a026c134c6a9266a1324134431f84ba03d411f8ff701be432415486012136188c4448843088a35e485690a3085e117c228845b1e1e42dc8628477120647ec18ac56712d5097611f8ff701be4324154860104ba3a0c18a90cb0db60cdc84d86231112210c6bc90a3063e024219bc25d06673a0c02e8039056a023a18fc25d056a3a0a18ac25d1d06037c8648293847e0a4c7fb425d9ae201b412e81071315097611f8ff701be43241548a9281bf08fc7fb83151e1e00a418f8e83054e037c447825c81bf0c54787831f1d0603f411f8ff7054e216c06f83332145037e19b909b062a3c3c6b880df216e11048568481001a432a06fc0690c6e0cdc84d84191fae0c547878d7100ae037c23f90ad089a432c22586ef125a14ec862876906f63cb406e84c70b790cde18a8f0f063e3a0c07e823f1fee0a9c311888f10b61c8422990b70666428c03481988667013482f432785ce432a18fd3eb21360c54787823f05a6117c8654315862a0ae4741430f847e3fdc15380230c0e098444788e12562426c187833d1f0d0c5611f8ff7054e0adc54942b985720174019808e861f08fc7fb860d1a390aae30082ab013a31aa178c601055601340a040b7816e42b211fc2f1047e432415e8d71061e03841cb430f85e208fc86482bd25663c3c02390b714520c1e229909a85db00d49b0423f8676422c1a08f8705e2191411f92b31e1e07741738e83055a03f44bf807d1ad6119c0d089ba847f0bc41738e831ae20a441c282af06fe0e1c03a8241013242dc17687bb0dfa040c41a823f12e10bc686582f105f7003478742f98ace320217bc1a113190bc617890c905eb0af48ff42f185e22b1484d42f1a1960bc474182ad007a35c422290ad015a032c070810717b50bc615d80c7036201f401b8d7105620e6481d822105e20d5486442f18576031c03e82b11cc60e0425342efa7d6426a173c2d305af0aec5d942d385a606bc7c38ff70526432430793eb213613e41b3829b207624a41be8f1a852b13e418a919f02a10a4e30082d3035e3e1c14a82a905264c3449342d3852a280c0498a371fee0ad48648293207624e444889af1be2426c14bcea71e1d0a5614a90b703664324070899c852b01f406382b52076043c5fb909b01320d34569872105be29a4832429385520a4c81d82b515250a4e3148293144a42da149c62904de0aa430086510da212b44c593470ef90a4615d8106851b1fc442c4255821a1262121c82d1052228208acad305f6262a045c3d114ae095408a808b078a489c9808f52822b095441683e1013204541fa83c504861ea491384bd26020afc06e8d2d251a1d9c6984255a4460f1412a4115808e25e41e88a5701320bc405f80cd151621e454e849d0d2a3bda045c9791182026408a808b051a23bc44f8637049a103a146c6a10d3e20b404c92fd05b20054517824d245226c2045c09912f2230408a8d2d008e0a4454e88ef0d0a1e7c16c8015011612e4239879b153628e208ac82d044208641f78115129d095612a937b0fe1095603e80c7151e026412a8a9107421a143cf82e70f7235b412b8a57153a0ecc149811884ab09bc06b92230f16095441687cf06c604541468a3c8527123c548858d08c90a46416922704b21f3c4a7811506c60a364a88a5284731e741db823885034f141c988a3119a0ef213cc8290de909d60ad8aa484d3056466542338fee15c2105c31f071d071e025829d028106fe3038980831f184c5744135962a3e7c2248f9882273dec2228f7681c700cc0878398810704d452c407b844e230a037c047049a064c041861b0c2e183c037810713f20b0a037c0830c36183c0bf811326f60264041807d00de093430c86170bd606fc1b184b9034e))))) (q (q (q (ReplayFast.packedGroup 6 0xa9431480de81b31bbc0368ccd01b2125c35a40d98dde03646018ee08453008c14e804b04c22224421825f1f4a24c41b3814101ea08a42a686531f961bbc06c425f80460a7413088891086012c25a80f504be3f2c213830313ad097e30c8ccd25621bbc1718ee107ee12c441591e1008108a666684db04be15244b58fa504522ada12fc4db25c108a63418567150a28cc00c84d708e217bc3eb86f127d9089e2269128816b20d405a415785d6055a10dc0e101ee011c0d280e883c727fc5a6805900b621920d2c7fd0349018613780d71a1a01840328864834b203c37e413b83fe1fb2099c1a50143028446c8228814301f410d80bb044e09a405083470276097c1a2803b0266186c0678dc707b2078c0c94133843602ec113826901420d1c09d8345100a04cc13e83e10e7909f610d803b258e02ec113826901420d1c1eb8d87088a35f2114c2290275086e10d813b0ffa07fc2eb426984fa096c134813b044e0f5c1a287fd0436175c577920506cd09f609d87fd043601f446c85d6831301f4066413b867a0d0414581ff04be0f9c1f0818902762bbc284807d15720bfa0c4c22707ae02ec050860d006209a413e834503120a5c0148d8d058a0e4c6a28df3282a383c2228ddc852f13ac1b3418981ae089c1eb80bb014226bc44788e104d20d146fb8c6509ee32ac61f81891bdd0a2e19e8345052e089c12f8d7f017609f46b18e030ffa20143f493dd032634fc6ff87c305150a5e12f83e707c2126c1f083e704be1ff41a288050fd2162c2c6858916c205d45318a7106022a22145c0d707c60f9c16f8393169509a614c887b134508a63fe8ab2844f089c1f083e704be08a403e82fe8453089c1a283e507c24ac49d1838e844f1ff410d8919044e00ec1fc82291016143429b838512a9089e1a287fd1016115a112c151041f4a449d341d19c8a0bc47d541a78132055c4504191834213ba0b0c07d06c612e40b0838f26ee083a0bdc94b020d05ae03e84d709a2496400b914882c31ffc3fb8225034d052603e8862828b1c1c5d14143844e11b439a803325cd03de07b81bd0286196c332825f0dda1b9c307814504f605243bb841b07ba0a2c0bd414581ee06f40a1865b0cca097c37786ed0dce183c480877717b209a42a184930edd03de0de82b70cb6199412f86ef0dda1b9c30780e101ee106c4d3896f02c205aa07bc1bd0cca1bbc07b853306ee33aa07bc60f037a196c16985f70d061b9c12f82c10cca1bbc07b91df07f6003c69981d111364b9c67540f78dda097c070860f037a196c16985f7092214c43408683056e269c4b782970dce064415e86ef028a03dc0b0c5db06b103de64284db0532147c19781610b5e462424384951a0e03da0b0c1f503d60582169c6e7037a196c12f819117b10a5e3779073037a0a4e332816a8517455c28c41438dce06f432d881f04be1bbc376860f04f61aac0a4868505160dcc0a1428b8eea19942a1427b8d022432134c9eb12c626420dec6ef0c1e09a4355825f03061f3483981bd0c6a36dc3ff86c484d3097c37685610921060e376860f02920c440c1866c84bf0f9c1f080e106b108fe2818562831f0ad40634101856e063a079c04d016f0a9c4f0408d8c6e18544e39270810f13d40f0815080d30fa41e182dd061900a611f8ff700d240ec04690b7010e432414f862900523a0c01180de80530c9c11f8ff7020200a4787802d1f0e00c484d8001003a02dc034903b010e4324314829f0c02023485b8d710db21944497883f1126460416e825f2616428c704840b215a11a4056916d01e6122c0f98a2084bf040411f8ff700523c3c0168f87016e35c40d2410180d240ec04390c90c5208fc7fb829f011a037c85b40b7820202dc84d410180d240ec04390c90c5208fc7fb829f011a42dc01880de816f01a481d8087219218a411f8ff7053e023485b80b71f0e00b406fc78f144902de53780e1010e432404690b70a2643142bc85c70dc62f12043c087016e03d406f916f2135037e11f8ff700d240ec08089311d05021e043808d216e00ec02183071e1d02de04380b701be426a080c2ef010e06cc06fc08d216e113c21d8453218a42b44818f0e810f021c26d8f8701be42b4080909b0c260ffc008801309ea138c86287ab217d04067c3808d216e473427f90c508a2114c2b390cb180a3c3a06fc08d216e02dc21d909a816f021c26d926c810f02dc04690b700d240ec11f8ff71ae2037c84d860d0b9a10ec2298e83215a3c3c0d9805f236a28ec0488483015a20ec04389fe81bf02dc9f580df215a184c04690b72336110478740df80d240ec741804b011a42dc081823f1fee0a6c6b884812196181c4f040b7847e3fdc04690b700d240ec851805505360d9c84d93eb1d06040c4ef408d80d240ec11f8ff70536037c8658607011a42b405b8887125e26bc618909b1e1e4ac402b90c916f2428a05bc08d215a02dc11f8ff701be432c303806920760a6c44e889311fe09ec85180571a3e11dc84d9065006219e45da82cd1e1e001c00591fb1b22155c35885e50a46130c85f856708b64312046c0b7047e3fdc06f90cb00d240ec14d81011e1e111484d92b1007e432412f88871116227444988ad12a609ec8bf8cf90516419485180491d0603d40558be501361974134808c84bf037c865844521361124862823f1fee) (ReplayFast.packedGroup 6 0x4ac477080571452277c7aa4057800203d407f84b11f79003e5148f5500ae3f3400f92b11dc201ac14c8c31110e20fc30983fb0022003c1fb80611f66007c0d98e4508b211847de8fc7033214142ca8fab1f8610cc026852508d21022035ca291eaa007c9588ee100ae1a9430983f7036639140008ae90cde3d74418829d096a02fc526406180ae3f3400f92b1089a3b8202bc01f0c260fdc0d98e45000203647308192803f007c72280571dc20184087806b10661dea035cccd003e391402b8ee100c2000408784b1095a01a47d5919b0bda4bd47538fcd0072124c03580750a4a3f0c28282db1f8d01d65dc869b177901ae1bb8505265d01a6087803900be026c985847f031a094c21140619f7a015c7708ea71f9a018421f8fb280c33f2c02b8ee11d4e3f3400f8e450072466c99a85ed1e4e47bc05686d90002333422a8fc70b3a1fac2ca883b178a25d40b986a91df9015e02b8fbd003e39145fb84591f99015e00f8e45006e3d545fb8fcd00ae30c4444884304be3eac00f8e451f9a3f2c01b8f550c022de202bc01f1c8a0a640e1801f1c8a00dc7aa8fcb05320a7c5308f5c803f007c770806102063ef407a8fcb1d4e3f3436d803f055a01b400092f5095a12c45148f5500460aac7d5805708fa2af47d9806908921eec7e38a730e1501867e5801f1dc23a9c7e686db055a01b40008ccd00c2041c55e4061800226b200fcfcb00c23f3430c80fd017601ac7d9854108963ef47e3801f1f5628a49708f2d1eaa136c7e18df10f8e037c44380090c823f5c3cc8a0b11fe11fc29188530e0212fa00fc0fd003e0ab462288c71eaa14945e88fc280d73f2c07e80bb00d6015c7d58c4501b501ae03680011f7a046437189ac80c301ac04e8faa800301d47e680611dc209a403a80611dc200047228a291eaa1a9407e811701e63eaa08bc0751f9a0184770809d889a3ecc02b8c8c80c3018404e40db94523d5204ec0751f9a02747d984451f4901860308ac51ea902760308f55158a01d47e680611eaa038404e86f914023dcc33c8cff0dee20d40568fcb0bf6000472282ad0da23e94012845b1f8e036c7d58d7904aa189c497893708d2220c41f88e108664ef41f98567096e3f0a06dc47703ed027603082f51ea9018603081171f65018604e8fa5007e000472282a700ea1a9401182611112210c7e680e10da210fc2248fbd1f8e4ac47e58b270556037c06d86551f56018431287790136105c1fc84a10a0a48e46754117813a3e9403a80011c8a1b449588fcb0df20aac02b8faa813b01d47e680011c8a11447de86a5054e008c13084451f6633fc05683f1110e224c41f80e1199a0d9c22d8fc7029e02747e586f301ba045c7ae804b03463eac0cc81ab00c6219468641a38c5e244c62d825c822f333403a8fcd0002391415384451f6602b42288fbd08b63f1c0a78cff07e20d9c04e8fcb0de6037407080610461027626d80750c8a1bdc4148835062a16a203ac07500023914156811680eb2a4c07b8fcb0002391407086d1013201d47aa860118d62224421824d1f7a1bf408188350caa247411a4075855e03dc0008e4501c23334161809d00ea040c7de411781ee3f2a04ec0e11f96000472286d1199a3d740258629058e0b7416f8f7326c24bf40598075022d000607080011f4a0ac415c8fab0532017c4528dcb03460a2a000c1b31f9600dc7aa860101c21b445fb93a91f9a00047708297089a11847de8fb31f8e015c1ef8fab1f86149410988fb05320274618421383663f2c31380371eaa1804024805d081a3d7441f829f125e109a000d3a90bda2fdc7e6803907f206cc0708ccd0002017c02c805b1a1a21947e3844908aa0b6c7d98fbd012633fc7938723094229da000d3a90bda17ac5fb8fcd00720fe40d98fcb006e3d5430080e10da223ec109829905a64f1c7d5862705b63f1c2828fc30a4a35e44978939107e2244206800123b50b6e666844908aa3ecc7de80ad22da3c9c8f7847b22d21f2c3d742d39f9a0b147e3851d089213148f78fb2858b141459d42b983663f2c01b8f550c0203841f882b11f56017c45281a31dc200cc15c8dca8347114c22f8fcd1f7a1bc40d142b9806e3d5401881b31f961b448ed88891086109c15a8f5c856300dc7aa8fa503663f2c368880884ab17fc1568b8522fa35e20d1cccd08ba111c7e38fb30e1a1a0c23b81a304a90a960d9899d1f950a6e72281b31f950a5e22c84531f9a2fdc7d24037806e026415d80c7029221a4047424f818e01f442c80c700fa00dc1588017049d0976234825c849f263c45041b3a7d63e940d98fbd199a0b042288453089e10ec7e68ee11f8e3ecc3418c050ada060c127428b80663b8212ed1911ee506ce160825d0cde06cc049838d114109763778fcd27d63e9412e82b904fb117c770425d8dde3f349f58fa504ba1bac3778fcd27d63e9413e8fab1eba0b04302828b1eaa1854543428b836610c43178055053600c43118d91110e0b7416f883f1ee61a3c16d865f157e3f741b3427d8dde3f341fe825d888a3eca114c0331e81037e7ae80df1dc209747d28ea71f9a0a94314802323b622240e8c84301b5037e7ae81d101be08a47e6825f04d3117c7d2425f80ae11347d941d1854a18a4025802323b6221c41f806d1f56074418c91c884533d7406f86010451037e0118fbd1eba)) (q (ReplayFast.packedGroup 6 0x1f0c464910f027e006c032934b034204da078c099007a1a4c0678a5703ae02ac09b834301e104de0c092230c6103c60a5832d143901c6021843f00e228a480f409b825247d4689407180861134038809b145203c4282851309b62ddc3498f511cb240c467a9027021e4ea409487070bd601a49e3900f0a4a12fc47f89491a261e047ff4069821e078c2828377043a01a416284b081e34f6c99a8e5881375004021809b14523d4204dc44d00e204dc2f585f90c4203c48078b7720624bd428290270e0e04a427d8cf500da057404d85230395026e01f809b0826019c03188651a1a01f42a8415da5ea14148138b77206200843bc819081e311340388b77026e18840788199204d03c681884fb01e104de226919b00e103c609480210342149432b815280e328a47764043826e3cac230912f0d2613b4038817f0a26010c8b892b727b64cd419e91350bf217bc80b8eab21c21f0c90d888d128623340d1912d11aa49644d081d30b3203c419783bf21560fa40ae8a4e83471384576417f826e3cac34984ed14521a4c09b8f2b09da11848978faf202e181c0d1912d0a0a4cd47558027034246c489a84fb12422aa4447800b001221d40bf81510656077487041a385d2144489a818b828a2482038c1371e561184897869309da066c03881af00724cd445c8faf0b5a141480b9135246644b2038c1371e561184897869309da500409b8f2b0d2613b4230912f1d563ebc5149017033646c489a84fb15520024038417fa02e3ebc8558127260d04de0bf91291baa068c87f860508b644bc09b8faf035601f4105803d140241d433c82271d5648dc68e88db113a08c410b91690316025c16682dd05be413c1578a6a846301f401e8dd51619089e01e807d1baa0aec0d481b10c6607bc071420ba25243fc09b8faf00fa066c80b820b0199084e2e787d50b65082e0e98294835706ac06681ab034643fc0bf912908b644bc09b8faf0c0a37540e982f703c63aaa0d5c17f2252043c75581a321fe116c897813703563eba0f6ca3f137106ae07a81a1017504de6ea803b03fe0624041817909b6501c1a09016810704dc041899e831307fc0c441a382fe44a497a81a31f5e28a480b816f25ea14348968513225e145c89a81ab1d56043c0f2c175169906ae011833d21c24ae49d691768347068c0bf912925ea06ac0f2912f03a607b49b2913483db00b426d87c11242221c447888d107e21d44a1815502a2259c3998009033606842f285471d56103408780f3223d07960e98b770a0a080c89a912d21c21f0c2e481a2835706ac0d141cb897e2d4448341ab82fe44a40d58eab0367043c06641ab8c0e4bd426d81a1019a061e07a82a713720024388417f8bbe123c0bf818725e9068e51490168333141497a4145911a250c447802d0e0e0a0c0a24187887e177c22a912f16ee44d4282912d0e0e144c7d784db1452405c0168adf1241060603e80e1269105fe0bf8459174905fe1138f328143028457a4173814211b20b6c7f109c9045e050853c820b02841384103906a08f2080c1c311f503ce01c930a80f7201c03d40df8d26041206dc84500df038403740d989b6134a05fc9cd00fa25e205dc4f90c0a2bc40c340af8c960d6204ec6fd01ee1bea046c1ed0df9022e16a82d9168602ba037c08b032601bc996408b811623e4308408b80de1a145fd8cdb0c36064c9ea808b00fa157408c88a9020e4d8c0f286391e6a1ea4105817f104e0bac3c6406f80de336a045c61719b501d60de86b480c314dc29a863d082d015603e81ca804b27fc0198385011d00463158d2c8003003c7d280111f9a09f40128fcb00223f340078fa5199a000472280371eaa10bc22885491f7a11140358fb2800300447e680251f961b6c0078fa50002333403082ad08a2111422d8f551f7a3ecc7e3806b05463d741578abc804b00040d98e45004a01847aa82990542212c7ae4025801e3e940088fcd04fa333400780111f9a3e942288fbd088a3ecc22d8fc700d601542ab8605004a0fcc46d88ff0ace3f0c164802903663914030832d1ea901560078fa500223f343028025199a11447de84451f66116c7e3806b07e6236c449883f015a06cc72280611eaa00048fd818108ee3eac02a8f5d057a0232035c4db006225aa030c0111f9a003c7d28ccd08a20a9c7de845f06ce3b8422284db12d615247d98031a7ee159c2fa80fb09ae291409f4025801e3e9401880251eaa00dc722401f88d212ba008c011001e3e94000801f032601847d9808b11420e8466d843b00de3ef2008c0111eaa0a9c154829a80c3000400f81930132003c7d280111eaa00c466683971f960aa48ed808b153e221c4508b710dc620fc03e83a11e963ef40638d1f08d2317c722401f801e3e940088f550c1a00c40008ccd05320984443883f1126007c08382b5054a3d747de810f1dc2111c6e38fb300c23eac02ac0550345018623b8ea4803f007c0238fbc802300046668011256608dc1bf82910f75004601b8e45199a3b8407e8011057a05b44c540118002186c136819306760044196918f05da00a493a8f730726261c02bd2230741007e0078fa50002114c21d844f03263b847d98fc7158e0332007c00f003e06cc7228a291eaa01840008057009604047ae4061803e06cc722861300020a6414e8ae91eb9015e00f81b31c8a) (q (ReplayFast.packedGroup 6 0x44840e981ef03f23e84117802d00360994090888f10ea05340cd81e2800701c40218445001e3a740118015223610fc88383d70012181c33b8265110e222c44e883f11ca24f400c80511f421454041817906960ce403e90d5212e4484055801f20da000c8874051803201c43038043088a003c74e802304ca222c49e888f10b6221c00a911b087e441c00480510c0e3a740118265111624f44478875110e239441f889d04b606846778129221e141c00f80f5104607b2028c8e5107e22740218445001e3a7400a911b087e441c00480710c0e096c26d81a109c6443c00f80f5104601e200fc21307ae19dc064899f012e02a4055812b0e8a007c83685230ad21744166863305ba065c29689e921ee4764824401980e2181c0218445001e3a740118265001207fc7d08e9d0046223c0e9885b054e06844178df4802b010c222800f087e002403880151f42006474e84fb00a2074c90d888f10ea019a028c043088a10fc0388009001e005400c872907ae096c066810710462a4a00fc6770b6616ac3db85570d3a10ac368801e80333e8427d9107021e3e8433b80190e0e1c248879097019a3e8401681d3040604dc86a92b90f86223c446888b165e21d44a1893d0b4605443998cfb0a9e047a00cc02d0366080c21290d4802b010c222843f001e441c1eb800900e20054087813303c5005630383d703fe020c00a8509221e1c1c26d825b1d3a008c4118261111a250c4b2833d21a900560ff818902f1003e021843f00122ddc007913f00e2181c97a85130a0a3ee40c59138801f00240388607002a2ddca0092f5001e14148a38b7700323b1c0d084e3025200649dc8b770b2100665bb8e0b007e4cd4087807709b614140f1800f228e066c09481b1035218cc0f780e305324ee200ac00900e2006400a93350a0a016c08784fb1bde01a40f1888f0336057200ac01909f601c4016860700125004021867700b62484447888d111621d442d8943127a0144399869d0ef2005407a80b7034228fc03940b796ee312407340518f8601440cc8eb880a313ec490888f10ea068451f885b005a01cc07a80be802b01c40048019002a13ec490888f10ea048c4468943110e20fc01686070d361b7436a87370e6617943828703016e049408881a1033e151c7518c4b188e103402891f0817f13ec490888f10ea02de066878103a63a3c033c1a102a1016e02d8070802b0064038803f0012181c8cd92f50bd6141405b87990832012400a806300ce062c6f78eb920b221940d0829d019203d44dc40b780124bd4282801916ee01c430391a300b637bc75c81a1016e03d408391651386416205bc1a109f605fc034c02d2571016e303818a80331a4c0388607001250045bb8cc500324bd426d85051f82016c7208069234602dc90d8707111a250c4b287811f2502de7208cc501ea041c8b284b51eb101a6720919b0bd6331401f8b770f3210642098f59002a018c033829d10ca032403e81070476151202dd19b0bd64bd403493c6803301c430380092802010c33b8fa70032390499a810f09b614147e087070a4a016c44388830c5e3d6415a8a6080b71c1c303805b1f264ae42bf896480b7043c2c790eb08610066038800928023e9c01f80430046013400c805b09b614147e087070a4a03c444392b88033008c303867700320a9c05b8261019e223444581d30406233449e8f9319f61f0c18583be80b700248d580710c0e50045bb825b00b6074c1018f9324361f0c4468943119a068c1de8fc10722135453c81cc80b70024038860728023e9c02680cd01ea02da004c043089201c421f913b088a444c2268f3d00b645c48a580771d7e008c004833d14ea486c3e1888d12860cbc8608709149e15343054077a66a043c09981e48013010c22484452226016c8b8914b00e2113479e8607017e071c82d8009224a01340a0829901e6450c270807681e700fc28683ff0bd6464c0b94009838e416c03691712296096c32092f509b614348a180f30e0e002205fc06d1bf603d408382a7017d002601182610282221c004804911fe10b420c40f3853215cc5b2407780861124222911300b645c48a5870700e2008c026852501e22154153807680b7010c22284492226113479e803f1f8a016c99a83ff1d7e18740d0914b09f6060202dc0430892113479e84452226016c9b2914a80b7136c02184491f8a113479e8445222610fc89d87290a3a016c0cd81a11d7e043c0798b4d13fe07ec02c80990919016e02184491f8a052c038802d088a444c2268f3d007e10fc89d8dfb0c0e04fc86087250302043c02d8263111e21d40a881d3169a06a40d8863280b7043c14c81010126016c02c8d0d048e2c820c0c043089201c42268f3d1d7e0a9c3038187005a098c0bfc88f02bb21d4088c11102a1052e038802d008611342248f3d087e44ec3e190ed1242223c43a814b024e0cac860414b82a625a40aa819b1d7e074c1dd4071808611142248071222628a4815413f824e1c2452340f1907e23fc204841f097501c6021844500e2402403283411f4101960218445089a3c8419d806501e104de2d3859f141104460e980cc81e30d0c86a8a0120da446c06f832d212d037e09387090bc50196222844d1e4210fc883810f1d3a008408481110676435401e83d710a2026452c80f103a6030c1a1911b01be) (ReplayFast.packedGroup 6 0x46472d8996805b49d439682b28023186c002801104ce0fec1bf800f005a011c074880b0ffa20140d282d0805b003c1a1834101ea0a4403780d707ae32746628b23182d004619d8011005701bc070805703250046023800f0676077c008400594520aec007800306860d04000833b065a0b5c7c28f951f923e8c1d787090f0a1a649d391dd1292001401588af063a3b7c8bc83911ee226cc8fe400f801e0af403a400f80060d0c1a08001065a3e1438493d31f46003c3bc8389003206b4721400f8682000c30a82bd0cde49cc070800f1c8604c412740198d322c92007cf5b01c20af4150897f01fa0bd476f400d829202c2001c02d08be0d0419680031d9e00b41a18001001e003476684f7154d00361a0832d00063b3c01683f1001a00641a18001001e1f0c640804300a613f42b38eda8087155c00086030e6e252447f82c91db2159c22d8eda805b00b41a0800314523b4a016c341005a28a402184591f35010e0068019001e0d0c1a0800106760cb40218c81039e491a021c3d70f863d8c230828107262a9c7cf81d303b2136c94281210ace321c51985ab0b6220ac20d402d86820cb45148f76801b000c1a1834100020cb4384800d1d9d007607e80728033000c1a0869314521eb2001c3430682000400787c3065a006402880030c422f448a8801f09b600740218f7b1efe19dc383802c80070bd400c803d06860d04000800f0f86180c196800302261c2402c80ab14024f7400f80cf01c20a442f681d30f3e0e443b083bd15462d1446586970c91016638487c30c06016c7cc8f6320d20e4c02c8b99127625240ce8cfa80b711147b3867900b224ec36d8cfa80b3227445787090809014600c8341158a04d2021c7c30e122a9c01686771ecd007e50093dd052247f200ec6db003a2a9c9588f82803b4ac47b7401986860d04000800f0f861a4c19d832d00324f6c011801d00a201643f68043072a0ea402d805d0dbe007c37c82bd23f901761798f9a803f2e241c9801e80b7185437c8e5b168901660288059015a00f41a1805b057605ec065405b8d8e4fda02cc32d0676008c028801d00324f6c1a183410002003c3e180590cf22a9c1c9805b1f6a11447ce405b8002180c3cb89fd0dbe4f9c4594059a7b63d8c2288f6880a30d0c1a08001003a1c24196833b0046006420e800f0f86180c028857b00b22a9c39b8c9d129222bc47f80311ed627f418d82c92762155c97491fb23de243c23b8673117a3d94441862f030901661a08343000213dc1a083430676003c00c832d0046007402893db07ae01aa028d3db00021524021caa7003f3db422d8f62803b00649ed8341065a3ddc00e845b1f0100761a08343065a00649ed8f770676007400f8cff00463d7c33c8ca3015a053c02180311efd010e196834119460d0c000800f0f86180c3838aed005a252436886db11063e0c31282bd0c2a1a1c10086690bed007e27b8000803b4f6c7bb84511ef9006626d800f06860d04000833b065a008c00e8043154e006464e8f6f0da20af400f404386820cb41a18001001e136c19d8023003a1f0c7af8f830cf20af40218cfb127e250c3998779057a02b41a183412562400c5c0404399461b4400fc68723de4ac42c9401d865a0cec01184db06860d04000800f0f861b6c00c8f5f0cf233ec49f894313c5006626d87c30c061c245538737005a252433988ff23de155c1648f6b0ace3db422d8ac51ec5003e1a183410002180c19d832d1eea00640078e33003a3e4c00f8f890c42454426d82ad0db61e1432693a6805b180c274873680471a3c360879e803f38cc15686db0b05007617a8018801f0aec00c803d06860d04000833b065a3dd43848ca9011e22e4024805900be01747c48f8b1eae18bc0e180930ff6003c33b8f411f19003e30188830d6625242348445001e3e342b78f9080330cec1a08a291f120cec1a0845f1da1005639b929912b1003e30184fd0f821cda004c27f1525000e0218445089a000c790800900e2181c00794011db9003e00791b11e85003e49084fb028a223c79c887510b6141499a8e25034228fc1538a34800701c412d8043088a003c1eb8003007600cc7d08e9d002a006403e8107104606844e64019800600740388043088a003c01d8fa1002a446c019801921aa181c132888b127a19dc67d87c3111a250c44788751d3a13ec0d08151024604944b2873303b61c1438187831d3a36a46d2860704b6208c36a81ed01f247c200cc78100110056021844500e2003c001803304b6208c021844500e2181c0078003003a00ec7d080331d3a0994016888f10ea0064021844500e200240078003007600cc21f9107002600740118fa11d3a181c132888f10ea19dc016801f034205340e980150b661edc0df86d1096100567d08e9d04ca223c43a801f034205340e9812b0e8a221c45785d10b2e4524198833f002a435491387f2805b049c19890968047003c021844500e2000c01d8fa104b600cc4118529111e216c07a8e9d00f2068474e401f89b606846774019a21e06842ac4015a12e0e4418e8713221e141c3a28781039d000e021844500e2003c21f9107002a446c00480030c0e006408780cd20da02941eb86070cee07fc1018fa121aa00b41898b0d1802099484b88870e3622740e08b33072241241b283288033043c1eb80ab17ca)))) (q (q (ReplayFast.packedGroup 6 0x445788ff1c6e0e4400a80431c3a2dd40188e988087117c2228e1f19020be42ab91cf1c4100d6514800b006e000c000833b06863b247488e9f008639bc01a85bf122a1f144368ec1115e23fc71b8391002a0e9464082f90aae473c75d40438686000c01b8ec9000228a474f850300160cec7488393001e38dc71388b7007a21d448a81d301be4b1c756403583a607740148e2680630be41d24023801600dc001800106760cb474d8501154e399c011895c80574b1c2228eae805300f49cf402798aa11442228eb700623aba00ac3430029007e01381dd03cd00564d9801e801700dc19680150006002c15e91ff0b6d0066026862f0542316a00ac019002a002c1968a2905ea25f200cc00100420cb41a18029002a180c0058615057a0cec28183f311be24240158019008618d40d080350aa5010e28180210c060fcc46d883f20fe47649dd90350bca29943bc92728033000419683430052140c01080150c060fcc46d802b107e002c15e87c30032179402193bb08be47fc782404380020cb41a18029002a1f0c5f88779001600b630a82bd24f500ae19683430052000400a800b0c2a0af4016863500561f0c5f880358ef219b2015c32d0002005419d81a1017600ac07e8f00805b0cb41a180290002140c01080150c060fcc471887700160cec0d082f712d22cd451f8121005a00d417a8f00806b000400a81a101fa02ea016c523065a0d0c01480010a06005430183f311b620fc1f8800306821f0c0f081dd00321794380802b1e0e3c2478284d909aa102c2ca859308d207dc669402b85ea002a00ac003065a002c30a80150c9e426200ac32d068600a43048001006e000c1968e8100160af419d82f723fe00aa005c32d068600a401b800300020cec01a848f00b600548638e810bfa008402190990a06256446d88e311be227443b885d128624243c281a105ee25a435c8bf1147e01cc2aa802b0472002c2f380f514020b3c831401594520cb41a18029002a1f0c02d8035006e00041a0802d1cfe359c84b802100ba1de4073804508be3c2a022cd6700521f0c301803d00ca02b406481d3008a232485d405d97e2425a016c32d068600a400a87c300b600d401b800300020d040168e75185616dc02e80e70ef22fc202ec03d1cea00bc61580290f86180c2228e77015a03240e98045119239ea022c1f9015a159c9fb803101f617d428d402d865a0d0c0148785065a0d0c01480150f86180c15686db0caa24d44998943127a1cc42f38cfa802b016c01a848f065a0d0c01480370006000419d90891a96421c7398d490c0600b483e80150a06008430183f311be24244a187bd0f0a068417b86b90aaa17943818bef0c5a1b4c48b402d80420114310852f005a420a00ac001006e0cb419d8e7300420d0c01480032112180c8438503002a0fcc2f281d111b9016e19680030676016c84490851452116c83e405b865a0d0c014800300b61f143e190c280b70cb40008003006e0d0c014805d1452019c63b805b2129019e5948e7480bb43048638e7f0c06078417b8a29212d00d61968343005200dc0018001067600d402e8067218211548594067865a0d0c0148001006e00d40338e7d21621e140d085c480cf0cb41a18029067600040018037006a0174033845500b639e2033d08108aa421202ed0c721123a04861805b8f8a14043c281a10e664a440434035865a0d0c01480370006000402d80352132431c7408043808a188429785fd004200b485e4035865a0d0c014860300b600dc000833b008641f48438e73008a188429787850042064401a4043865a00dc02d8043145239d2021c32d068600a43e1833b000200dc02d805d0006026c021804500cd010e01490970db21e14021815b046609e43ad8bca80cf00040d0832d068600a4310852f21761e142e2405da122420473c80450c4214bc04d90ae80b70cb41a18029006e000c000833b00b6114484090b30f8631da02dc23f11be24244a188e310ba21dc281802f218e3a0485a878503421ae42aa8a3f0bca1ce424f862c80b300f48fd80ad0476032202bc4fb0342008409f4055902e38da029c1a104490146157916480871e140d08bcd0712287a002c5fd09f62aec0024035a1064c3c745402d8f0a0642015d08903ba3c32008c7092559003e0ee8027024e1c241c9812f02a900163c2822480070b5c002861b06760cb41a1800f06fe0abc0018011043600b456c400f800a186c19d881303be34b430d800510260cec0ef81bd0c5500367498e8509ce39ca002c047067600ac1a180470b3601bc07080050c36000419d832d057a0aec14886a701ae31541eb8c49185e30a461586730c5218242c24005801e001419d802b0676077c00640198fb62d22002c06d06860dfc15780050482086c3dd401192960a42007d2b306fe08dc0574005845a0a42001c2bd0c360cec196806f05da00d402380b316aa4bf44d883aa80030cec002838700024acc00783870706000c0158046800701540d3400194520d0c1a0800100060cb47c28709000a0e1c1c480c71c861de400c8fa2800b010c5628341000a000c0088e431f46003c1a18fc900a20abc7ad86990545014600883430682000c00780051c863f241568aa10f0a0002021c34306820004001800f00223f240028e4319923b7c07e804301ce1e144cc40438df2) (q (ReplayFast.packedGroup 6 0xac00e80a7043208841e992cd00160c8c104835f0642167c2d3801b00c61f92015c01d043208841e983d1259a00ec1b7800b041204dc1b885a709bd007600e800d07a200ac01d815f03e604140ca402b80020f4c1e8835d02d90076558800d806a0f4c0158033049204b400e810f259a00dc006804b0eaa156a006c03507a60924096802b006e2b8c0e283cb0066088c00e810900fa0f44966838f027a00343aa83310e8a028c2af400d81c20f4401a802b07a60924096807d006e000496687ed168e371c905800d1a6100de00088270e920dc4076402b80660f4c1248035025a088c00e810f07a207a4015834500961fc2019c033006b169c96681b4806700d40198d6c806b092403e80c700fe0f4c5dd401d80fa4b3400e85a708e90076124801d023600ce1e9915e804f07f409d401d803a039406289cf004e4efc1928760804f0f440708006803b09240e4811d00fe030c062801d2642028403e92cd07a62b8c2d387de804b026445082430119008e07b8156802f30040668a2b004d003e03e8247006a010c1c2802507120dbc1c08033035e16642d1800f259a005c0f8833f00460c14048805901b1005e218801700021a34102803712d60c1201bcb93189e4bcc1464033806a06a40d7824700fa02f40279370804b00cc0f78022802300dc4b5400f806a091c03e93350072016c2d1936d23c2087c3fc81a90022009404080ef001e1232012c247006a4cd42d1805b007201f40128206802311fc02f801080b705a45374035806a010e1ad886b00fa085201ac5a30b32010c0c680350a720ddc57591b680870e242d18752806b063412387b3008605640b281eb00c603ac01a80610be643f202cc18d0a6a14e43b6816a80af026404e4055853219bc0064053960e0b0a028c09911de1eea001c0030115013e0018142809b000c0c1404b8006041a024c00301d1011600180888087000c474403d80060da201bc003134900d6001804e8063000c344402f80060912016c003021900ae001857c8053000c4804027800611c2011c0030731008600182be803f000c115401d800647da00ac00301b9004600182470e29003e001803927524cd421883990bda187421b87eb05c100360068299018e0e040068299018e01f4004400d80020b92005c001069d001e04c8ae5259e02ba002c00300662c34066822900f64b340fb400387ce0f840574001800a00540038001001a008400581270006007451490f9034213ec4b4921702fa21bc1a8801110ae0144791904b001e012c88480ff00e50076006804d000a005400380010042002c09380031452068427d896902fa21bc0088857003a3c8a00cc3d11141001600280070002002c00680210a06182413b40158002002c00680070c0600143e1805680230014005800307220e4c00a906e801f000400281dd000e0034010800b024e000c007801102aa41bc1a8919d1a3e0144880904b013e012c42340078002003400c8005001600dc1a1801f057a185432781a1024e47fc0108f2514be07740a6887110de218442b80070181007e00c83431452446c00682ad0002068447a89e6800f001c0394019800a000400680210016049c001834306820fc400c8699034249a40a985e10bba0ebc436883f115e0c741c9907b05ea16ec4b691911a3e11a45c191268033181400680010016049c0d084f924d10016000800d03420cec0018343000a43d451490d90c0a0004005812706821dfc9344005867628a4000800b001a001433d8021024e0d0c1a08023003e435415e802b115e350c4b4802110de215c07e835100f201cc13980491e3a40f2002c00d0016000c000833b000a006498793d321e5006619d8003000a435c006800b0cf60002002c00d0002068400c8a29057a00140e98603001600040068021024e0cec1a18341005600bc01688af1a860d445148021024e00a44688026805f049c3bc877f041e054a015c86d0efe054a014c4c11e21009e01e80c91a1a025c78e8b7b1079008e00681a10001007e006800b261e000200cca2900160004006867b06760004005800d261e4352002c01f0cf2009c30180191452009c0058001006e0cec1a0800521a90066514800b0e120034000833b06860d0415e86150052008c93986250c6a40f4866884f003100a63bc877f00a5009e301800105ee0032011c2bd2645007e000800d003e000400680210016049c011815510da22bc71b839114520cec788801520cd008e27d8000803f180c17b400d806a0cec00f803714523a141a18001065a117c2228e1b1d0e00f496381d30019007e01a8a290002002c093803700060d0c1a08023003e3a840218e71005e0e4c33c8029004e0554436889d115e0cd416583171cca0b741a882af0375009e750845f1c52136c0138afa8053007c5148ea103a60774714803d0055007e51486030f8600a428185bf154e007c0e98e17007a11149638e6a80531f0c38481271cce2a9c1c980df09b6140457d81d900aa3a5474d85671c3a074c02c85aa804700d45148001001600dc001833b06860d0401880430f8600a42df8023041a295a014c1d30052384a021cb2d1d4100c601a8a29006e0d0c0188ea10086117c7144043806a0cb400a8a01005203843b08944806300d400580010e12180c3e18031129213ec39b4031806a28a400580370006) (ReplayFast.packedGroup 5 0x8ec5c58b1d16362c7c293811716224e041d8873d117e47041088b16802f01f44f3401380fa02640c7834c80230e1c002400f80fa063a001c099000a0a145734001800a0e1c1c280990002000c046400d800202d2005c37f0009002647c88850eed0016002838315260024006807d001200141358d8b0016003c50b8aa0801f01f40048d8b00160bf456e854f15c1002e005800f00122a4c184800504d60e044b8400f80121b44696807d1b15002e00288390016478400486d1000a003c549819b018e015441c8259013206dc0b0801506d6489c12c81d5051d003e0048a93001b0c244c5400b83361d0a004ca9300122c6c002800b0e2e0452005c00507020e0c675400981c22c6a002c00901c23ea2001c83519d5000615b80f70526040c000919106fe0012000c293106a015c24780f702060b0415b8003001e0034000800b01c2295c4c5804113ce2c442e080d507e249b40dc8595162d003e1c592e7012a02ba006c385001a1994675400d801619942d1800f0e85000600182c10016199404c80e10f0203341258001015e2d0c3d98ceb01c20334330919b0cca20d42d18b13002e0042001c0f70cca198415b80e10026000c0b7800d13361dba001c103268e000a006c16302ee0dfc00640138cca0e143a1400d95560d62005c665070a0adc1bf80e119d620d42eb8219012a0d62002c0e101a5000e0708ceb07160d62000c0010eaa00043a4800480030f4c0008019041a169c0098003000b4b34507400180020064001800d07a60db400580050045002e00c83d30016000c1b6800d003a00fc00d8027099d007696680030026299c0018385002600649668b9c803700fc42291ab1595001600d8003001a2ac407b869f0d4220a400092cd0b3e1f348f78099013a00a40168719000a12ac09c8052803720a4001801b138a2d8c6c1401b905209d43c386f68033000c9668013070a2d4a009c3870007004c03a800302ce05d496681468027000c0b38175259a051c001902d03d607d40b8815f001a0f4421c80188007000c1e9800d07a24b34102800b0066004c33e825103ee21640b692010d79004e019800d008e03dc41483ac800700341e888a10036000c00983d30076002c3d1800d07a22d7434f804d0049000e00d83d3001a0f4400e800b005607e4019800301b630040ca400390520f4c006892b046619f413a8021003e000c5654033801a0062015c3d3003a002c000801b001a40b4011802781b610a4565402390523004076401d803600341e8802702ce011c1c780231141006e015801d014e086411083d3001a006c0ff815f065e3c6441080eb0079006e1b8836f0002))) (q (ReplayFast.packedGroup 3 0x25340c94009832620ac00b89f50d921a9c3418017091200140098dc704f6064c415801519b610a40258a0d12ae0214752800900334cb412b810b021e00bc05c4017808e004c9138cdb00a2064c41593268027064c41587e30ba6064c3f18ac3008d00460228192800f002c0378006801f003c3dd4003800602ba000c003000200141bf800f8006001400783870f11003e0018995000a0e142a78d2913e5000e002807d01320d340c7804b001e000c4f38b1d0eaa1b2a007c003000a02641a6800f069a0a24967804b00621cea001c26b0022184400980170022000c0028099069a0a1c13792cf050a01f4070825701a2) (q (ReplayFast.packedGroup 2 0xa000c00700020012003c00b15c900061bf80af000e00340004007800a086c00480070016003a004c0090022183c02480048023002430b8193105600140258099002627c40084013a59a122496489468023004c00280090c2e012c042806f0326255c04c836d070e20ac2f58ea5120a2b0c00c80108027) (ReplayFast.packedGroup 0 0x10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37690 : (runProg 6 (evenMask 217) (s37690,get4 s37690 0) p37690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h86 h88 h90 h92 h100 h102 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have good : Claims4 f s37690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3254 127),Z7246,(R u1 Z3 1)⟩,⟨Z716,(R (R Z4981 u36 36) u100 100),Z716,Z716⟩,⟨Z1765,Z5883,Z1765,Z1765⟩,⟨(R u49 Z2545 49),Z6696,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z175,Z3463,Z7581,Z175⟩,⟨(R Z940 u17 17),Z5172,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2015,Z6078,Z2015,Z2015⟩,⟨(R u113 Z2731 113),Z6816,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3699,Z7746,(R u24 Z369 24)⟩,⟨(R u24 Z1191 24),(R (R Z5365 u22 22) u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2155,Z6228,Z2155,Z2155⟩,⟨Z2912,Z6960,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z525 15),Z4781,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5683,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2352,Z6520,Z2352,Z2352⟩,⟨Z3082,Z7103,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3272 63),Z7276,(R u1 Z37 1)⟩,⟨(R u79 Z748 79),Z5030,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1874 38),Z5963,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2577 113),Z6725,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3521,Z7602,(R u1 Z206 1)⟩,⟨(R u24 Z976 24),(R (R Z5206 u22 22) u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2064,Z6117,Z2064,Z2064⟩,⟨Z2790,Z6847,Z2790,Z2790⟩⟩,⟨⟨Z406,Z3763,Z7774,Z406⟩,⟨(R u90 Z1264 90),(R (R Z5392 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2188 u108 108),Z6272,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2955 113),Z6998,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4810,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1490,Z5748,Z1490,Z1490⟩,⟨Z2386,Z6554,Z2386,Z2386⟩,⟨(R u63 Z3140 63),Z7134,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,Z7345,(R u65 Z69 65)⟩,⟨(R u15 Z766 15),Z5050,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1928 38),Z6008,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2636 113),Z6745,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3579,Z7627,(R Z268 u22 22)⟩,⟨(R u92 Z1016 92),Z5288,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R Z2108 u33 33),Z6154,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z2840 127),Z6879,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3816,Z7832,(R u65 Z449 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R Z5414 u22 22) u86 86),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u44 Z2246 44),Z6336,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u90 Z2998 90),Z7034,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4910,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1527 90),(R (R Z5781 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6588,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,Z7160,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,Z7413,(R u65 Z126 65)⟩,⟨(R (R Z887 u17 17) u22 22),Z5090,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R u38 Z1944 38),Z6036,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2686,Z6776,Z2686,Z2686⟩⟩,⟨⟨(R u79 Z328 79),Z3639,Z7709,(R u79 Z328 79)⟩,⟨Z1141,(R (R Z5325 u22 22) u86 86),Z1141,Z1141⟩,⟨(R u44 Z2139 44),Z6198,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u24 Z2877 24),Z6900,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z492,Z3879,Z492,Z492⟩,⟨(R u92 Z1375 92),Z5493,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2318,Z6428,Z2318,Z2318⟩,⟨(R u63 Z3035 63),Z7071,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z690,(R (R Z4939 u22 22) u86 86),Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5843,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),Z6632,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3222,Z7195,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3258 127),Z7254,(R u1 Z9 1)⟩,⟨Z720,Z5006,Z720,Z720⟩,⟨(R (R Z1787 u33 33) u36 36),Z5915,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u49 Z2549 49),Z6704,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z184,Z3489,Z7586,Z184⟩,⟨Z950,Z5191,Z950,Z950⟩,⟨Z2027,Z6090,Z2027,Z2027⟩,⟨(R u113 Z2739 113),Z6832,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z383,Z3729,Z7752,Z383⟩,⟨(R u24 Z1201 24),(R (R Z5369 u22 22) u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2169,Z6242,Z2169,Z2169⟩,⟨(R u49 Z2921 49),Z6967,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4788 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5706,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u38 Z2359 38),Z6527,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3099,Z7118,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3292 127),Z7281,(R u1 Z41 1)⟩,⟨(R u79 Z752 79),Z5035,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1886,Z5970,Z1886,Z1886⟩,⟨(R u49 Z2598 49),Z6730,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3536,Z7608,(R u65 Z225 65)⟩,⟨(R u24 Z983 24),Z5215,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6126,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6856,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3771,Z7800,(R u1 Z415 1)⟩,⟨(R Z1287 u81 81),(R (R Z5399 u22 22) u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2198 44),Z6284,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2965,Z7012,Z2965,Z2965⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4862 u36 36) u100 100),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1495,(R (R Z5766 u36 36) u100 100),Z1495,Z1495⟩,⟨(R Z2395 u102 102),Z6559,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3154 127),Z7143,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z88,Z3324,Z7359,Z88⟩,⟨(R u79 Z786 79),Z5054,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1932 38),Z6018,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2654,Z6749,Z2654,Z2654⟩⟩,⟨⟨(R Z295 u102 102),Z3596,Z7631,(R Z295 u102 102)⟩,⟨(R (R Z1044 u17 17) u22 22),Z5299,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2113,Z6162,Z2113,Z2113⟩,⟨(R u127 Z2849 127),Z6883,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,Z3842,Z7849,Z459⟩,⟨(R u90 Z1332 90),Z5447,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u44 Z2254 44),Z6405,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u90 Z3004 90),Z7040,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z657 79),Z4917,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1533 90),(R (R Z5785 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u44 Z2466 44),Z6596,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3208,Z7170,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3399,Z7445,(R u65 Z130 65)⟩,⟨(R u90 Z905 90),Z5137,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1977,Z6044,Z1977,Z1977⟩,⟨Z2695,Z6784,Z2695,Z2695⟩⟩,⟨⟨(R u79 Z340 79),Z3647,Z7715,(R u79 Z340 79)⟩,⟨Z1168,(R (R Z5345 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2143,Z6206,Z2143,Z2143⟩,⟨Z2888,Z6909,Z2888,Z2888⟩⟩,⟨⟨Z498,Z3883,Z498,Z498⟩,⟨Z1393,Z5601,Z1393,Z1393⟩,⟨Z2327,Z6440,Z2327,Z2327⟩,⟨(R u127 Z3050 127),Z7075,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z702,(R (R Z4944 u22 22) u86 86),Z702,Z702⟩,⟨Z1606,Z5851,Z1606,Z1606⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6648,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3226,Z7218,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3263 127),Z7263,(R u65 Z20 65)⟩,⟨(R u15 Z732 15),(R (R Z5013 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z5954,Z1808,Z1808⟩,⟨(R u113 Z2569 113),Z6712,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3496,Z7590,(R Z191 u100 100)⟩,⟨(R Z965 u81 81),(R (R Z5197 u22 22) u86 86),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z2032 38),Z6098,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2750,Z6837,Z2750,Z2750⟩⟩,⟨⟨Z394,Z3739,Z7758,Z394⟩,⟨Z1235,(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),Z1235,Z1235⟩,⟨Z2179,Z6256,Z2179,Z2179⟩,⟨(R u49 Z2930 49),Z6982,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4793 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R (R Z5713 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2367,Z6534,Z2367,Z2367⟩,⟨(R u92 Z3112 92),Z7124,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3296 127),Z7291,(R u1 Z45 1)⟩,⟨(R u79 Z757 79),Z5040,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z5988,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u113 Z2621 113),Z6735,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3555,Z7614,(R u65 Z233 65)⟩,⟨Z999,(R (R Z5258 u36 36) u100 100),Z999,Z999⟩,⟨(R (R Z2082 u100 100) u102 102),Z6134,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u63 Z2808 63),Z6865,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3794,Z7813,(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5404 u22 22) u86 86),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2235,Z6292,Z2235,Z2235⟩,⟨(R Z2987 u26 26),Z7018,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u92 Z608 92),Z4883,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1500,(R (R Z5771 u36 36) u100 100),Z1500,Z1500⟩,⟨(R Z2399 u102 102),Z6566,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3165 127),Z7150,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3343,Z7375,(R u1 Z101 1)⟩,⟨(R u79 Z790 79),(R (R Z5073 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1936 38),Z6024,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2670 u36 36),Z6755,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3614,Z7690,(R (R Z299 u86 86) u102 102)⟩,⟨Z1063,(R (R Z5316 u22 22) u86 86),Z1063,Z1063⟩,⟨(R Z2130 u97 97),Z6170,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2859,Z6890,Z2859,Z2859⟩⟩,⟨⟨(R Z482 u26 26),Z3849,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1341,Z5463,Z1341,Z1341⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6410,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3008,Z7050,Z3008,Z3008⟩⟩,⟨⟨Z669,Z4925,Z669,Z669⟩,⟨Z1542,Z5824,Z1542,Z1542⟩,⟨Z2495,Z6608,Z2495,Z2495⟩,⟨Z3213,Z7178,Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z162,Z3415,Z7458,Z162⟩,⟨Z922,Z5147,Z922,Z922⟩,⟨Z1990,Z6060,Z1990,Z1990⟩,⟨(R Z2699 u100 100),Z6792,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3671,Z7729,(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),(R (R Z5352 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2147 44),Z6220,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2899,Z6916,Z2899,Z2899⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4735 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5615 u36 36) u100 100),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2338,Z6446,Z2338,Z2338⟩,⟨(R u127 Z3061 127),Z7080,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z707,(R (R Z4948 u22 22) u86 86),Z707,Z707⟩,⟨Z1712,Z5857,Z1712,Z1712⟩,⟨(R u113 Z2530 113),Z6664,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),Z7223,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3268 63),Z7270,(R u65 Z28 65)⟩,⟨(R u79 Z744 79),(R (R Z5017 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5959,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2573 113),Z6718,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3505,Z7595,(R u1 Z195 1)⟩,⟨Z970,(R (R Z5202 u22 22) u86 86),Z970,Z970⟩,⟨Z2039,Z6106,Z2039,Z2039⟩,⟨(R u38 Z2761 38),Z6842,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R Z402 u88 88),Z3759,Z7766,(R Z402 u88 88)⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R Z2183 u108 108),Z6264,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2946 113),Z6993,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z562,(R (R Z4797 u22 22) u86 86),Z562,Z562⟩,⟨Z1471,Z5736,Z1471,Z1471⟩,⟨Z2378,Z6542,Z2378,Z2378⟩,⟨(R u63 Z3126 63),Z7129,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3300 127),Z7330,(R u65 Z65 65)⟩,⟨(R u15 Z762 15),Z5044,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1923 u97 97),Z5996,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2632 113),Z6740,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z244,Z3561,Z7619,Z244⟩,⟨Z1006,(R (R Z5271 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2096,Z6142,Z2096,Z2096⟩,⟨(R u63 Z2824 63),Z6871,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,Z7820,(R u65 Z440 65)⟩,⟨(R u90 Z1324 90),(R (R Z5409 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2240 u108 108),Z6314,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2991 u26 26),Z7024,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),Z4899,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,(R (R Z5776 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6576,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3182,Z7155,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3355,Z7385,(R u65 Z115 65)⟩,⟨(R u79 Z794 79),(R (R Z5084 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1940 38),Z6028,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2678,Z6761,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z315 15),Z3620,Z7696,(R u15 Z315 15)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5321 u22 22) u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2135 u97 97),Z6184,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2871,Z6895,Z2871,Z2871⟩⟩,⟨⟨Z486,Z3868,Z486,Z486⟩,⟨(R Z1364 u28 28),(R (R Z5468 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2300,Z6418,Z2300,Z2300⟩,⟨Z3012,Z7065,Z3012,Z3012⟩⟩,⟨⟨Z682,Z4931,Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5837,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2504,Z6622,Z2504,Z2504⟩,⟨Z3218,Z7185,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3456,Z7486,(R Z166 u36 36)⟩,⟨Z936,(R (R Z5153 u36 36) u100 100),Z936,Z936⟩,⟨Z2006,Z6068,Z2006,Z2006⟩,⟨(R u49 Z2707 49),Z6811,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3684,Z7739,(R u24 Z359 24)⟩,⟨(R u24 Z1187 24),(R (R Z5360 u22 22) u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u44 Z2151 44),Z6224,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2908 u88 88),Z6929,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z507,(R (R Z4768 u22 22) u86 86),Z507,Z507⟩,⟨(R u92 Z1428 92),(R (R Z5665 u36 36) u100 100),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2347,Z6498,Z2347,Z2347⟩,⟨Z3071,Z7098,Z3071,Z3071⟩⟩,⟨⟨Z712,(R (R Z4956 u36 36) u100 100),Z712,Z712⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z5865,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2541,Z6672,Z2541,Z2541⟩,⟨(R u127 Z3250 127),Z7238,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3255 127),Z7247,(R u1 Z4 1)⟩,⟨Z717,Z4991,Z717,Z717⟩,⟨Z1783,Z5890,Z1783,Z1783⟩,⟨(R u49 Z2546 49),Z6698,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z178,Z3465,Z7582,Z178⟩,⟨(R Z941 u17 17),Z5178,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2016,Z6080,Z2016,Z2016⟩,⟨(R u113 Z2732 113),Z6817,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3703,Z7747,(R u24 Z372 24)⟩,⟨(R u24 Z1192 24),(R (R Z5366 u22 22) u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2156,Z6230,Z2156,Z2156⟩,⟨(R u49 Z2914 49),Z6961,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4784 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5692,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u38 Z2356 38),Z6524,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u44 Z3083 44),Z7104,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3273 63),Z7277,(R u1 Z38 1)⟩,⟨(R u79 Z749 79),Z5032,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1879 38),Z5964,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2593,Z6727,Z2593,Z2593⟩⟩,⟨⟨(R u1 Z211 1),Z3522,Z7604,(R u1 Z211 1)⟩,⟨(R u24 Z977 24),(R (R Z5207 u22 22) u86 86),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2065,Z6118,Z2065,Z2065⟩,⟨(R Z2800 u102 102),Z6853,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3765,Z7780,(R u1 Z408 1)⟩,⟨(R u90 Z1265 90),(R (R Z5393 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨(R u113 Z2956 113),Z6999,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u44 Z583 44),Z4856,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1491,Z5752,Z1491,Z1491⟩,⟨Z2387,Z6556,Z2387,Z2387⟩,⟨(R u127 Z3151 127),Z7135,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,Z7346,(R u65 Z70 65)⟩,⟨(R u15 Z767 15),Z5051,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1929 38),Z6014,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2645,Z6746,Z2645,Z2645⟩⟩,⟨⟨Z275,Z3589,Z7628,Z275⟩,⟨(R Z1019 u88 88),Z5292,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2109 u33 33),Z6156,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z2841 127),Z6880,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3823,Z7837,(R u65 Z450 65)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R (R Z5415 u22 22) u86 86),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u44 Z2248 44),Z6344,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u90 Z3001 90),Z7035,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4914,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,(R (R Z5782 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6590,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3195,Z7162,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3376,Z7421,(R u65 Z127 65)⟩,⟨(R (R Z888 u17 17) u26 26),Z5101,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u38 Z1946 38),Z6038,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2688,Z6777,Z2688,Z2688⟩⟩,⟨⟨(R u79 Z331 79),Z3641,Z7710,(R u79 Z331 79)⟩,⟨Z1142,(R (R Z5326 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u44 Z2140 44),Z6200,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u24 Z2878 24),Z6901,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u90 Z495 90),Z3880,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1376 92),Z5495,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2319,Z6434,Z2319,Z2319⟩,⟨(R u63 Z3037 63),Z7072,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z691,(R (R Z4940 u22 22) u86 86),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5845,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),Z6640,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3223,Z7199,Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3259 127),Z7255,(R u1 Z12 1)⟩,⟨Z721,Z5008,Z721,Z721⟩,⟨(R (R Z1788 u33 33) u36 36),Z5919,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u49 Z2550 49),Z6706,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z188,Z3491,Z7587,Z188⟩,⟨Z951,(R (R Z5193 u22 22) u86 86),Z951,Z951⟩,⟨Z2028,Z6092,Z2028,Z2028⟩,⟨(R u113 Z2743 113),Z6833,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z386,Z3733,Z7753,Z386⟩,⟨(R u24 Z1202 24),(R (R Z5370 u22 22) u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2170,Z6244,Z2170,Z2170⟩,⟨(R u49 Z2926 49),Z6968,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u92 Z1437 92),(R (R Z5709 u36 36) u100 100),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u38 Z2362 38),Z6528,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u92 Z3101 92),Z7119,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3293 127),Z7287,(R u1 Z42 1)⟩,⟨(R u79 Z753 79),Z5036,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1897 u33 33),Z5978,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2606 49),Z6731,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3546,Z7609,(R u65 Z226 65)⟩,⟨Z986,Z5219,Z986,Z986⟩,⟨(R (R Z2078 u100 100) u102 102),Z6128,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6860,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z420 1),Z3773,Z7801,(R u1 Z420 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z5400 u22 22) u86 86),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2229,Z6286,Z2229,Z2229⟩,⟨Z2966,Z7013,Z2966,Z2966⟩⟩,⟨⟨Z602,(R (R Z4864 u36 36) u100 100),Z602,Z602⟩,⟨Z1496,(R (R Z5768 u36 36) u100 100),Z1496,Z1496⟩,⟨(R Z2396 u102 102),Z6560,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3162 127),Z7144,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3325,Z7360,(R u1 Z91 1)⟩,⟨(R u79 Z787 79),(R (R Z5057 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1933 38),Z6019,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2665,Z6751,Z2665,Z2665⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3598,Z7632,(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5301,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2115,Z6164,Z2115,Z2115⟩,⟨(R u127 Z2850 127),Z6884,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z472,Z3843,Z7850,Z472⟩,⟨(R u90 Z1333 90),Z5453,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2255 44),Z6407,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3005,Z7043,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z658 79),Z4920,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,(R (R Z5786 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u44 Z2467 44),Z6598,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3209,Z7171,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z139,Z3403,Z7446,Z139⟩,⟨(R u90 Z910 90),(R (R Z5138 u36 36) u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1978,Z6050,Z1978,Z1978⟩,⟨(R Z2696 u100 100),Z6785,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3649,Z7716,(R u79 Z341 79)⟩,⟨Z1171,(R (R Z5348 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2144,Z6210,Z2144,Z2144⟩,⟨Z2891,Z6913,Z2891,Z2891⟩⟩,⟨⟨(R u90 Z499 90),Z3884,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5607,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2328,Z6442,Z2328,Z2328⟩,⟨(R u127 Z3051 127),Z7076,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z704,(R (R Z4945 u22 22) u86 86),Z704,Z704⟩,⟨(R Z1629 u28 28),Z5853,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2525 113),Z6652,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3227,Z7219,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3265 63),Z7265,(R u65 Z21 65)⟩,⟨(R u15 Z741 15),(R (R Z5014 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z5956,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2570 113),Z6713,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3498,Z7591,(R Z192 u100 100)⟩,⟨(R Z966 u81 81),(R (R (R (R Z5198 u22 22) u36 36) u86 86) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z2033 38),Z6100,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2753,Z6838,Z2753,Z2753⟩⟩,⟨⟨Z397,Z3741,Z7763,Z397⟩,⟨Z1247,(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100),Z1247,Z1247⟩,⟨Z2180,Z6258,Z2180,Z2180⟩,⟨(R u49 Z2932 49),Z6985,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4794 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,(R (R Z5715 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u38 Z2368 38),Z6536,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u92 Z3115 92),Z7125,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3297 127),Z7292,(R u65 Z62 65)⟩,⟨(R u15 Z759 15),Z5041,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z5990,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u113 Z2622 113),Z6737,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3557,Z7615,(R u65 Z237 65)⟩,⟨Z1000,Z5265,Z1000,Z1000⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨(R u63 Z2814 63),Z6866,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z429,Z3795,Z7815,Z429⟩,⟨(R u90 Z1319 90),(R (R Z5405 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2236 u108 108),Z6298,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2988 u26 26),Z7019,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z613 u108 108),Z4890,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1503,(R (R Z5772 u36 36) u100 100),Z1503,Z1503⟩,⟨(R Z2400 u102 102),Z6568,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3166 127),Z7151,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3345,Z7380,(R u1 Z103 1)⟩,⟨(R u79 Z791 79),(R (R Z5076 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1937 38),Z6025,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2671 u36 36),Z6756,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3615,Z7693,(R u15 Z308 15)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2131 u97 97),Z6172,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2860,Z6891,Z2860,Z2860⟩⟩,⟨⟨(R Z483 u26 26),Z3854,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1355,(R (R Z5465 u36 36) u100 100),Z1355,Z1355⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6412,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u90 Z3009 90),Z7051,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z671,(R (R Z4927 u36 36) u100 100),Z671,Z671⟩,⟨(R u90 Z1545 90),Z5826,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2501 u108 108),Z6616,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3214,Z7180,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3417,Z7459,(R Z163 u36 36)⟩,⟨Z925,(R (R Z5150 u36 36) u100 100),Z925,Z925⟩,⟨Z2001,Z6062,Z2001,Z2001⟩,⟨Z2700,Z6807,Z2700,Z2700⟩⟩,⟨⟨Z349,Z3672,Z7730,Z349⟩,⟨(R Z1179 u88 88),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2148 44),Z6221,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2902,Z6921,Z2902,Z2902⟩⟩,⟨⟨Z503,(R (R Z4741 u36 36) u100 100),Z503,Z503⟩,⟨(R u92 Z1425 92),(R (R Z5653 u36 36) u100 100),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2339,Z6448,Z2339,Z2339⟩,⟨(R u127 Z3062 127),Z7081,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z708,(R (R Z4949 u22 22) u86 86),Z708,Z708⟩,⟨(R (R Z1736 u33 33) u36 36),Z5858,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2531 113),Z6666,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3247 63),Z7224,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u63 Z3269 63),Z7271,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z745 79),(R (R Z5018 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1817 u97 97),Z5960,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2574 113),Z6720,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3506,Z7596,(R u1 Z199 1)⟩,⟨(R u24 Z971 24),(R (R Z5203 u22 22) u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z2044 38),Z6108,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u38 Z2767 38),Z6844,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z403 u88 88),Z3760,Z7767,(R Z403 u88 88)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R Z2184 u108 108),Z6266,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2947 113),Z6994,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z565,(R (R Z4798 u22 22) u86 86),Z565,Z565⟩,⟨Z1478,Z5737,Z1478,Z1478⟩,⟨Z2380,Z6544,Z2380,Z2380⟩,⟨(R u63 Z3127 63),Z7130,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3316,Z7331,(R u65 Z66 65)⟩,⟨(R u15 Z763 15),Z5045,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1925 38),Z5998,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2633 113),Z6741,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3572,Z7620,Z247⟩,⟨(R u92 Z1010 92),(R (R Z5273 u36 36) u100 100),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨(R Z2104 u33 33),Z6144,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z2826 63),Z6872,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3810,Z7827,(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R (R Z5410 u22 22) u86 86),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2241,Z6316,Z2241,Z2241⟩,⟨Z2992,Z7026,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z630 15),Z4904,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5777 u36 36) u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6578,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3184,Z7156,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,Z7392,(R u65 Z116 65)⟩,⟨Z864,(R (R Z5085 u22 22) u86 86),Z864,Z864⟩,⟨(R u38 Z1941 38),Z6030,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2680,Z6762,Z2680,Z2680⟩⟩,⟨⟨(R u15 Z317 15),Z3632,Z7703,(R u15 Z317 15)⟩,⟨(R Z1075 u81 81),(R (R Z5322 u22 22) u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2136,Z6190,Z2136,Z2136⟩,⟨(R u24 Z2872 24),Z6897,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u90 Z488 90),Z3874,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1366 u28 28),(R (R Z5469 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2303,Z6420,Z2303,Z2303⟩,⟨(R u63 Z3023 63),Z7066,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z683,Z4933,Z683,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5838,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2505 u108 108),Z6624,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3219,Z7186,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3458,Z7488,(R Z167 u36 36)⟩,⟨Z937,(R (R Z5155 u36 36) u100 100),Z937,Z937⟩,⟨Z2007,Z6070,Z2007,Z2007⟩,⟨(R u49 Z2718 49),Z6812,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z364,Z3686,Z7741,Z364⟩,⟨(R u24 Z1188 24),(R (R Z5361 u22 22) u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u44 Z2152 44),Z6225,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2909 u88 88),Z6930,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z512,Z4769,Z512,Z512⟩,⟨(R u92 Z1429 92),(R (R Z5666 u36 36) u100 100),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2348,Z6500,Z2348,Z2348⟩,⟨Z3073,Z7099,Z3073,Z3073⟩⟩,⟨⟨Z713,Z4960,Z713,Z713⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z5868,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2542 49),Z6690,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),Z7240,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3256 127),Z7249,(R u1 Z5 1)⟩,⟨Z718,Z5001,Z718,Z718⟩,⟨Z1785,Z5891,Z1785,Z1785⟩,⟨(R u49 Z2547 49),Z6700,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z179,Z3467,Z7584,Z179⟩,⟨Z948,Z5179,Z948,Z948⟩,⟨Z2019,Z6086,Z2019,Z2019⟩,⟨(R u113 Z2733 113),Z6829,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z375,Z3704,Z7748,Z375⟩,⟨(R u24 Z1199 24),(R (R Z5367 u22 22) u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2167,Z6232,Z2167,Z2167⟩,⟨(R u49 Z2917 49),Z6962,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4786 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5701,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u38 Z2357 38),Z6525,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u44 Z3085 44),Z7105,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3274 63),Z7279,(R u1 Z39 1)⟩,⟨(R u79 Z750 79),Z5033,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1880 38),Z5966,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2594,Z6728,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3524,Z7605,(R u1 Z213 1)⟩,⟨Z980,Z5210,Z980,Z980⟩,⟨Z2066,Z6119,Z2066,Z2066⟩,⟨(R Z2801 u86 86),Z6854,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z411 1),Z3767,Z7791,(R u1 Z411 1)⟩,⟨(R u90 Z1267 90),(R (R Z5394 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2191 44),Z6280,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2958 113),Z7000,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z593,(R (R Z4860 u36 36) u100 100),Z593,Z593⟩,⟨Z1493,(R (R Z5762 u36 36) u100 100),Z1493,Z1493⟩,⟨Z2390,Z6557,Z2390,Z2390⟩,⟨(R u127 Z3152 127),Z7136,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3321,Z7351,(R u65 Z71 65)⟩,⟨(R u15 Z768 15),Z5052,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1930 38),Z6016,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2647,Z6747,Z2647,Z2647⟩⟩,⟨⟨Z284,Z3591,Z7629,Z284⟩,⟨Z1023,Z5294,Z1023,Z1023⟩,⟨Z2110,Z6158,Z2110,Z2110⟩,⟨(R u127 Z2846 127),Z6881,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3829,Z7839,(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5416 u22 22) u86 86),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u44 Z2249 44),Z6346,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3002,Z7036,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z648 79),Z4915,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1530,(R (R Z5783 u36 36) u100 100),Z1530,Z1530⟩,⟨Z2454,Z6592,Z2454,Z2454⟩,⟨Z3196,Z7167,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3378,Z7422,(R u65 Z128 65)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5128 u36 36) u100 100),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u38 Z1948 38),Z6040,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2691,Z6778,Z2691,Z2691⟩⟩,⟨⟨(R u79 Z334 79),Z3642,Z7711,(R u79 Z334 79)⟩,⟨Z1155,(R (R Z5341 u22 22) u86 86),Z1155,Z1155⟩,⟨Z2141,Z6202,Z2141,Z2141⟩,⟨Z2880,Z6906,Z2880,Z2880⟩⟩,⟨⟨Z496,Z3881,Z496,Z496⟩,⟨Z1381,Z5497,Z1381,Z1381⟩,⟨Z2321,Z6436,Z2321,Z2321⟩,⟨(R u127 Z3045 127),Z7073,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z694,(R (R Z4941 u22 22) u86 86),Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5846,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z6642,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3224,Z7200,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u127 Z3260 127),Z7256,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z722,Z5010,Z722,Z722⟩,⟨(R (R Z1789 u33 33) u36 36),Z5930,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u49 Z2551 49),Z6708,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3493,Z7588,(R Z189 u100 100)⟩,⟨Z960,(R (R Z5195 u22 22) u86 86),Z960,Z960⟩,⟨Z2029,Z6094,Z2029,Z2029⟩,⟨(R u113 Z2744 113),Z6835,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z390,Z3735,Z7755,Z390⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z5371 u22 22) u86 86),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2171,Z6250,Z2171,Z2171⟩,⟨(R u49 Z2927 49),Z6969,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4791 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u92 Z1439 92),(R (R Z5710 u36 36) u100 100),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u38 Z2363 38),Z6530,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u92 Z3106 92),Z7120,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3294 127),Z7288,(R u1 Z43 1)⟩,⟨(R u79 Z754 79),Z5037,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,Z5980,Z1911,Z1911⟩,⟨(R u49 Z2608 49),Z6732,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3547,Z7611,(R u65 Z227 65)⟩,⟨(R u24 Z989 24),Z5243,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6130,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6861,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z421 1),Z3774,Z7805,(R u1 Z421 1)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R (R Z5401 u22 22) u86 86),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2230,Z6288,Z2230,Z2230⟩,⟨Z2968,Z7014,Z2968,Z2968⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4865 u36 36) u100 100),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1497,(R (R Z5769 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2397,Z6562,Z2397,Z2397⟩,⟨(R u127 Z3163 127),Z7148,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3327,Z7361,(R u1 Z92 1)⟩,⟨(R u79 Z788 79),(R (R Z5063 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1934 38),Z6020,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2668 u36 36),Z6753,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3602,Z7688,(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5308,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2116,Z6166,Z2116,Z2116⟩,⟨(R u127 Z2852 127),Z6886,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3847,Z7852,(R Z480 u26 26)⟩,⟨(R u90 Z1334 90),Z5457,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2258 44),Z6408,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u90 Z3006 90),Z7047,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4921 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1538 90),(R (R Z5788 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2478,Z6600,Z2478,Z2478⟩,⟨Z3211,Z7172,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3412,Z7450,Z141⟩,⟨(R (R Z913 u81 81) u86 86),Z5141,(R (R Z913 u81 81) u86 86),(R (R Z913 u81 81) u86 86)⟩,⟨Z1983,Z6052,Z1983,Z1983⟩,⟨(R Z2697 u100 100),Z6790,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3651,Z7727,(R u79 Z343 79)⟩,⟨Z1174,(R (R Z5349 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2145,Z6212,Z2145,Z2145⟩,⟨Z2896,Z6914,Z2896,Z2896⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z5611 u36 36) u100 100),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2329,Z6444,Z2329,Z2329⟩,⟨(R u127 Z3056 127),Z7078,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z705,(R (R Z4946 u22 22) u86 86),Z705,Z705⟩,⟨(R u92 Z1645 92),Z5855,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2526 113),Z6660,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3228,Z7220,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3266 63),Z7268,(R u65 Z24 65)⟩,⟨(R u79 Z742 79),(R (R Z5015 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5957,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2571 113),Z6714,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3500,Z7593,(R Z193 u100 100)⟩,⟨(R Z967 u81 81),(R (R Z5200 u22 22) u86 86),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z2034 38),Z6102,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2755,Z6840,Z2755,Z2755⟩⟩,⟨⟨(R Z400 u88 88),Z3756,Z7764,(R Z400 u88 88)⟩,⟨Z1248,(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),Z1248,Z1248⟩,⟨Z2181,Z6260,Z2181,Z2181⟩,⟨(R u113 Z2940 113),Z6989,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4795 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R (R Z5716 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2375,Z6538,Z2375,Z2375⟩,⟨(R Z3118 u108 108),Z7126,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3298 127),Z7321,(R u65 Z63 65)⟩,⟨(R u15 Z760 15),Z5042,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z5992,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u113 Z2623 113),Z6738,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3559,Z7616,(R u65 Z238 65)⟩,⟨(R u92 Z1004 92),(R (R Z5269 u36 36) u100 100),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2084,Z6138,Z2084,Z2084⟩,⟨(R u63 Z2815 63),Z6867,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3797,Z7816,(R u65 Z434 65)⟩,⟨(R u90 Z1320 90),(R (R Z5406 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2237 u108 108),Z6310,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2989 u26 26),Z7020,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z618,Z4892,Z618,Z618⟩,⟨Z1504,(R (R Z5774 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2401,Z6570,Z2401,Z2401⟩,⟨Z3175,Z7152,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3351,Z7381,(R u1 Z104 1)⟩,⟨(R u79 Z792 79),(R (R Z5077 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1938 38),Z6026,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2672 u36 36),Z6757,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3616,Z7694,(R u15 Z309 15)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5319 u22 22) u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2133 u97 97),Z6174,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u24 Z2863 24),Z6893,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z484 u26 26),Z3861,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1356,(R (R Z5466 u36 36) u100 100),Z1356,Z1356⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6414,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u90 Z3010 90),Z7052,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z676,Z4929,Z676,Z676⟩,⟨(R Z1550 u86 86),Z5833,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2502 u108 108),Z6618,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3215,Z7181,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3418,Z7465,(R Z164 u36 36)⟩,⟨Z934,(R (R Z5151 u36 36) u100 100),Z934,Z934⟩,⟨Z2002,Z6064,Z2002,Z2002⟩,⟨(R u49 Z2705 49),Z6808,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z353,Z3677,Z7732,Z353⟩,⟨(R Z1180 u88 88),(R (R Z5356 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2149 44),Z6222,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2906,Z6924,Z2906,Z2906⟩⟩,⟨⟨(R u90 Z504 90),Z4749,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u92 Z1426 92),Z5656,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2344,Z6494,Z2344,Z2344⟩,⟨(R u127 Z3063 127),Z7096,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z710,(R (R Z4950 u22 22) u86 86),Z710,Z710⟩,⟨Z1758,Z5860,Z1758,Z1758⟩,⟨(R u113 Z2534 113),Z6668,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),Z7225,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u63 Z3270 63),Z7272,Z35⟩,⟨(R u79 Z746 79),(R (R Z5019 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5961,Z1871,Z1871⟩,⟨(R u113 Z2575 113),Z6721,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3517,Z7599,(R u1 Z200 1)⟩,⟨Z973,(R (R Z5204 u22 22) u86 86),Z973,Z973⟩,⟨(R u38 Z2045 38),Z6110,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2775 u22 22),Z6845,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z404 u88 88),Z3761,Z7768,(R Z404 u88 88)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R Z2185 u108 108),Z6268,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2952 113),Z6995,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u44 Z569 44),Z4802,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1481,Z5739,Z1481,Z1481⟩,⟨Z2381,Z6546,Z2381,Z2381⟩,⟨(R u63 Z3128 63),Z7131,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,Z7343,(R u65 Z67 65)⟩,⟨(R u15 Z764 15),Z5047,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1926 38),Z6000,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2634 113),Z6742,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3575,Z7621,(R u38 Z256 38)⟩,⟨(R u92 Z1011 92),(R (R Z5274 u36 36) u100 100),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨(R Z2105 u33 33),Z6146,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z2834 127),Z6873,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,Z7830,(R u65 Z446 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z5412 u22 22) u86 86),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u44 Z2243 44),Z6318,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u90 Z2995 90),Z7031,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4905 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5778 u36 36) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6580,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3188,Z7157,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,Z7395,(R u65 Z117 65)⟩,⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R (R Z5086 u22 22) u86 86),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨(R u38 Z1942 38),Z6032,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2682,Z6763,Z2682,Z2682⟩⟩,⟨⟨(R u15 Z318 15),Z3633,Z7705,(R u15 Z318 15)⟩,⟨Z1129,(R (R Z5323 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u44 Z2137 44),Z6194,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u24 Z2874 24),Z6898,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z489,Z3875,Z489,Z489⟩,⟨(R u92 Z1369 92),Z5491,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2304,Z6424,Z2304,Z2304⟩,⟨(R u63 Z3025 63),Z7067,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z688,Z4935,Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5839,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z6626,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3220,Z7187,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z172,Z3460,Z7578,Z172⟩,⟨(R Z938 u17 17),(R (R Z5156 u36 36) u100 100),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2009,Z6072,Z2009,Z2009⟩,⟨(R u49 Z2719 49),Z6814,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3688,Z7744,(R u24 Z365 24)⟩,⟨(R u24 Z1189 24),(R (R Z5362 u22 22) u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2153,Z6226,Z2153,Z2153⟩,⟨(R Z2910 u88 88),Z6931,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z517 15),Z4773,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u92 Z1430 92),(R (R Z5670 u36 36) u100 100),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u38 Z2350 38),Z6502,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u44 Z3074 44),Z7100,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z714,Z4962,Z714,Z714⟩,⟨(R (R Z1762 u97 97) u100 100),Z5869,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2543 49),Z6692,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),Z7241,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3257 127),Z7253,(R u1 Z8 1)⟩,⟨Z719,(R (R Z5002 u36 36) u100 100),Z719,Z719⟩,⟨(R (R Z1786 u33 33) u36 36),Z5914,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u49 Z2548 49),Z6702,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z181,Z3488,Z7585,Z181⟩,⟨Z949,Z5185,Z949,Z949⟩,⟨Z2024,Z6088,Z2024,Z2024⟩,⟨(R u113 Z2738 113),Z6831,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z380,Z3706,Z7751,Z380⟩,⟨(R u24 Z1200 24),(R (R Z5368 u22 22) u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2168,Z6234,Z2168,Z2168⟩,⟨(R u49 Z2920 49),Z6965,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4787 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5704,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2358,Z6526,Z2358,Z2358⟩,⟨(R u44 Z3088 44),Z7106,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3291 127),Z7280,(R u1 Z40 1)⟩,⟨(R u79 Z751 79),Z5034,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨(R u49 Z2597 49),Z6729,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3525,Z7606,(R u65 Z221 65)⟩,⟨(R u24 Z982 24),Z5211,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2076,Z6120,Z2076,Z2076⟩,⟨(R (R Z2802 u86 86) u102 102),Z6855,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3769,Z7796,(R u1 Z414 1)⟩,⟨(R u90 Z1268 90),(R (R Z5395 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2197 44),Z6282,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2961,Z7009,Z2961,Z2961⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4861 u36 36) u100 100),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1494,(R (R Z5764 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2393,Z6558,Z2393,Z2393⟩,⟨(R u127 Z3153 127),Z7142,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z87,Z3323,Z7354,Z87⟩,⟨(R u79 Z785 79),Z5053,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1931 38),Z6017,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2652,Z6748,Z2652,Z2652⟩⟩,⟨⟨(R Z294 u86 86),Z3595,Z7630,(R Z294 u86 86)⟩,⟨Z1037,Z5296,Z1037,Z1037⟩,⟨Z2112,Z6160,Z2112,Z2112⟩,⟨(R u127 Z2847 127),Z6882,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,Z3830,Z7841,Z455⟩,⟨(R u90 Z1331 90),(R (R Z5417 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u44 Z2252 44),Z6348,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3003,Z7037,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z656 79),Z4916,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1532 90),(R (R Z5784 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u44 Z2465 44),Z6594,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3201,Z7169,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3397,Z7434,(R u65 Z129 65)⟩,⟨(R u90 Z904 90),Z5131,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u38 Z1950 38),Z6042,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2694 u100 100),Z6783,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3644,Z7714,(R u79 Z335 79)⟩,⟨Z1167,(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),Z1167,Z1167⟩,⟨Z2142,Z6204,Z2142,Z2142⟩,⟨Z2886,Z6907,Z2886,Z2886⟩⟩,⟨⟨(R u90 Z497 90),Z3882,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1387,Z5504,Z1387,Z1387⟩,⟨Z2326,Z6438,Z2326,Z2326⟩,⟨(R u127 Z3049 127),Z7074,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z695,(R (R (R (R Z4942 u22 22) u36 36) u86 86) u100 100),Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5848,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),Z6644,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3225,Z7217,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3261 127),Z7262,(R u65 Z19 65)⟩,⟨Z723,Z5011,Z723,Z723⟩,⟨(R Z1791 u33 33),Z5938,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2568 113),Z6710,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3495,Z7589,(R Z190 u100 100)⟩,⟨(R Z964 u81 81),(R (R Z5196 u22 22) u86 86),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2030,Z6096,Z2030,Z2030⟩,⟨(R u113 Z2745 113),Z6836,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z392,Z3737,Z7756,Z392⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5372 u22 22) u86 86),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2172,Z6254,Z2172,Z2172⟩,⟨(R u49 Z2929 49),Z6970,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4792 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u92 Z1445 92),(R (R Z5711 u36 36) u100 100),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2364,Z6532,Z2364,Z2364⟩,⟨(R u92 Z3110 92),Z7121,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3295 127),Z7290,(R u1 Z44 1)⟩,⟨(R u79 Z755 79),Z5038,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,Z5986,Z1912,Z1912⟩,⟨(R u49 Z2610 49),Z6733,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3553,Z7612,(R u65 Z232 65)⟩,⟨(R u92 Z998 92),Z5254,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R Z2080 u102 102),Z6132,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2806,Z6862,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3793,Z7812,(R u1 Z424 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5402 u22 22) u86 86),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2231,Z6290,Z2231,Z2231⟩,⟨Z2986,Z7015,Z2986,Z2986⟩⟩,⟨⟨(R u92 Z605 92),Z4880,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1499,(R (R Z5770 u36 36) u100 100),Z1499,Z1499⟩,⟨(R Z2398 u102 102),Z6564,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3164 127),Z7149,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3328,Z7374,(R u1 Z100 1)⟩,⟨(R u79 Z789 79),Z5069,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1935 38),Z6022,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2669,Z6754,Z2669,Z2669⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3613,Z7689,(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5315 u22 22) u86 86),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2121,Z6168,Z2121,Z2121⟩,⟨Z2855,Z6888,Z2855,Z2855⟩⟩,⟨⟨Z481,Z3848,Z481,Z481⟩,⟨(R u90 Z1339 90),Z5461,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u44 Z2261 44),Z6409,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u90 Z3007 90),Z7049,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z660 79),Z4924,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1539 90),Z5821,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2494,Z6604,Z2494,Z2494⟩,⟨Z3212,Z7177,Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z158,Z3413,Z7451,Z158⟩,⟨Z917,Z5144,Z917,Z917⟩,⟨Z1989,Z6059,Z1989,Z1989⟩,⟨(R Z2698 u100 100),Z6791,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3661,Z7728,(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),(R (R Z5350 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,Z6218,Z2146,Z2146⟩,⟨Z2897,Z6915,Z2897,Z2897⟩⟩,⟨⟨(R u90 Z501 90),Z3886,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z5613 u36 36) u100 100),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2330,Z6445,Z2330,Z2330⟩,⟨(R u127 Z3057 127),Z7079,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z706,(R (R Z4947 u22 22) u86 86),Z706,Z706⟩,⟨(R Z1656 u88 88),Z5856,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2527 113),Z6662,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3229,Z7221,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3267 63),Z7269,(R u65 Z25 65)⟩,⟨(R u79 Z743 79),(R (R Z5016 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5958,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2572 113),Z6716,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z194,Z3501,Z7594,Z194⟩,⟨(R Z969 u81 81),(R (R Z5201 u22 22) u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2038,Z6104,Z2038,Z2038⟩,⟨(R u38 Z2756 38),Z6841,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z401,Z3758,Z7765,Z401⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2182,Z6262,Z2182,Z2182⟩,⟨(R u113 Z2943 113),Z6991,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4796 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5734,Z1470,Z1470⟩,⟨Z2377,Z6540,Z2377,Z2377⟩,⟨Z3124,Z7127,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3299 127),Z7322,(R u65 Z64 65)⟩,⟨(R u15 Z761 15),Z5043,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z5994,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2624 113),Z6739,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3560,Z7617,(R u65 Z239 65)⟩,⟨(R u92 Z1005 92),(R (R Z5270 u36 36) u100 100),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2086,Z6140,Z2086,Z2086⟩,⟨(R u63 Z2821 63),Z6868,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3799,Z7817,(R u65 Z437 65)⟩,⟨(R u90 Z1322 90),(R (R Z5408 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2238 u108 108),Z6312,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2990 u26 26),Z7021,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),Z4895,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R (R Z5775 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6572,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3177,Z7154,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z113,Z3352,Z7382,Z113⟩,⟨(R u79 Z793 79),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1939 38),Z6027,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2673 u36 36),Z6760,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z314 15),Z3618,Z7695,(R u15 Z314 15)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5320 u22 22) u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2134 u97 97),Z6182,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2870,Z6894,Z2870,Z2870⟩⟩,⟨⟨(R Z485 u26 26),Z3866,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1362 u28 28),(R (R Z5467 u36 36) u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨(R u90 Z3011 90),Z7057,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z677,Z4930,Z677,Z677⟩,⟨Z1553,Z5835,Z1553,Z1553⟩,⟨(R Z2503 u108 108),Z6620,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3217,Z7184,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3420,Z7471,(R Z165 u36 36)⟩,⟨Z935,(R (R Z5152 u36 36) u100 100),Z935,Z935⟩,⟨Z2004,Z6066,Z2004,Z2004⟩,⟨(R u49 Z2706 49),Z6810,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z354,Z3680,Z7738,Z354⟩,⟨Z1181,(R (R Z5359 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u44 Z2150 44),Z6223,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2907 u88 88),Z6925,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4752 u22 22) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 Z1427 92),Z5662,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2345,Z6496,Z2345,Z2345⟩,⟨Z3068,Z7097,Z3068,Z3068⟩⟩,⟨⟨Z711,(R (R Z4951 u22 22) u86 86),Z711,Z711⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z5864,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6670,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3249 127),Z7226,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u63 Z3271 63),Z7275,(R u1 Z36 1)⟩,⟨(R u79 Z747 79),(R (R Z5020 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1873 38),Z5962,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2576 113),Z6723,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3519,Z7601,(R u1 Z201 1)⟩,⟨Z974,(R (R Z5205 u22 22) u86 86),Z974,Z974⟩,⟨Z2050,Z6112,Z2050,Z2050⟩,⟨Z2781,Z6846,Z2781,Z2781⟩⟩,⟨⟨(R Z405 u88 88),Z3762,Z7773,(R Z405 u88 88)⟩,⟨(R u90 Z1262 90),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2186 u108 108),Z6270,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2953 113),Z6997,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u44 Z578 44),Z4806,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1482,Z5741,Z1482,Z1482⟩,⟨Z2384,Z6548,Z2384,Z2384⟩,⟨(R u63 Z3136 63),Z7133,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,Z7344,(R u65 Z68 65)⟩,⟨(R u15 Z765 15),Z5049,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1927 38),Z6006,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2635 113),Z6744,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3578,Z7622,(R u38 Z262 38)⟩,⟨Z1012,(R (R Z5275 u36 36) u100 100),Z1012,Z1012⟩,⟨(R Z2107 u33 33),Z6148,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z2837 127),Z6878,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3814,Z7831,(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R (R Z5413 u22 22) u86 86),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u44 Z2245 44),Z6334,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2997,Z7032,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z645 79),Z4909,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5779 u36 36) u100 100),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6586,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3190,Z7159,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,Z7397,(R u65 Z118 65)⟩,⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R (R Z5087 u22 22) u86 86),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨(R u38 Z1943 38),Z6034,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2684,Z6775,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z320 15),Z3637,Z7708,(R u15 Z320 15)⟩,⟨(R u24 Z1130 24),(R (R Z5324 u22 22) u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u44 Z2138 44),Z6196,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u24 Z2875 24),Z6899,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u90 Z491 90),Z3878,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 Z1371 92),Z5492,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2317,Z6426,Z2317,Z2317⟩,⟨(R u63 Z3031 63),Z7069,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z689,(R (R Z4937 u22 22) u86 86),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5841,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),Z6628,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3221,Z7189,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z173,Z3462,Z7579,Z173⟩,⟨(R Z939 u17 17),Z5170,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2010,Z6076,Z2010,Z2010⟩,⟨(R u113 Z2727 113),Z6815,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z366,Z3697,Z7745,Z366⟩,⟨(R u24 Z1190 24),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2154,Z6227,Z2154,Z2154⟩,⟨(R Z2911 u88 88),Z6939,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4774 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5671 u36 36) u100 100),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2351,Z6518,Z2351,Z2351⟩,⟨(R u44 Z3079 44),Z7101,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z715,Z4964,Z715,Z715⟩,⟨(R (R Z1763 u97 97) u102 102),Z5874,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2544 49),Z6694,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),Z7245,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37690 ok37690)
