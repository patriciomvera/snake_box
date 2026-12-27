import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s22925 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117660831105040) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 9150548916650155622428) (lf 1400995) (lf 1400995)) (node (lf 121510599237781) (lf 6272523563778688778248) (lf 121510599237781) (lf 121510599237781)) (lf 141303956283609)) (node (node (lf 11342520453) (lf 878301994572759086) (lf 11342520453) (lf 11342520453)) (node (lf 12282388627) (lf 1135007169977909302) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 7969759133148945661972) (lf 14832853205) (lf 14832853205)) (lf 2023663)) (node (node (lf 10268876947) (lf 138552693776508) (lf 10268876947) (lf 10268876947)) (node (lf 1126004372998013082) (lf 1099000913752653832) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638257863) (lf 118758665027626) (lf 15638257863) (lf 15638257863)) (lf 3326247)) (node (node (lf 14698111115) (lf 92369178198040) (lf 14698111115) (lf 14698111115)) (node (lf 1908933) (lf 14966898758) (lf 1908933) (lf 1908933)) (node (lf 16443662547) (lf 1098987168514752572) (lf 16443662547) (lf 16443662547)) (lf 3162467))) (node (node (node (lf 1335435) (lf 837759151089598488) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 1135009371954053178) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48934106587159) (lf 9127297032) (lf 48934106587159) (lf 48934106587159)) (lf 8255332443)) (node (node (lf 1140957189) (lf 837769597188259894) (lf 1140957189) (lf 1140957189)) (node (lf 31339772796967) (lf 963886881375436864) (lf 31339772796967) (lf 31339772796967)) (node (lf 193522637144096) (lf 8117540251321749930004) (lf 193522637144096) (lf 193522637144096)) (lf 17249050873)) (node (node (lf 3691192343) (lf 92369177477136) (lf 3691192343) (lf 3691192343)) (node (lf 1581247) (lf 1004396185324437524) (lf 1581247) (lf 1581247)) (node (lf 15638241449) (lf 13153894460) (lf 15638241449) (lf 15638241449)) (lf 3350935)) (node (node (lf 86322065875085) (lf 954868684319883288) (lf 86322065875085) (lf 86322065875085)) (node (lf 15772377291) (lf 1004410480989077554) (lf 15772377291) (lf 15772377291)) (lf 139104933028083) (lf 3482023))) (node (node (node (lf 13221568645) (lf 878297595318222876) (lf 13221568645) (lf 13221568645)) (node (lf 32438747488267) (lf 1117010366607327318) (lf 32438747488267) (lf 32438747488267)) (node (lf 66526426882073) (lf 945832893064970252) (lf 66526426882073) (lf 66526426882073)) (lf 68726792364093)) (node (node (lf 95667109314694) (lf 963877535123947578) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524816023607) (lf 117661972168790) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 15570108452) (lf 1892547) (lf 1892547)) (lf 3293449)) (node (node (lf 31337759285257) (lf 136350717116432) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 122607894986788) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 118760812511306) (lf 15772246187) (lf 15772246187)) (lf 3260743)) (node (node (lf 1319063) (lf 9150548914451132366872) (lf 1319063) (lf 1319063)) (node (lf 14832672909) (lf 122609640030268) (lf 14832672909) (lf 14832672909)) (lf 7986667575) (lf 3391869))) (node (node (node (lf 11208417415) (lf 100066833752118) (lf 11208417415) (lf 11208417415)) (node (lf 7315365901) (lf 981901278676992046) (lf 7315365901) (lf 7315365901)) (node (lf 67626206978123) (lf 120955675049996) (lf 67626206978123) (lf 67626206978123)) (lf 1056887)) (node (node (lf 10403094675) (lf 1116999922857476160) (lf 10403094675) (lf 10403094675)) (node (lf 12416524441) (lf 122608834625599) (lf 12416524441) (lf 12416524441)) (node (lf 7852564517) (lf 945866977925742628) (lf 7852564517) (lf 7852564517)) (lf 3375389)) (node (node (lf 7969822190145161576596) (lf 6862891440528599253016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 1004413778718703654) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 945857082320977976) (lf 7449731119) (lf 7449731119)) (lf 3359063)) (node (node (lf 4362346525) (lf 783712102304301084) (lf 4362346525) (lf 4362346525)) (node (lf 118211795902611) (lf 1099000917913403462) (lf 118211795902611) (lf 118211795902611)) (lf 66528306077785) (lf 107212852920336)))) (node (node (node (node (lf 155655) (lf 13087146000) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 9298275991627431346204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 134705007206597) (lf 7969624018563054534664) (lf 134705007206597) (lf 134705007206597)) (lf 136905641107641)) (node (node (lf 5033271307) (lf 878307492130979886) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 9298023806540972556346) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853149) (lf 107762072190996) (lf 14832853149) (lf 14832853149)) (lf 1958079)) (node (node (lf 10537345173) (lf 1117010366271782998) (lf 10537345173) (lf 10537345173)) (node (lf 68723839311931) (lf 12818939916) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 828755793951522858) (lf 16577781959) (lf 16577781959)) (lf 3162419)) (node (node (lf 51129237069837) (lf 7084333434206809341976) (lf 51129237069837) (lf 51129237069837)) (node (lf 15637979273) (lf 14966997074) (lf 15637979273) (lf 15637979273)) (node (lf 16846315731) (lf 1062964968028782652) (lf 16846315731) (lf 16846315731)) (lf 3342691))) (node (node (node (lf 872488965) (lf 107212584894488) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 1116998271979421760) (lf 128104447402121) (lf 128104447402121)) (node (lf 47834326425623) (lf 129751499767816) (lf 47834326425623) (lf 47834326425623)) (lf 16980599019)) (node (node (lf 10537246853) (lf 963877534855512118) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957927) (lf 1135023667215827008) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 801734195516096548) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 10268893319) (lf 83570400100368) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 81368088805396) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 14496235580) (lf 7315742795) (lf 7315742795)) (lf 3473729)) (node (node (lf 121506572181645) (lf 9298023787849274884120) (lf 121506572181645) (lf 121506572181645)) (node (lf 1810635) (lf 1004423675128807474) (lf 1810635) (lf 1810635)) (lf 16443662549) (lf 3277173))) (node (node (node (lf 1105927) (lf 864780749122306076) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 138549740404848) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 136903762043093) (lf 747674507984289804) (lf 136903762043093) (lf 136903762043093)) (lf 114852675792889672121417788)) (node (node (lf 1224996691971784716) (lf 1116994973108994106) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12953526455) (lf 1117012568583372890) (lf 12953526455) (lf 12953526455)) (node (lf 1925283) (lf 972878680487821348) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 84628054144109948558278664) (lf 116560446799888) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1614019) (lf 122609103093796) (lf 1614019) (lf 1614019)) (node (lf 8389533805) (lf 127557845188696) (lf 8389533805) (lf 8389533805)) (lf 3244363)) (node (node (lf 1269911) (lf 1116976278525575192) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 1004411581708681284) (lf 61028197556295) (lf 61028197556295)) (lf 16712130775) (lf 3359103))) (node (node (node (lf 1122313) (lf 107215269986368) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852366) (lf 9150548926545760272430) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12765696388745191309338) (lf 801717703512834060) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1007679)) (node (node (lf 12013756563) (lf 119859854393422) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184537) (lf 1004384089891045384) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638241477) (lf 1062970465587003428) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 1269787) (lf 7895909108658213191704) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 1099000915765919782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1657386792662171752) (lf 1062950674377441336) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359067)) (node (node (lf 270361) (lf 9150422815860589019164) (lf 270361) (lf 270361)) (node (lf 8929206032956583854226) (lf 1099000918181838922) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 66527500640313) (lf 107214061027344)))) (node (node (node (node (lf 1138821) (lf 138551552344080) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 100066833055798) (lf 127005338443943) (lf 127005338443943)) (node (lf 9003002018649834406084) (lf 765686706262540296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445854497302812229816)) (node (node (lf 11476770955) (lf 116561320198190) (lf 11476770955) (lf 11476770955)) (node (lf 16443187349) (lf 1135023666813173818) (lf 16443187349) (lf 16443187349)) (node (lf 16980353181) (lf 8707691946493453205524) (lf 16980353181) (lf 16980353181)) (lf 1056893)) (node (node (lf 10537312389) (lf 119859854573658) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 1004411577950584844) (lf 4362575901) (lf 4362575901)) (node (lf 66528037642341) (lf 107764085456946) (lf 66528037642341) (lf 66528037642341)) (lf 3359031)) (node (node (lf 51131384569877) (lf 954863186761662488) (lf 51131384569877) (lf 51131384569877)) (node (lf 15638143113) (lf 14967079004) (lf 15638143113) (lf 15638143113)) (node (lf 2007157) (lf 9003002007648207601732) (lf 2007157) (lf 2007157)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 981891931351760920) (lf 1409392645) (lf 1409392645)) (node (lf 127554691580040) (lf 136350717116494) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061571270) (lf 8707854069482969071624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846315707)) (node (node (lf 5301739535) (lf 1116992774085738550) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 117661971955790) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 12348489764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260675)) (node (node (lf 14429642899) (lf 864776894657298448) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 1004418175557320724) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 16375513148) (lf 7181262891) (lf 7181262891)) (lf 3178821)) (node (node (lf 990879889489084556) (lf 1134990677303214104) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624713357) (lf 1004411580903374904) (lf 13624713357) (lf 13624713357)) (lf 16712114405) (lf 3277175))) (node (node (node (lf 4764917767) (lf 116561320050716) (lf 4764917767) (lf 4764917767)) (node (lf 2885984269) (lf 9150404811357684154414) (lf 2885984269) (lf 2885984269)) (node (lf 16711885013) (lf 7748398199865981878284) (lf 16711885013) (lf 16711885013)) (lf 141304224719069)) (node (node (lf 1812111379) (lf 107215269249088) (lf 1812111379) (lf 1812111379)) (node (lf 106115288719529) (lf 1135043459767304312) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876069) (lf 891820483057057828) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 88520954912905) (lf 1116998268757737488) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 129757338239012) (lf 1613893) (lf 1613893)) (node (lf 138554371817700) (lf 134155183489116) (lf 138554371817700) (lf 138554371817700)) (lf 3457359)) (node (node (lf 1237135) (lf 837761900137103388) (lf 1237135) (lf 1237135)) (node (lf 1504262753983447054) (lf 1004423676336767044) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 16577781975) (lf 3539327))) (node (node (node (lf 1188959098322862084) (lf 117660831776854) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1071961176664260774) (lf 9298023804341949300790) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029609626) (lf 891789696731414540) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105591)) (node (node (lf 1220629) (lf 138551552344142) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 12818907144) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 108862791794726) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 6107389979) (lf 9297861658262689251352) (lf 6107389979) (lf 6107389979)) (node (lf 14564253893) (lf 12819251250) (lf 14564253893) (lf 14564253893)) (node (lf 1990771) (lf 8707746009480191049784) (lf 1990771) (lf 1990771)) (lf 3318163)) (node (node (lf 10805813401) (lf 9298023790048298139676) (lf 10805813401) (lf 10805813401)) (node (lf 121510330785989) (lf 1098993765584617535) (lf 121510330785989) (lf 121510330785989)) (lf 113643491687329514818043960) (lf 107214866432016)))) (node (node (node (node (lf 1138823) (lf 783715955561054232) (lf 1138823) (lf 1138823)) (node (lf 127005875298439) (lf 1135007172930797622) (lf 127005875298439) (lf 127005875298439)) (node (lf 9003002018649834291348) (lf 1062924286098178056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2056315)) (node (node (lf 13624369291) (lf 1116988376039227438) (lf 13624369291) (lf 13624369291)) (node (lf 134152768077972) (lf 1135009369001164858) (lf 134152768077972) (lf 134152768077972)) (node (lf 193522637176920) (lf 972858889278554132) (lf 193522637176920) (lf 193522637176920)) (lf 8658034753)) (node (node (lf 7822122132367603810436) (lf 136352529055856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 532543) (lf 1004423672578670604) (lf 532543) (lf 532543)) (node (lf 136904835915945) (lf 118759604551736) (lf 136904835915945) (lf 136904835915945)) (lf 3211577)) (node (node (lf 85837127663781805736280084) (lf 7084387477402337886232) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829979607051) (lf 15839518828) (lf 58829979607051) (lf 58829979607051)) (lf 1675407239156768882) (lf 3285391))) (node (node (node (lf 4630683653) (lf 1116999920173121560) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 14228455536) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 747674506507878412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 5301723143) (lf 878307492936286266) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 138552693194830) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 13556596772) (lf 1876163) (lf 1876163)) (lf 3326211)) (node (node (lf 7896026202252887867526) (lf 14228455440) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1153027620231119008) (lf 122606955348004) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726091) (lf 129755526299716) (lf 15906726091) (lf 15906726091)) (lf 3293509)) (node (node (lf 270351) (lf 1117009266021957656) (lf 270351) (lf 270351)) (node (lf 1613965) (lf 122608700391484) (lf 1613965) (lf 1613965)) (lf 9298276040563618513108) (lf 3539321))) (node (node (node (lf 11208302727) (lf 107212853608476) (lf 11208302727) (lf 11208302727)) (node (lf 7315218445) (lf 9150449847353957941294) (lf 7315218445) (lf 7315218445)) (node (lf 1117012018962530456) (lf 9395732492) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 1153060609606975708)) (node (node (lf 5570256915) (lf 981891934036115520) (lf 5570256915) (lf 5570256915)) (node (lf 136901614297241) (lf 1135026961187209306) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047258149) (lf 1098986069003108388) (lf 7047258149) (lf 7047258149)) (lf 3326229)) (node (node (lf 101715631349897) (lf 136353669906448) (lf 101715631349897) (lf 101715631349897)) (node (lf 1459221259480481796) (lf 1004400584578973734) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 972875381952970802) (lf 7584211023) (lf 7584211023)) (lf 3227987)) (node (node (lf 8191210140627507527822) (lf 963862689703706652) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12470512451469747699730) (lf 1004418178912763974) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2039929) (lf 138551552344099))) (node (node (node (lf 10268778631) (lf 136350717468792) (lf 10268778631) (lf 10268778631)) (node (lf 1466419) (lf 1135023666544738358) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 891794094777729044) (lf 6241869853) (lf 6241869853)) (lf 2056439)) (node (node (lf 1243006692703223812) (lf 119860996104282) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 138001260109995) (lf 1004411577682149384) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986798663) (lf 11408998442) (lf 7986798663) (lf 7986798663)) (lf 3309861)) (node (node (lf 14698127515) (lf 92369177919512) (lf 14698127515) (lf 14698127515)) (node (lf 1908935) (lf 1564732) (lf 1908935) (lf 1908935)) (node (lf 8255332435) (lf 891820483057057852) (lf 8255332435) (lf 8255332435)) (lf 3473761)) (node (node (lf 303139) (lf 981901277469032476) (lf 303139) (lf 303139)) (node (lf 117112149942421) (lf 1099000919121363032) (lf 117112149942421) (lf 117112149942421)) (lf 136905775554777) (lf 13086867472))))) (node (node (node (node (node (lf 90117) (lf 119857706909712) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 981870488190664732) (lf 1466531) (lf 1466531)) (node (lf 134704738771141) (lf 76974940848136) (lf 134704738771141) (lf 134704738771141)) (lf 141303956283577)) (node (node (lf 11342651529) (lf 837765199141748782) (lf 11342651529) (lf 11342651529)) (node (lf 16308953267) (lf 9298276005921082507318) (lf 16308953267) (lf 16308953267)) (node (lf 139103053766869) (lf 8117333085738890510356) (lf 139103053766869) (lf 139103053766869)) (lf 2023647)) (node (node (lf 10537312403) (lf 981902379597906006) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 122604942032908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257831) (lf 120957688315946) (lf 15638257831) (lf 15638257831)) (lf 3359023)) (node (node (lf 14698373275) (lf 1116985076766146584) (lf 14698373275) (lf 14698373275)) (node (lf 1613961) (lf 13557555274) (lf 1613961) (lf 1613961)) (node (lf 16443662515) (lf 945866977925742652) (lf 16443662515) (lf 16443662515)) (lf 3228003))) (node (node (node (lf 1597579) (lf 878304192119652376) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 105564391194688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48934106488855) (lf 107761266884616) (lf 48934106488855) (lf 48934106488855)) (lf 8255266907)) (node (node (lf 1946296333) (lf 864791194952532022) (lf 1946296333) (lf 1946296333)) (node (lf 30239992635415) (lf 981901279884951616) (lf 30239992635415) (lf 30239992635415)) (node (lf 843877) (lf 765703198936973348) (lf 843877) (lf 843877)) (lf 17249050817)) (node (node (lf 5838675991) (lf 819738698689216528) (lf 5838675991) (lf 5838675991)) (node (lf 1564859) (lf 12819005460) (lf 1564859) (lf 1564859)) (node (lf 16712016041) (lf 13288128572) (lf 16712016041) (lf 16712016041)) (lf 3375425)) (node (node (lf 121506572230797) (lf 7896071238244798824472) (lf 121506572230797) (lf 121506572230797)) (node (lf 14698504331) (lf 1004411580500721714) (lf 14698504331) (lf 14698504331)) (lf 16712114419) (lf 3506545))) (node (node (node (lf 10000375941) (lf 878301993364799516) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 119858042634330) (lf 129205167055019) (lf 129205167055019)) (node (lf 8120901657) (lf 972854491231846412) (lf 8120901657) (lf 8120901657)) (lf 114852675792889672658419804)) (node (node (lf 9346855575561) (lf 981891933633462330) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136281) (lf 1117010369560117334) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 15838576676) (lf 1892515) (lf 1892515)) (lf 3326217)) (node (node (lf 48929945329673) (lf 138549740404752) (lf 48929945329673) (lf 48929945329673)) (node (lf 581699) (lf 14965768228) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 127556905664586) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293511)) (node (node (lf 1319055) (lf 9298122867041077215256) (lf 1319055) (lf 1319055)) (node (lf 15906414733) (lf 122610311200828) (lf 15906414733) (lf 15906414733)) (lf 113038991888536552793096246) (lf 3416479))) (node (node (node (lf 13355901063) (lf 107214598897718) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 116559910404142) (lf 1433647) (lf 1433647)) (node (lf 51133398212635) (lf 127552744914956) (lf 51133398212635) (lf 51133398212635)) (lf 1056879)) (node (node (lf 14161191059) (lf 1135014321366990912) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 122609103093823) (lf 16711622825) (lf 16711622825)) (node (lf 6778560549) (lf 972888576092618788) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 7969822186296669536392) (lf 7084252369413516525592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 47834057990151) (lf 1004418176765280294) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943791) (lf 972878680487854136) (lf 16040943791) (lf 16040943791)) (lf 3424599)) (node (node (lf 270365) (lf 954858788983521308) (lf 270365) (lf 270365)) (node (lf 8929206034056162730178) (lf 1004418179181199434) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 66528306077753) (lf 11275624464)))) (node (node (node (node (lf 155659) (lf 136350381572112) (lf 155659) (lf 155659)) (node (lf 10847144912192639614982) (lf 116559910862894) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510330671253) (lf 81372987424776) (lf 121510330671253) (lf 121510330671253)) (lf 141303956185273)) (node (node (lf 5033517067) (lf 107214061289518) (lf 5033517067) (lf 5033517067)) (node (lf 12416606357) (lf 116560715431994) (lf 12416606357) (lf 12416606357)) (node (lf 16980353237) (lf 118757188632596) (lf 16980353237) (lf 16980353237)) (lf 9445859000902036996286)) (node (node (lf 117108525703317) (lf 1117010368419266646) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124061) (lf 14966423564) (lf 4094124061) (lf 4094124061)) (node (lf 16577781927) (lf 990885382684377130) (lf 16577781927) (lf 16577781927)) (lf 3277107)) (node (node (lf 51129505521677) (lf 954858788715085848) (lf 51129505521677) (lf 51129505521677)) (node (lf 1908953) (lf 14497079384) (lf 1908953) (lf 1908953)) (node (lf 16846315699) (lf 1044953867785797692) (lf 16846315699) (lf 16846315699)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 116561320017944) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160329) (lf 1135012670488936512) (lf 128105521160329) (lf 128105521160329)) (node (lf 65426781003799) (lf 8707691939896383438856) (lf 65426781003799) (lf 65426781003799)) (lf 16980599003)) (node (node (lf 85771370446980) (lf 981891933365026870) (lf 85771370446980) (lf 85771370446980)) (node (lf 101717107957911) (lf 9150548936441364922432) (lf 101717107957911) (lf 101717107957911)) (node (lf 942183) (lf 972870983906312228) (lf 942183) (lf 942183)) (lf 3187075)) (node (node (lf 12282175639) (lf 1116976278524854288) (lf 12282175639) (lf 12282175639)) (node (lf 11806208975238779568160) (lf 122605479100436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 14764703804) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 720662262378037388) (lf 116558433730584) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1941707) (lf 1062972119552196658) (lf 1941707) (lf 1941707)) (lf 139104933028069) (lf 3309941))) (node (node (node (lf 1006706695) (lf 878307490923020316) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578863022218) (lf 1135043456814514296) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311441764505) (lf 93467883945996) (lf 119311441764505) (lf 119311441764505)) (lf 114852675792886373586534460)) (node (node (lf 1224996691971784712) (lf 1116999922454822970) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12416639145) (lf 1135026967092887642) (lf 12416639145) (lf 12416639145)) (node (lf 1990851) (lf 990893079265738788) (lf 1990851) (lf 1990851)) (lf 3490065)) (node (node (lf 84628054252200188107210772) (lf 1116992771199516688) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1630403) (lf 122609640030244) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 129756868477016) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260747)) (node (node (lf 1269903) (lf 1134990677303492632) (lf 1269903) (lf 1269903)) (node (lf 43435743043599) (lf 1004413780731969604) (lf 43435743043599) (lf 43435743043599)) (lf 16712130743) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 13087604814) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594819598) (lf 9298276001523035996206) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675210) (lf 828739301277106188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 974959)) (node (node (lf 14161240211) (lf 10939662414) (lf 14161240211) (lf 14161240211)) (node (lf 136901614182553) (lf 105012487553032) (lf 136901614182553) (lf 136901614182553)) (node (lf 16443613413) (lf 1098999263142838308) (lf 16443613413) (lf 16443613413)) (lf 3408159)) (node (node (lf 3959660571) (lf 8043483061248158040088) (lf 3959660571) (lf 3959660571)) (node (lf 15503909063) (lf 12819185706) (lf 15503909063) (lf 15503909063)) (node (lf 1657395039200723052) (lf 1098979471933276216) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3391835)) (node (node (lf 4362346513) (lf 9297996768450533867548) (lf 4362346513) (lf 4362346513)) (node (lf 8929206034056095482002) (lf 1004421478253002834) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 113643749955258445950943320) (lf 100066497314832)))) (node (node (node (node (lf 1204357) (lf 878287699444989976) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 116560447733814) (lf 127005875314855) (lf 127005875314855)) (node (lf 8117540287063797563540) (lf 9127100424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9187586568371679461560)) (node (node (lf 13624254603) (lf 963877534318641198) (lf 13624254603) (lf 13624254603)) (node (lf 12349489300) (lf 9150548933142830039098) (lf 12349489300) (lf 12349489300)) (node (lf 1135028616763703452) (lf 891794094777925652) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067521)) (node (node (lf 117108525670533) (lf 1117012567442522202) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389140541) (lf 1004413776973873164) (lf 8389140541) (lf 8389140541)) (node (lf 1621357445551800420) (lf 118759201898546) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3424567)) (node (node (lf 51131384569869) (lf 7896026202248525037592) (lf 51131384569869) (lf 51131384569869)) (node (lf 1044953874094915720) (lf 15570821224) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 68727597867123) (lf 9003056050843736145988) (lf 68727597867123) (lf 68727597867123)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 89620399128600) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962468488) (lf 138549740404814) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8191327264458147414166) (lf 81373255860236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846250203)) (node (node (lf 3154239499) (lf 1116999922186387510) (lf 3154239499) (lf 3154239499)) (node (lf 7010591510958326464662) (lf 119860995244110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 491556) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 12282159239) (lf 116558701756432) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 1062972117538930708) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 109412288176133265261412394) (lf 118760409858116) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3195205)) (node (node (lf 990878240020267148) (lf 963886878691082264) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906463885) (lf 1004413779926663224) (lf 15906463885) (lf 15906463885)) (lf 16712114389) (lf 3424633))) (node (node (node (lf 4765048839) (lf 963877533110681628) (lf 4765048839) (lf 4765048839)) (node (lf 7315218469) (lf 954865387261345838) (lf 7315218469) (lf 7315218469)) (node (lf 14564368537) (lf 7969759128750899150860) (lf 14564368537) (lf 14564368537)) (lf 139104664527069)) (node (node (lf 3422724115) (lf 116561320345664) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719513) (lf 9150566962934502342742) (lf 106115288719513) (lf 106115288719513)) (node (lf 7315726437) (lf 945863679390810148) (lf 7315726437) (lf 7315726437)) (lf 3195157)) (node (node (lf 101715094446217) (lf 14227718160) (lf 101715094446217) (lf 101715094446217)) (node (lf 178127595151426) (lf 134155384815652) (lf 178127595151426) (lf 178127595151426)) (node (lf 1957999) (lf 129757942218856) (lf 1957999) (lf 1957999)) (lf 3490127)) (node (node (lf 1564823) (lf 864783497901375516) (lf 1564823) (lf 1564823)) (node (lf 1728595) (lf 1062972120760156228) (lf 1728595) (lf 1728595)) (lf 16577781943) (lf 107212852977692))) (node (node (node (lf 1188963496369373188) (lf 119859855032410) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1071961176664260750) (lf 1135007169977630774) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 945832893065166860) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105583)) (node (node (lf 15944596496403) (lf 117661972848726) (lf 15944596496403) (lf 15944596496403)) (node (lf 67624059232283) (lf 14966390792) (lf 67624059232283) (lf 67624059232283)) (node (lf 7449944167) (lf 118758396592166) (lf 7449944167) (lf 7449944167)) (lf 3522847)) (node (node (lf 10537361555) (lf 819747501359153176) (lf 10537361555) (lf 10537361555)) (node (lf 15637995717) (lf 14966734898) (lf 15637995717) (lf 15637995717)) (node (lf 7852679251) (lf 7969885253729721565240) (lf 7852679251) (lf 7852679251)) (lf 3375457)) (node (node (lf 12953329821) (lf 116558702166044) (lf 12953329821) (lf 12953329821)) (node (lf 134705007206611) (lf 1099000918718709842) (lf 134705007206611) (lf 134705007206611)) (lf 113643749955258445145505848) (lf 105564055535632)))) (node (node (node (node (lf 1204359) (lf 878297595049787416) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 864793394311331898) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1761367) (lf 93467615510536) (lf 1761367) (lf 1761367)) (lf 8389615731)) (node (node (lf 13624500363) (lf 1116999921649516590) (lf 13624500363) (lf 13624500363)) (node (lf 16376021140) (lf 116561118085184) (lf 16376021140) (lf 16376021140)) (node (lf 193520221224992) (lf 990873288056471572) (lf 193520221224992) (lf 193520221224992)) (lf 1056881)) (node (node (lf 1237015) (lf 138551552344176) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 1099000914021089292) (lf 516155) (lf 516155)) (node (lf 15638257833) (lf 127555697705016) (lf 15638257833) (lf 15638257833)) (lf 3359035)) (node (node (lf 85837127663781805736280076) (lf 954865385784950808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175256455500754599946) (lf 16376127604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1675405039932162148) (lf 3375473))) (node (node (node (lf 4630814725) (lf 1135014318682636312) (lf 4630814725) (lf 4630814725)) (node (lf 3959808043) (lf 136353670299768) (lf 3959808043) (lf 3959808043)) (node (lf 1777753) (lf 9395535884) (lf 1777753) (lf 1777753)) (lf 68727329366109)) (node (node (lf 5301985295) (lf 102265520767034) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 1117010363385823310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 14093533220) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 1253401) (lf 117659019165712) (lf 1253401) (lf 1253401)) (node (lf 140750441922720) (lf 1564708) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906726059) (lf 134153572876356) (lf 15906726059) (lf 15906726059)) (lf 3342661)) (node (node (lf 221199) (lf 1135023664531472408) (lf 221199) (lf 221199)) (node (lf 1941725) (lf 108856349286460) (lf 1941725) (lf 1941725)) (lf 2023543) (lf 3187075))) (node (node (node (lf 13355786375) (lf 1116999920441557020) (lf 13355786375) (lf 13355786375)) (node (lf 4093943821) (lf 116559910125614) (lf 4093943821) (lf 4093943821)) (node (lf 1794139) (lf 107761535320076) (lf 1794139) (lf 1794139)) (lf 1153060609606910172)) (node (node (lf 5570453523) (lf 105564055928896) (lf 5570453523) (lf 5570453523)) (node (lf 12953526441) (lf 9298276025712291807322) (lf 12953526441) (lf 12953526441)) (node (lf 7852630117) (lf 909835981346619428) (lf 7852630117) (lf 7852630117)) (lf 3375385)) (node (node (lf 119309428007049) (lf 138552693194768) (lf 119309428007049) (lf 119309428007049)) (node (lf 1459221259480481796) (lf 1004403883113906214) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 8117540267814424346674) (lf 7584210991) (lf 7584210991)) (lf 3277139)) (node (node (lf 1318945) (lf 92369446633500) (lf 1318945) (lf 1318945)) (node (lf 12470512453668770955282) (lf 1004421477447696454) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 66528440295513) (lf 89620398407696))) (node (node (node (lf 11342520455) (lf 136352529449080) (lf 11342520455) (lf 11342520455)) (node (lf 11289920813158002606098) (lf 9150548930943806783542) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605853) (lf 945837291111481364) (lf 68725718605853) (lf 68725718605853)) (lf 2056431)) (node (node (lf 1243008891726479364) (lf 14228414576) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 855786745484361882) (lf 1004413776705437704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6912794663) (lf 107763548586026) (lf 6912794663) (lf 6912794663)) (lf 3326245)) (node (node (lf 12550627475) (lf 116559508078616) (lf 12550627475) (lf 12550627475)) (node (lf 1630345) (lf 1826876) (lf 1630345) (lf 1630345)) (node (lf 7718199347) (lf 945863679390810172) (lf 7718199347) (lf 7718199347)) (lf 3490145)) (node (node (lf 319523) (lf 116558702444572) (lf 319523) (lf 319523)) (node (lf 134704470319253) (lf 1099008066416705644) (lf 134704470319253) (lf 134704470319253)) (lf 136905775554745) (lf 14228414480))))) (node (node (node (node (node (lf 155653) (lf 119859854393360) (lf 155653) (lf 155653)) (node (lf 1315106069256880132) (lf 9150566931048665137180) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311307415701) (lf 6789032397843495747592) (lf 119311307415701) (lf 119311307415701)) (lf 136905641238745)) (node (node (lf 756688309476966532) (lf 878304193596047406) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12550824083) (lf 954868686601584698) (lf 12550824083) (lf 12550824083)) (node (lf 121510733455517) (lf 101165002326036) (lf 121510733455517) (lf 121510733455517)) (lf 2023615)) (node (node (lf 117108525670547) (lf 117658683834454) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575931) (lf 1004393985764278284) (lf 4362575931) (lf 4362575931)) (node (lf 16040911047) (lf 127554758180906) (lf 16040911047) (lf 16040911047)) (lf 3408175)) (node (node (lf 1286173) (lf 1134999475275661336) (lf 1286173) (lf 1286173)) (node (lf 15638143173) (lf 14966931530) (lf 15638143173) (lf 15638143173)) (node (lf 16577880275) (lf 990902974870536252) (lf 16577880275) (lf 16577880275)) (lf 3260771))) (node (node (node (lf 1335443) (lf 864780748853870616) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 116561118822464) (lf 101716168335497) (lf 101716168335497)) (node (lf 65426915254295) (lf 118756383326216) (lf 65426915254295) (lf 65426915254295)) (lf 8255135803)) (node (node (lf 9887580933094851559428) (lf 878307492667850806) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407855638) (lf 116561118363712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 11140382756) (lf 876645) (lf 876645)) (lf 17249018049)) (node (node (lf 5838921751) (lf 864774695634010128) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 14966489108) (lf 1564855) (lf 1564855)) (node (lf 1117020816129425576) (lf 13556596796) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408193)) (node (node (lf 88521223348365) (lf 864774698855563288) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173196812426) (lf 1004418177570586674) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 139104664576213) (lf 3539313))) (node (node (node (lf 13221601413) (lf 837759151358033948) (lf 13221601413) (lf 13221601413)) (node (lf 837765199679471754) (lf 1117012565630582874) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1549304248486510616) (lf 990868890009763852) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 114852675792889672658419772)) (node (node (lf 18143082815497) (lf 102265521045562) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023577) (lf 1135024768069632086) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 16375513124) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 48932092846101) (lf 116559909863440) (lf 48932092846101) (lf 48932092846101)) (node (lf 614467) (lf 122608700391460) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 118761349382226) (lf 1941613) (lf 1941613)) (lf 3342663)) (node (node (lf 1564833) (lf 9150566928849641881624) (lf 1564833) (lf 1564833)) (node (lf 15906611341) (lf 129757338239036) (lf 15906611341) (lf 15906611341)) (lf 16712130803) (lf 3506557))) (node (node (node (lf 13356032135) (lf 102265857007674) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 1117009267498352686) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033349713947) (lf 129751768203276) (lf 50033349713947) (lf 50033349713947)) (lf 1056831)) (node (node (lf 12013723795) (lf 14228676686) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 122610042732607) (lf 16711622809) (lf 16711622809)) (node (lf 15906709733) (lf 972892974139195428) (lf 15906709733) (lf 15906709733)) (lf 3490077)) (node (node (lf 7969822190145161576584) (lf 702645109988229144) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12027664488512300269574) (lf 1004421475300212774) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911023) (lf 990893079265771576) (lf 16040911023) (lf 16040911023)) (lf 3211609)) (node (node (lf 2214797329) (lf 954863187030097948) (lf 2214797329) (lf 2214797329)) (node (lf 8043744303020015894674) (lf 1004421477716131914) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 66528305946681) (lf 13087604752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352529055760) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 837769597523804214) (lf 100617059377319) (lf 100617059377319)) (node (lf 134705007206549) (lf 666607515668217864) (lf 134705007206549) (lf 134705007206549)) (lf 9445854497302812360920)) (node (node (lf 9597722763) (lf 116559909863459) (lf 9597722763) (lf 9597722763)) (node (lf 16443187379) (lf 981901279482298426) (lf 16443187379) (lf 16443187379)) (node (lf 14832803997) (lf 120956211920916) (lf 14832803997) (lf 14832803997)) (lf 8658067577)) (node (node (lf 10268876933) (lf 1135024766928781398) (lf 10268876933) (lf 10268876933)) (node (lf 8389107771) (lf 1004400582834143244) (lf 8389107771) (lf 8389107771)) (node (lf 15503777959) (lf 8707854088174666743850) (lf 15503777959) (lf 15503777959)) (lf 3309875)) (node (node (lf 33537050976269) (lf 7895990173451506008088) (lf 33537050976269) (lf 33537050976269)) (node (lf 1777801) (lf 14967046232) (lf 1777801) (lf 1777801)) (node (lf 16309182643) (lf 1098997064119550012) (lf 16309182643) (lf 16309182643)) (lf 3228009))) (node (node (node (lf 2483101701) (lf 963859940656201752) (lf 2483101701) (lf 2483101701)) (node (lf 101166412513416) (lf 14228455502) (lf 101166412513416) (lf 101166412513416)) (node (lf 12618104419557713788950) (lf 8117450172732132589576) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16980598971)) (node (node (lf 1171471) (lf 100066497790006) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 1116998268758130752) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 990885382684229668) (lf 942187) (lf 942187)) (lf 3195139)) (node (node (lf 14429659287) (lf 1134990677302771728) (lf 14429659287) (lf 14429659287)) (node (lf 11806492703664705601592) (lf 1004410478975811604) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960523) (lf 15570108476) (lf 7449960523) (lf 7449960523)) (lf 3522881)) (node (node (lf 8117288054694580748428) (lf 963853888912998424) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663117) (lf 1099000916571226162) (lf 1663117) (lf 1663117)) (lf 139104933028053) (lf 3342709))) (node (node (node (lf 2617319431) (lf 107212853329948) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 7084369475098456277038) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711885015) (lf 765688906493804556) (lf 16711885015) (lf 16711885015)) (lf 139105067245805)) (node (node (lf 1224996691971768328) (lf 1135009371618508858) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12416639129) (lf 136353669906544) (lf 12416639129) (lf 12416639129)) (node (lf 1990819) (lf 1062950674377408548) (lf 1990819) (lf 1990819)) (lf 3522833)) (node (node (lf 84628054252200188107210760) (lf 116560715268112) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1663171) (lf 122610042732580) (lf 1663171) (lf 1663171)) (node (lf 16980484331) (lf 134154915053656) (lf 16980484331) (lf 16980484331)) (lf 3293515)) (node (node (lf 1564827) (lf 9298275989428408090648) (lf 1564827) (lf 1564827)) (node (lf 61028197523471) (lf 1004418178778546244) (lf 61028197523471) (lf 61028197523471)) (lf 16577880279) (lf 3473791))) (node (node (node (lf 13745036271621) (lf 14228676776) (lf 13745036271621) (lf 13745036271621)) (node (lf 131403384971431) (lf 954868686333149238) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 7969822179145682452492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 14093889000144529899582)) (node (node (lf 14161436819) (lf 13087146062) (lf 14161436819) (lf 14161436819)) (node (lf 9150449853405433495704) (lf 122604673597448) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15906676933) (lf 1099005860212703268) (lf 15906676933) (lf 15906676933)) (lf 3440927)) (node (node (lf 6107144219) (lf 702645112269930520) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575395639430) (lf 14966669354) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657395039200723048) (lf 7969876246530466807864) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3490139)) (node (node (lf 270353) (lf 954868684588318748) (lf 270353) (lf 270353)) (node (lf 134704738771155) (lf 1004423677276291154) (lf 134704738771155) (lf 134704738771155)) (lf 113643749955258445950943288) (lf 107214597963792)))) (node (node (node (node (lf 1335429) (lf 92369916723224) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 100066833334326) (lf 100617059360903) (lf 100617059360903)) (node (lf 9002984002601856041108) (lf 74770817515528) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445854497302006923448)) (node (node (lf 11476787339) (lf 981891932828155950) (lf 11476787339) (lf 11476787339)) (node (lf 16376070322) (lf 981886980865081402) (lf 16376070322) (lf 16376070322)) (node (lf 1827035) (lf 909808493555843092) (lf 1827035) (lf 1827035)) (lf 8658034801)) (node (node (lf 14295474325) (lf 1135026965952036954) (lf 14295474325) (lf 14295474325)) (node (lf 68723839311901) (lf 1004418175020449804) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621361843598311524) (lf 12348522552) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506487)) (node (node (lf 85835946946058649289785356) (lf 819738702581776408) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663051) (lf 15571083368) (lf 1663051) (lf 1663051)) (lf 68727597867109) (lf 3506539))) (node (node (node (lf 4630618117) (lf 107212585173016) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468488) (lf 117661972627542) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9076798002144061571222) (lf 6789068428839538032652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846250171)) (node (node (lf 5301723147) (lf 1135014320695902262) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925158) (lf 14227996750) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 13153894436) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 14429642887) (lf 105564391079952) (lf 14429642887) (lf 14429642887)) (node (lf 106115624272032) (lf 1099000914557960212) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040960235) (lf 120959433146436) (lf 16040960235) (lf 16040960235)) (lf 3227973)) (node (node (lf 990879889489035404) (lf 981901277200597016) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1810629) (lf 1004421476508172344) (lf 1810629) (lf 1810629)) (lf 16980549861) (lf 3449251))) (node (node (node (lf 9597689991) (lf 981891931620196380) (lf 9597689991) (lf 9597689991)) (node (lf 4093992973) (lf 9297996778346138517550) (lf 4093992973) (lf 4093992973)) (node (lf 136903762026649) (lf 8117333081340843999244) (lf 136903762026649) (lf 136903762026649)) (lf 9445872513900345131228)) (node (node (lf 5570207763) (lf 963875884313002048) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 1117010363386036310) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 972885277557686308) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 119307280490633) (lf 119860995244048) (lf 119307280490633) (lf 119307280490633)) (node (lf 178125514752004) (lf 12819152934) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584211051) (lf 134155988795496) (lf 7584211051) (lf 7584211051)) (lf 3539279)) (node (node (lf 1826967) (lf 92369446354972) (lf 1826967) (lf 1826967)) (node (lf 63228026216531) (lf 1099000917779185732) (lf 63228026216531) (lf 63228026216531)) (lf 16577650871) (lf 107215269134371))) (node (node (node (lf 1188963496839159812) (lf 11275624560) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1071961176664227982) (lf 116560447275062) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 990868890009960460) (lf 1810525) (lf 1810525)) (lf 2105567)) (node (node (lf 15944596496389) (lf 119860995244067) (lf 15944596496389) (lf 15944596496389)) (node (lf 94905178124558541550665754) (lf 1004400582565707784) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274567) (lf 129753513033766) (lf 7047274567) (lf 7047274567)) (lf 3195173)) (node (node (lf 10537361547) (lf 837761899868667928) (lf 10537361547) (lf 10537361547)) (node (lf 13356277897) (lf 12819300408) (lf 13356277897) (lf 13356277897)) (node (lf 7852679219) (lf 8560262128882793775160) (lf 7852679219) (lf 7852679219)) (lf 3408225)) (node (node (lf 12953329817) (lf 1116978477548552220) (lf 12953329817) (lf 12953329817)) (node (lf 121510330785941) (lf 1004423677678944344) (lf 121510330785941) (lf 121510330785941)) (lf 113643749955257345633878072) (lf 107215269134352)))) (node (node (node (node (lf 1597575) (lf 819744752580083736) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447522) (lf 102265856589882) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48934106587207) (lf 765686707470549000) (lf 48934106587207) (lf 48934106587207)) (lf 8389615707)) (node (node (lf 7453250302387237781643) (lf 1135002774548742190) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16376070292) (lf 963875879145553984) (lf 16376070292) (lf 16376070292)) (node (lf 1585337443753328672) (lf 7969903248337021779988) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 8657969217)) (node (node (lf 1677910035) (lf 1135043458626453624) (lf 1677910035) (lf 1677910035)) (node (lf 516151) (lf 122605478903828) (lf 516151) (lf 516151)) (node (lf 16712016101) (lf 129754720993336) (lf 16712016101) (lf 16712016101)) (lf 3506491)) (node (node (lf 85837127663780156267462668) (lf 7896044216647034552344) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12175328513094792527882) (lf 16376389748) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1675407238955417700) (lf 3441009))) (node (node (node (lf 9463472261) (lf 107213659275292) (lf 9463472261) (lf 9463472261)) (node (lf 3154468875) (lf 138552693555324) (lf 3154468875) (lf 3154468875)) (node (lf 8120901719) (lf 76969840771084) (lf 8120901719) (lf 8120901719)) (lf 68727329366077)) (node (node (lf 11745222795) (lf 116560716128314) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 1135043453861691470) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 14496235556) (lf 1925351) (lf 1925351)) (lf 3211529)) (node (node (lf 48929945346069) (lf 119858042454032) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027620231119008) (lf 1826852) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 118760544075846) (lf 16040943787) (lf 16040943787)) (lf 3162439)) (node (node (lf 10551816850932691550222) (lf 8043744270026546003992) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1810573) (lf 122608834625596) (lf 1810573) (lf 1810573)) (lf 8121147479) (lf 3219847))) (node (node (node (lf 11208351879) (lf 1135014318951071772) (lf 11208351879) (lf 11208351879)) (node (lf 7315365925) (lf 1116988373153202222) (lf 7315365925) (lf 7315365925)) (node (lf 51133398278219) (lf 108861046964236) (lf 51133398278219) (lf 51133398278219)) (lf 1139548161054703836)) (node (node (lf 82814444134824463330082835) (lf 107215269527616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526425) (lf 1135043453861691504) (lf 12953526425) (lf 12953526425)) (node (lf 7315693637) (lf 945864778902454308) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 6789122479188201341064) (lf 1135043453861691408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1745093) (lf 1004410480183771174) (lf 1745093) (lf 1745093)) (node (lf 7449960527) (lf 882806686598266936) (lf 7449960527) (lf 7449960527)) (lf 3293523)) (node (node (lf 2214830105) (lf 1116985077034582044) (lf 2214830105) (lf 2214830105)) (node (lf 120410953392339) (lf 1004423676470984774) (lf 120410953392339) (lf 120410953392339)) (lf 70926621122665) (lf 107212584452112))) (node (node (node (lf 92919001325701) (lf 138551552704636) (lf 92919001325701) (lf 92919001325701)) (node (lf 11289920815357025861650) (lf 9150566945342316298294) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8389369885) (lf 972858889278357524) (lf 8389369885) (lf 8389369885)) (lf 2056415)) (node (node (lf 1243008891927830532) (lf 14228676720) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1126004372998078634) (lf 1004418174752014344) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040927463) (lf 108863060230186) (lf 16040927463) (lf 16040927463)) (lf 3162407)) (node (node (lf 14698111123) (lf 963862689435271192) (lf 14698111123) (lf 14698111123)) (node (lf 14564253833) (lf 13154902084) (lf 14564253833) (lf 14564253833)) (node (lf 16577896691) (lf 990899676335603772) (lf 16577896691) (lf 16577896691)) (lf 3514795)) (node (node (lf 417827) (lf 1117009266290393116) (lf 417827) (lf 417827)) (node (lf 121510599237829) (lf 5460866824533992112136) (lf 121510599237829) (lf 121510599237829)) (lf 136905775456441) (lf 14228676624))))) (node (node (node (node (node (lf 286725) (lf 10939662352) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 1134992876326748188) (lf 1368103) (lf 1368103)) (node (lf 134704738771093) (lf 630578718649188360) (lf 134704738771093) (lf 134704738771093)) (lf 136905641238713)) (node (node (lf 2885787659) (lf 864786796906020910) (lf 2885787659) (lf 2885787659)) (node (lf 16308986035) (lf 9150449853951027707962) (lf 16308986035) (lf 16308986035)) (node (lf 16980353243) (lf 9932603412) (lf 16980353243) (lf 16980353243)) (lf 1958111)) (node (node (lf 14295408787) (lf 117660831318102) (lf 14295408787) (lf 14295408787)) (node (lf 35738222026781) (lf 860280996711710732) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 129753781469226) (lf 16040911015) (lf 16040911015)) (lf 3522863)) (node (node (lf 33537051025421) (lf 6715398552731947221016) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564237449) (lf 14094426194) (lf 14564237449) (lf 14564237449)) (node (lf 16577880243) (lf 990907372917112892) (lf 16577880243) (lf 16577880243)) (lf 3309923))) (node (node (node (lf 7158066364012550996100) (lf 878307490654584856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 105564391473216) (lf 128105521160359) (lf 128105521160359)) (node (lf 65426781003847) (lf 120955406614536) (lf 65426781003847) (lf 65426781003847)) (lf 16980599027)) (node (node (lf 10537246859) (lf 116561320263734) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407757334) (lf 1117009268706312256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 11408850980) (lf 942181) (lf 942181)) (lf 141304157634752)) (node (node (lf 10268893331) (lf 116558433288208) (lf 10268893331) (lf 10268893331)) (node (lf 1564847) (lf 1004400583371014164) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 14093533244) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 121506840682637) (lf 9150449835259330035736) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663173) (lf 1004421476105519154) (lf 1663173) (lf 1663173)) (lf 16980549875) (lf 3178869))) (node (node (node (lf 882786900221427845) (lf 878304192388087836) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1053944579064422562) (lf 136350717116528) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14564384981) (lf 6272640659568023879692) (lf 14564384981) (lf 14564384981)) (lf 114852675792889672658288700)) (node (node (lf 1224988445433233416) (lf 107214866874426) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1405189058262908952) (lf 119860995424346) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925315) (lf 101159096746020) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 48932092846089) (lf 864791188308672528) (lf 48932092846089) (lf 48932092846089)) (node (lf 680003) (lf 122608834625572) (lf 680003) (lf 680003)) (node (lf 7584194661) (lf 120960775323736) (lf 7584194661) (lf 7584194661)) (lf 3162443)) (node (node (lf 1826977) (lf 9298140881439586730008) (lf 1826977) (lf 1826977)) (node (lf 1062970471896088716) (lf 134155384815676) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16712130791) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 105564391891008) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142112669538808283150) (lf 1135023666007867438) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12765696388745191374874) (lf 134149814779916) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1007727)) (node (node (lf 14161207443) (lf 117660831105102) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184553) (lf 134155384815679) (lf 136902151184553) (lf 136902151184553)) (node (lf 16443580645) (lf 990910671452045348) (lf 16443580645) (lf 16443580645)) (lf 3522845)) (node (node (lf 7969822190145161560200) (lf 954848893110288408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12027736546106338197510) (lf 1004423674323501094) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407344877742) (lf 1044936275599523896) (lf 131407344877742) (lf 131407344877742)) (lf 3277145)) (node (node (lf 4362346521) (lf 7084387479601361141788) (lf 4362346521) (lf 4362346521)) (node (lf 8929188018558074372242) (lf 1004423676739420234) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 70926621024345) (lf 95668450738192)))) (node (node (node (node (lf 1106053) (lf 138549404860432) (lf 1106053) (lf 1106053)) (node (lf 96218610196615) (lf 864791195288076342) (lf 96218610196615) (lf 96218610196615)) (node (lf 134704470204565) (lf 8707529810309797806088) (lf 134704470204565) (lf 134704470204565)) (lf 9445854497302812360888)) (node (node (lf 10403029131) (lf 116559910035502) (lf 10403029131) (lf 10403029131)) (node (lf 16443138197) (lf 116560715710522) (lf 16443138197) (lf 16443138197)) (node (lf 139103053717661) (lf 129752305074196) (lf 139103053717661) (lf 139103053717661)) (lf 8658067569)) (node (node (lf 14295441557) (lf 119857707090010) (lf 14295441557) (lf 14295441557)) (node (lf 68723570860061) (lf 1004410478438940684) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 11945869362) (lf 1908841) (lf 1908841)) (lf 3326259)) (node (node (lf 51129237020685) (lf 9150368770466037219352) (lf 51129237020685) (lf 51129237020685)) (node (lf 1908873) (lf 14765514844) (lf 1908873) (lf 1908873)) (node (lf 9224480056519836713138) (lf 1099005860212703292) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3260777))) (node (node (node (lf 4630585349) (lf 963877532842246168) (lf 4630585349) (lf 4630585349)) (node (lf 127555698237606) (lf 117659019165774) (lf 127555698237606) (lf 127555698237606)) (node (lf 12618104419557713690646) (lf 8707745983091911983112) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 16846315739)) (node (node (lf 3154255887) (lf 107214598438966) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 9298276011418640646208) (lf 135802102669479) (lf 135802102669479)) (node (lf 876579) (lf 11945787428) (lf 876579) (lf 876579)) (lf 3219847)) (node (node (lf 12282159251) (lf 92369445945360) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 1004411578487455764) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266891) (lf 15838576700) (lf 8255266891) (lf 8255266891)) (lf 3547567)) (node (node (lf 990879889489084564) (lf 1116976278525296664) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15906463941) (lf 1004410481391730744) (lf 15906463941) (lf 15906463941)) (lf 16980582645) (lf 3252619))) (node (node (node (lf 4764803079) (lf 116559172567068) (lf 4764803079) (lf 4764803079)) (node (lf 4093992997) (lf 954863188238057518) (lf 4093992997) (lf 4093992997)) (node (lf 14564384921) (lf 7305676342096147333132) (lf 14564384921) (lf 14564384921)) (lf 141304224719085)) (node (node (lf 1204243) (lf 1135014320964337722) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 138552693194864) (lf 16711622839) (lf 16711622839)) (node (lf 8929278100447367282850) (lf 120952453562404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391763)) (node (node (lf 101715094462601) (lf 116561117970448) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 122610311200804) (lf 1728707) (lf 1728707)) (node (lf 16980484325) (lf 129757136912476) (lf 16980484325) (lf 16980484325)) (lf 3359055)) (node (node (lf 1826971) (lf 819747501627588636) (lf 1826971) (lf 1826971)) (node (lf 1504262753983479822) (lf 1004421477313478724) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16577880247) (lf 3506559))) (node (node (node (lf 9739988966106397196292) (lf 117659019796566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 855780147877691534) (lf 864791191529979958) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675162) (lf 882782497342455820) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105595)) (node (node (lf 7748434236364146507923) (lf 136352529055822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1004393985495842824) (lf 1531963) (lf 1531963)) (node (lf 1099008067021611204) (lf 11140562982) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3473695)) (node (node (lf 3959644171) (lf 9150287705672744402968) (lf 3959644171) (lf 3959644171)) (node (lf 1630405) (lf 1004421475568648234) (lf 1630405) (lf 1630405)) (node (lf 1657395039200706664) (lf 8117450199120411656248) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3244381)) (node (node (lf 532513) (lf 9150449837458353291292) (lf 532513) (lf 532513)) (node (lf 119311307530389) (lf 1062972121699680338) (lf 119311307530389) (lf 119311307530389)) (lf 113643749955258445950812216) (lf 102265520603152)))) (node (node (node (node (lf 1597573) (lf 107213659242520) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 1116992774421282870) (lf 127005875364007) (lf 127005875364007)) (node (lf 9003002017000365523092) (lf 990866690986508296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445854496202495295672)) (node (node (lf 11476885643) (lf 107214061568046) (lf 11476885643) (lf 11476885643)) (node (lf 134152768077972) (lf 9298140900131284402234) (lf 134152768077972) (lf 134152768077972)) (node (lf 1827031) (lf 945837291111677972) (lf 1827031) (lf 1827031)) (lf 1056889)) (node (node (lf 14295408773) (lf 136350381572208) (lf 14295408773) (lf 14295408773)) (node (lf 8389107741) (lf 1004421473555382284) (lf 8389107741) (lf 8389107741)) (node (lf 16712016103) (lf 107764488110136) (lf 16712016103) (lf 16712016103)) (lf 3522871)) (node (node (lf 85837127537679366701088780) (lf 9150404799263056248856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 58829979639883) (lf 15839256684) (lf 58829979639883) (lf 58829979639883)) (lf 13724936103172250681444) (lf 3244397))) (node (node (node (lf 2483200005) (lf 1116982327987077144) (lf 2483200005) (lf 2483200005)) (node (lf 127555698237576) (lf 119860995883098) (lf 127555698237576) (lf 127555698237576)) (node (lf 9076798002144061472918) (lf 7969660049559096819724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16846119099)) (node (node (lf 3154239495) (lf 864793393975787578) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925142) (lf 136353669906510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 13288128548) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 14429905047) (lf 11274928144) (lf 14429905047) (lf 14429905047)) (node (lf 140750441922744) (lf 122606686879780) (lf 140750441922744) (lf 140750441922744)) (node (lf 16846266603) (lf 127556503011396) (lf 16846266603) (lf 16846266603)) (lf 3260741)) (node (node (lf 270363) (lf 116558434009112) (lf 270363) (lf 270363)) (node (lf 1941701) (lf 1099000916973879352) (lf 1941701) (lf 1941701)) (lf 16980549845) (lf 3506553))) (node (node (node (lf 10134560903) (lf 89620667564060) (lf 10134560903) (lf 10134560903)) (node (lf 7315365931) (lf 954868685796278318) (lf 7315365931) (lf 7315365931)) (node (lf 16711884953) (lf 101164465455116) (lf 16711884953) (lf 16711884953)) (lf 1153060609606975724)) (node (node (lf 5570224147) (lf 963877535526600768) (lf 5570224147) (lf 5570224147)) (node (lf 136901614297257) (lf 9298276023513268551766) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258181) (lf 1044942872669356068) (lf 7047258181) (lf 7047258181)) (lf 3293461)) (node (node (lf 119309428007061) (lf 14227996688) (lf 119309428007061) (lf 119309428007061)) (node (lf 1459221259480481796) (lf 14966636582) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211047) (lf 134156257230956) (lf 7584211047) (lf 7584211047)) (lf 3162451)) (node (node (lf 1826959) (lf 116559508111388) (lf 1826959) (lf 1826959)) (node (lf 50033618214931) (lf 1004413780866187334) (lf 50033618214931) (lf 50033618214931)) (lf 9150697582724241866934) (lf 119859854393379))) (node (node (node (lf 92919001325703) (lf 13087604848) (lf 92919001325703) (lf 92919001325703)) (node (lf 8781505959233624260750) (lf 1117009268035223606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8389369947) (lf 9932406804) (lf 8389369947) (lf 8389369947)) (lf 2105535)) (node (node (lf 1243008891927830546) (lf 119860995842138) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 94905178124558541550600218) (lf 1004410478170505224) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274535) (lf 101166478721066) (lf 7047274535) (lf 7047274535)) (lf 3260709)) (node (node (lf 12550643867) (lf 864783497632940056) (lf 12550643867) (lf 12550643867)) (node (lf 1777863) (lf 14966784056) (lf 1777863) (lf 1777863)) (node (lf 7986896979) (lf 8707836081472738623544) (lf 7986896979) (lf 7986896979)) (lf 3440993)) (node (node (lf 105563922071704) (lf 963886878959517724) (lf 105563922071704) (lf 105563922071704)) (node (lf 134704470319301) (lf 1062972122102333528) (lf 134704470319301) (lf 134704470319301)) (lf 136905775554793) (lf 10939383824)))) (node (node (node (node (lf 1204363) (lf 878301993096364056) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1116994973444538426) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 65426915254355) (lf 101164197019656) (lf 65426915254355) (lf 65426915254355)) (lf 8389615675)) (node (node (lf 1155085) (lf 1135014320159031342) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1135012667535769664) (lf 1499191) (lf 1499191)) (node (lf 193522637176864) (lf 7969939277134040809492) (lf 193522637176864) (lf 193522637176864)) (lf 1056833)) (node (node (lf 1677910023) (lf 702645106632753168) (lf 1677910023) (lf 1677910023)) (node (lf 516143) (lf 1004393986301149204) (lf 516143) (lf 516143)) (node (lf 136904835899561) (lf 134152767569976) (lf 136904835899561) (lf 136904835899561)) (lf 3522875)) (node (node (lf 85837127663781805736230924) (lf 9297996766251510611992) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12175328519691862294538) (lf 122607492366386) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1675407239156768868) (lf 3457393))) (node (node (node (lf 10000343173) (lf 783715955829489692) (lf 10000343173) (lf 10000343173)) (node (lf 7181033515) (lf 117659019378774) (lf 7181033515) (lf 7181033515)) (node (lf 5973401625) (lf 891789696731217932) (lf 5973401625) (lf 5973401625)) (lf 68727329235005)) (node (node (lf 11745222791) (lf 116561320296506) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558553) (lf 981902380738756694) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 14764703780) (lf 1990887) (lf 1990887)) (lf 3227913)) (node (node (lf 48929945346057) (lf 11275206672) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 122607492284452) (lf 1597507) (lf 1597507)) (node (lf 16846250155) (lf 129755660517446) (lf 16846250155) (lf 16846250155)) (lf 3227975)) (node (node (lf 1319067) (lf 963853890657894424) (lf 1319067) (lf 1319067)) (node (lf 1941645) (lf 122609103093820) (lf 1941645) (lf 1941645)) (lf 8121147447) (lf 3375485))) (node (node (node (lf 13355835527) (lf 95668787241006) (lf 13355835527) (lf 13355835527)) (node (lf 7315169293) (lf 963886880167477294) (lf 7315169293) (lf 7315169293)) (node (lf 51133398278171) (lf 118756651761676) (lf 51133398278171) (lf 51133398278171)) (lf 1153060609204256988)) (node (node (lf 10134659219) (lf 1116998271643877440) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 14965792804) (lf 16711688377) (lf 16711688377)) (node (lf 7852564549) (lf 1098987168514752548) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 7969714099905612644488) (lf 756690509505986584) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1613957) (lf 1004411579695415334) (lf 1613957) (lf 1613957)) (node (lf 7449960495) (lf 909828284765143096) (lf 7449960495) (lf 7449960495)) (lf 3342675)) (node (node (lf 2214830097) (lf 1134999475544096796) (lf 2214830097) (lf 2214830097)) (node (lf 133605092925651) (lf 1062972120894373958) (lf 133605092925651) (lf 133605092925651)) (lf 70926621122649) (lf 89620666875920))) (node (node (node (lf 10268778629) (lf 819750800632234030) (lf 10268778629) (lf 10268778629)) (node (lf 12550856883) (lf 1116992771199991862) (lf 12550856883) (lf 12550856883)) (node (lf 1567320846287716380) (lf 765693304540315668) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 2056383)) (node (node (lf 86321931657363) (lf 136353670520952) (lf 86321931657363) (lf 86321931657363)) (node (lf 1126004372998078618) (lf 1004423672310235144) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577798375) (lf 111062083518506) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 12550627467) (lf 981877087944785944) (lf 12550627467) (lf 12550627467)) (node (lf 1777861) (lf 14966882372) (lf 1777861) (lf 1777861)) (node (lf 16846332147) (lf 909835981346619452) (lf 16846332147) (lf 16846332147)) (lf 3539297)) (node (node (lf 1368227) (lf 1135023664799907868) (lf 1368227) (lf 1368227)) (node (lf 134705007239381) (lf 630578717038575624) (lf 134705007239381) (lf 134705007239381)) (lf 141303956283625) (lf 117658683621392))))))
set_option maxRecDepth 524288 in
private def p22925 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0a35cc7cb0d711da63e587688ec31f2c3b0474f8f961d3a38dc7cb0e351c463e587108b871e642e147898f321ea23b3c7990ecd1dbe3d7876e8e931ebc3a447658f7a1d9238cc7bd0e311bce3dd86f28d531eec35447578f761d5a336c7cd0cd91e1e3e8866c8f0b1f3c33647838f9219b22e1c7b10b8514ce3ca853289631e1425847818f0612c2379c78109611bc63c484b08ddf1e1c25841bd8de206f2376c6ef03791ba637981bc8d9f1bb40de46b98dd206f206ec6cf01b9003635c800c8d6b1ad400646b18d620032356c6ad00191aa6354800c85eb0c6c17a42f786360bda1cdc34507350e7e1a2839e87b70d1c1ed4e6183de398272bc3231cad0ce619083389c6307fc7184e11892e3842714c3231c5138ee1a78e3a9d0707b47004ddd8d3e37726fdc58d1bf50d6e1a0835a9bab0d0c6ea40e186460382138c32704e109de1938276848b0804122424984020922123c201048d11ae24a846a874b0d341d242b5864a0ad215cc32505710aee19282ba86070c8c18142fd86460bf217dc32305f508860ff8220843b07fc10e422383fe088a125c20104950fae1a783ea87cb0d3c1f2421b83fe086a21cc497087110de24b8436886b125c21a42b3864a0aca15bc325056d36b61918dac8513080c144424d840209321f4c34f07d110c624b84308867125c219433786420cda19ac321066911ce24a847288df1254237446d892a11b2238c49508e10db61a5836c9cc70b647314e5f889e397a1f1c34f07c53a060f98e049b8f125c6e34dcb864a372a380c1ff0e0139fe3d3859a9cfb052c73dc7770dbb1ed436e42738436088428382728dd71bac0de4e7980720d6273bc0fb1c17382c1ac4e7581aa2a1a389c7b50e2539ce0bb81aa9ce3166c1ac8e6f8e721eaa736c0d3150d39ae0f9833a9cd307d419d4e678dae1eaa30bc0590c2d0db6032850d06d9189e101862d0c4e0a22732c0bf017a009a1acc34106b1398e19285cb02560ada730c69f093931866468d2b031a31821f3c34f07cd397e0968e469cbb07841838e5b82d6066272cc1e30efe0664373c72f0dcd39160f78e449caf18b417e4e5584860bf2729c32502560aca728c7770f671ed43d94e4f9c9e25dc16089729c9f0b141618a0e9c9b140c2924e4b80b200fc0424e498ce219e432a4a87868200e407c8e0b06b10f9e2c683e6942f285c4c149ef869e0d2420a49e9950e27bc18289e89c8f125c2e8836b086d0f9e07683e69c8b1a7c24e8ddf1b510bfe19182fe9c8706fc0e4815c9c8301640424a1794520afc50b4e3f838e07540ae4e3d9c5a07c40e481ae9c77038c1f44e39802e00740424e379c5e38c271ac01b010938ce24b84589c63016411043e3892a125c1f14e2f8a16141c345427b83fa09ea716c1f102b92a1e1858311150d38ae1308c3a9c5318b417f43398d460ce2713c34f07cd389627a804f0a2a01cc3c886c18ee21b02711c1ff0a0608726dac32103ea0ce2381cdb50e053886057826a86030c8c1804e1f864618b41804e1d82ee06c213ac32704e9386e19081f30669386626b85149c2f09c470ac5650ac6133a642c41d088931b61b68392986f25bc051892a986b30dc0a38143186930de6368141186d307e6428c1f02863462709c6790cde1852708c12d0869383e0df81c902bd1ce63b887389c1b06fc0e481648daf1dc436b4dd99bb2382e39d86d98e421b62704c6a30cb5381e2ad831f015e09a2702c6a306750cc6348831903de0c4c1984e038d260cba700c69b093d0d5e1a084dd06ad37fe31486a10d1537f61a5849706d91c260a180f882cf1eec384416382c607040b34dfb81da0faa152c31d054937e635e87329bbb0c646ee4df7805e0d5a6fac43f137537ce3918df18f961c0a6f7c49f032e37b63ba86e38f861b8a6f5c1f51bd304b40b24de79b6a1d3a314c6290c4e133a10fc1ff043d0cf6190833c9bcb139c303852488d305b42344de383de37746f0c49f1bbf1cac3bdc77d0ef537760f7833285a704ac0fa82d302c9376e24a83230c6e1a2a0dac4510a2e18320d9c1b3037e06d26ecc0d301f5375e26c82049bab13ec02983689ba71bd435ec7bd0d79185e03283928c27185c33886129ba307c40b04dcf815606840d281d88f2f1ebc3cb4dcd8c7a1672359c6b30f5216726e5c5d5026e0ada3a3c7470f761cc21adc4df00720d6a6e4c0d501f5371e2ea8137086937160f181bd093a1ba43e587729b8703ec6e0c6f70dab1e6436a4dbf837a1dac3e186ea8bef17dc2ff868a9b7b1b7c3be87b69b77070c0e082750d020ae26dcc09101551c062818227055a018411040e18c6a0bf2003c007000a1c0206fc0e101be07626dbc32704e5197e12b8cac8cbb1974337865e8e0315d413d46bb8d761c023a1c7710e8536d63e5879a8e7b1eec3a346ab8d561cf23adc6b30eb51e2e27a83668d5f1abc3c5474d8a2a12ac2cb470b8d661c2a137c32704dd1ade35b874c8dfb1eec37e4db38ef21b263d086c89b6304c409a8026825f04cc0978026824f04a4093802686770c8419d4daf815e032a6d6c1f3067536ae38d87cb0f7d36a618c83309b4f312c12f8d069b4b30ec6618da384b2329a6d0c25f18cd367e0e081c9036136760e181cb0361366e33b866f02ee0bfa6ccc05d00c207621aac34106a9365e13082571895365612b825d194d) (q (ReplayFast.packedGroup 6 0x8127d7c4f51c313eb604181649f5715ec06d83469f530e1c30a4fa78b361e2437b4fa58aea166a71dc5811c753e8e172810f02c1086e192832700b2086a7d0c55b0ad510b6220842c9f3f0c6c30f87829f3b1a7475fc1eb1d7d162e10081ff04e1161e2c585868c93187c3244f9b8a1e3c941c94ef181763bc27ccc75b09613cee0f680b11e7612827cbc1f506693e5601684e11ba701cc6e982049f27013401780731f2337e41aa4f8f82461a5c7c6c1e91f17052c36e8777094111be0c1863708dd38de3488e369d433a8419942f582d6187c17a4f898ba60aea7c3c69108ee127a77ec1ed1df93e161ae84169b5b09d476a86731b593b7e18b823b1dbd3e0e23e819a885b048c2de842c9f0309e42c8829a9eff11f451e4f7d8d4a0cf238bc7170efd3dee221843f15ad3de6097802705020ada075c2c301d50a9e16181210b7e0a9a7bbcc5704be32c27baccbd1a96097c62f4f738ab21e0a7b8c137087139ee0f48e7a9edf11dc4b84f6d8c3a3aca0a6c1e902993dae2de85ee81d704847b240e781d6039c0ec4f69887a25a27b3c3dd08613d9634b81e9088639ea54ac61f0c3a2a527b1c32302ee07627b0c179074211c27afc69b0a92187423b86489ebb07cc16d83389eb7094459d4f59815204440d94f57996631641288cf89e5f04947974f119e220d627aac53b04913a7e0f78e9e9ea7124432d4f5182ee38a20aac15504653d3e05881df1e9b3b8c7a5cdb301911c2e34d81ed0e153d2605f821504e93d1e3ad83da8ddb1bb40644f45807a02aa7a1c43f024638842504f41809a082a79fc26f03a20aea79ec61d0c91395672a81989e770f3c79cc7510ef13cde09b84368e0b1e543824e37893a38dc3234f3587d6105a759c6911d653cce732827488db0d3c1a6846c9e6305dc0d74f2f8b820a92796c773093d0e8e1d18f2b830211c2794c0a31bc53c9e37487549e4b01a40654f239d1a032a790c2d1067a3c7e33886731e2d3956372871c8d9f1b7436747cb8a921a447418e550ef2199c3e54f1d808636e278dc04301553c6622981629e2b0834138826f0d023c5235bc3d1079e13d435b839e9e2f083413a8f1583a20ae2789c3dd1b8d3c4628a8f0f8d5e1cca786c069040e3c2e28782349e1319fc32d4e03807e380c0134f079c6e1272780c3111e011c86390816d0c3a06f421084669e0b07bc74e4ebb849209142a08eba9e071dac3ba4f019b52066c77fc6e50e553bf605880c89d9b3b341ac470b8ab202c46f146b183860cea08fc7610ee6128208ec11f023a09ec38586b09dbb05ac76e4efb8e0615aa77cc17302ea009a76ec30f1db91bb636486ec9c3f05dc70f4eef8ab602bc3b987791be21b243cc8e071dde032277bc6710cf2196a77ac23b19f13bce2e6868a9de315841e745878b0e1a2a134c56104d138760f98e1c9ddf09642b54eed8a2a1abc37a4eeb8ce609d2774c72b0ddf1dec25046b78d6e1bba773c3150d2636a2772c68104ed3b8e23e8691093d3b863518e689dbf05ac76ec61f05ed3b6e29d82469db336a432487950e493a4e749856a9daf15141e34e7b894239ec0a64e558d3639547414ed584de09d42b1824a9da7138c768c03b1d9f0d4c1028ecd8df61cea765cdb309413b2609782b89d8f11f46f64ec58c6e11ca6f6c1e301463a0c6f6877903761b240644ec382560ada74dc5591d353b060578ebf9b523a840644ebd9d2a15aa75dc18308e11f1e37387c69d73070c0e8815e9d6f04ac15c4eb580b2087a759ce55093d3ac6281821e9d5f3a846d44ead82f211c2755c559079d3aa639087c49bdb078c6f64ea783e2042c0d64663830618dc238456f8d0210da2b4c56f0cc615a2752c1e11d471a746d44ea18d961caa74fc69f1b5137b67418ded03353a7634f8de11b513a6e05883ce9d333a4c2b64e978f3215b2737ce6f06a53a5639687a49d273a3c2504e91893e3a3e3bd87a29d1b1d3c36346cd8d9a15b2745c75b0e6d3a2630e84669d0f02c435c4e8583a2059272ac6491c6f1e543ba4e2b86b21ce43774e218d721dca70bc1f30679380e02a805703b11ad635a86ee9bef13942924def837a1e126f1c0c90ad61b3636687a49baf00640424dcf89be39c26ddc4e51c9936be05880ca942f32d426f8cc48fa31a443e7c47d09391f360918dc48f971e642b547c98e360bd23e1c0431b9d1d3626a874c84e707fc13947c1864e385a3dec1ff1c6d1eee0f18dee8e1300ac38447b58632378a3d8c3271ca91ebe12e8e2a8f530c7c71047a19c9e285a3cfc3191c051e2e1a08df68efb07146dd477186861e2a3b6c1f91bad06d62e381b486670c641994269863e09a2397c1eb1b5d0da61a18368854f0c74153420b83f6082a104c1fb041109ae18f826a84cf0c7c133439d868a0e72102c1f9040909f60fe827c865f0c64197432d86320cb2195c31906550f6601c835486a70d041a94347868e0f621b2c34306c90d9e1a183668dd31cbc374472d8e5e1cb238fc72f0e3d1c5e39787168e0f1cbc38346cd8e5e1b320dec77d03791b963be86e48ea71df43a947218efa1db2365c77d0d951b7e3be86de801b1c8400646fb8e421bea362c7210d891b0e39086c28e1f1c8438746b58ee21ad23aec7710eb91e663d0879e8ea31e843a847638f6a1d8a06ec7c301b91e563e187c08ed71f0c3b547838f96) (ReplayFast.packedGroup 6 0x183439f85e70bb617a45db89550ea212fc383836113ea2da44fcc39302a6089472549f5887a3752383cae70dfa2e543aa8be103f61bcc298852d0a5e1e1c3838dfd06f60124580851300e2381c104495597f2125c24a841111eb2fcc22e843d157d1e3626b84ab09ee13d43aa80351ce11d5624b8b6906da2f8239fc03509ae0d0404f8497039e125439f8be917f20d64398873d0e961d541a78dfb07ca2eb40fe86f3072e2b4c21f89c51d4e40dc0c98b7a872f125c1cb8abb08f210fc4fa810b20551d5624a841117e611745644751892e1254809474b892e1254256857115d6404c5f9473f806a135c24a83590e6e1e2439f8411159211dc2cf473f89ae1ade24b849501c62d541f5466d892e13dc27a8b6706da2f72213d053172a2c94213866d0d6e2f4401a84d707c62fb404483590e621d5c39f8ff90ea11cfe39f83e317da0d143a5875501b61d423aac75707c62fb41a3857b0ea30a3c5d4474b87ae1aa43a58bdd083a013c5fa838d15fd1d2e24b836d16ce0dec0268afe8e7f07e45a746b78cda0f8c35b845d17111afe29d85508d6f125404f81c7039e1adc0d889f88d6f0f8c0c98b9f168514ce1e787530a6519b65df825b169115e604f8ed6884f0f8c5ca867d0cea125c24a83b706fe0e0c1b7842717c62f945f38bd7083a2afc23b865b2035109e1f18b91084e2fbc5f58afd17b2134c014804f09ea19b439f857906d119b63a490548af31afc3c6807308821452213c089092e125422e8ab311ea2afc4aa8ac703da02c42ac869b084e2b845ef8bdb07a214a4210841f0eaa1d4457586e90cda1d2c06c85791e8d109e1a2841d084e2b945fb84a109a614a43b9874f0f0615e435b5053a0a62c9282cc45d1ff1415e01a83590e621cf45758b88a0ab14a4575825f1695414e1fd840f172a414c5a28b4f16962d2426b803506b2117439887571ff20a3c59f5053972a103c1fd8b9f8066136412d8bb917862f045df845d06b21cc43ab8ff9051e2e7a808c35520221cea816c75b205941462218497087e2b0a827c491035d41362218abaa09739442f9504987de0f92823c5750b39411609181e9087e1a4473e849c800714a43ac875b0e921cdc1cf800306ad410e0678a86a0830134354503f8c762b2a81ec3f707c540ee0af829102c91ace3598736a073027c0e381cf092a03c40c781ad08ba27e281bc495087a281281ac3f907c940ce24a89ff08f22b2a818c495205f026c2a083a4a05b1cdc1aa44298852109c1e583c91bdd02e600c80aa816b02d405c86a8a05710f44d750298f2a1912812c4952049409e24b84951621271e0e381cf092a271423c896f137204540d7496b92d611e423e89c6a04b26d423c89669fff0f647ff873a84d302ec13450239622105a810c1e3202a127a80fc497092a407623b8abea037125c56250198d3a15640f58e979d2e0cca80bc69b1d064056747856c9d2f3a5c394501381c60faa1f2c497092a0f921f1c58107c50f9607183e4a0231b6407d4b11869e37ea13dc29f04f52c16588836d1609192e348864aa01f11dc4fc4999862a0c3c4cc4ed98d26187476c42e983ea0ba419e4f6f83fe08ba4b5cf6f12d51d7636b875d01f211041a3500d80a60822805c34700120da2804c62b08d5401e0bc847286cf13d40278366a00b0aa411050038c5a195a800c4f71e813ffe36c80f89ee317547b84e8b9d160d627fecff30bdd3fee5be8ed316752c1e2718b069ff3036c2bd83da9fef3f343c24ff589c600ec1ac4ff38e5a1ee254bca9708f227aa378c27d0e1e1bc27f8c69906653fbe25a8fed898a16e21c8c391045d3fae0a089729ba701346e94fe986b23a2c1a34dcd8ae637324c3c2c1058a261a7dcc04d00e53e862f1859a96ab15c42cd4b0780763ee2575c08908ba0e7a33fcaeb06a22cec5aa8fa10cfe2c1a7d0cb551f422cec1288b6a9d9f13647dc4aeb9d9e2df459d8aeb09b20d6439d86fb1d9e2cec3b68aea9d9f2cec01d8033160e3fa45be4b0796aa3e8459d8b0704a63b3a7f4cb3b00762d5433fc3c3076219fc7674fe7828a03e27f2c4f50a253f8e3d08b7495d72bac5c94ecf96aa3e845be8b9716d60f0c1288b089c47035407c4aeb87022df459d84e3064a2d541938e2304523b3c01d802f15d53f862c084ce9fbf00bc1ac8df900e13f76017873b0e661b0c3578073058638627e4c6c300e53e861918325064e091c7e482449b7b048c7b587a99b7a052a381cfa10e061ea27ebc03b1fae08127edc04f00e53f662c080e307f6389a7ebc6f51f5f1abc7d74fd5809e0504039424d8122093233fc67f06461a2419283271faa12f42a18223003209127eac323064e094c1238b6a9fa700b43b646ef8dde1c52526c4d514993f463ad87409ddb1364776876c9f9f13542f08e249f9b02ec0de492392460b044924dc181a63702526c57514993f2e01b81411b813f2625e8fc78032088a7e2c14700e53f0e0458531073d29362f0859a8dbf1c5436f814a9313293416189889f8306ac1e081ae9f7f16042dc4fbd86460c94556c0ed0b1a0a22537caad058629ba7ddc323064e3eda733c323064e3b6a386c57501a6399c13d870d02ce1b5c3d380f9058a166a733c2c1057e03e4733859a9f733b343b64fb7812209126e0c0f91b821db27dac1d3038a020c1c281649f6700dc7d8c0f91b82))) (q (ReplayFast.packedGroup 6 0xdba024c1d709ea13dc02087550bc210ec341850f0cea1834024827b164a0dc41708375821e28ea1b8c9b908160dd213dc1d709ea13dc02087550bc210ec341850f0cea183402484f101e209ec1b8837507e226e21bac9c70cd90dc60ea81c702be0b8416683751c622d7a13dc1d709ea13dc02087550bc2128c255859b0f561b5c572836f01aa02920ebc4f709ea1a0c21d850f0cea010430690510eaa0dbc1b880878bc2128c2558ab28083012427a84f7094612ac2788497092a0104572834f1bf623d41f183f70b02021c23183eb0072033c00d8359150e37f4398814316be2be45d1816703ad03be35e86d2814b00dc07c4041814a0f4c02484f509ee128c27881d5039e0a44146836f010e03bc01b80d500823ec20ebc27b13e901061a4868703ae050c564837500822d7c5de81ff044a016475a825b004e281c0488db6814b118c02483b10149152e39a87970a950ec625184ab01aa00e454383590e621d5c21f8346814b0a44592404989ee13d455d8ae514fa143c56c836f164a003450380490e0e17a434186750c2a128c2558ed108c60ec40528ae70eaa2b843d387ad0eae1bec102800507b611741e0866c95cf07540e3840f20a226e47d68a3a95772b641b78b2509ee13d453e80490e0e17a425184ab11ea40d455d875495b313dc27a8a7d00921c1c2f486830a1e19d430a81d5092e071c24a80f1028a058441c8ad901aa034c5728dfb17460db45ac4ad983aa071c02480f102c213d427b870714fa0514341850f0cea18542f489b909462a1c1b8c35d08c5012627b84f514fa01248138ad915920dc457280d51f960dba572c49716c60db45ec4ae3851e2c921b8c37116492b661b8808715b2128c1c384631d9a2b64251820506dd2b8625184ab1f412b6601c838708c501261b88087009200dc1b7404980920dba360c37f08c501261b8808709ee13d453e84a309e2125c10286f90d822b641b6837d15de05040244ad989ee13d453e84a3040a1be439c8371010e2e8c0698ad91f962b2256cc4a3070e0d6423140499bfa01240394ac9892e2be41b68aee86e313dc27a850f01e20dbc0068a07159200ec016846306e20e1c57c4ac98946081437c873915920ee42314ac989460d6255dc463156700ec7384a7d892e2ec41b68b5a940f125c58249f5844a38c21b7c49706dd2556048824891eb0fec1f2478f892a024c1d2478d96622c44593474b876a2c3a2eec5dd140d14ce00683bf1615003600683ab0a651b161f983e28bcf0d7420945338bce14cc006903104b22ce235acf0f1c31179e2998b5087ab0f5435a45dd88f22b62299c00d206209445b6400d801a2cf41dd825f1731144e1da8bd289530c742df878288bf27f40518958884f14ec125439787ea0f921b7c4f709ea0d9e59b836d168d062e0f7869f0666377c730400d801a2c92043c49709ee13d458f836d165d00362138b91001a021c1bf86750d0618341ae867d0cea1254564847715a20edc32a40879722109c0068087206a0dfc1ae8497092a062c47a8bf883172e5433e8675092a17845f5845d076e195481f8bf6818b03142f185e1176903165fc85e9176d021e5ca8be9018a021c2f185e117662f940ab84051c65031633a868306fe1832043c08706fe2f92043d03517c6125c1b78bd7083a0d74561400d9722109c5ca839720922dfc1a084d7006a00340438be317d215cc1ac8731014a1bcc0fc8b48814b125c27b84f516c20db45eb4087972a135c8249056801b0e5c0069049171100362568b91084e0e5c5bf8035172a135c1ac87310e761aac3ab86c50bce2b8c5f4878f15f600341ed800b0012035c06c80870aba029406280c31fbd031679383ce814b00d40c580c50149021e1b3874a801b2b8c01a84d706b21ccc35787310dfa1aac25484970c46117c006836717ae0db45b0804d200208247c985151fbe144c2df855b0242177406180c51bdd0036311803509ae0d6439887570d561cec25783410f1a0f5c00680b5010e14ca3c6c78d0e970ddc5eb400d892e0f5c3a5800d17ae01341b68b608a67027c299478f871a0e5a299c55d078e1514299478d895a12a4805474b87ae0d8c35445e7884e2dfc01a8b9509ae0d642f38b530e761bec01a876c8bcf2dfc01a8b951d9e179a39fc73b0df61db235bcecb0195179e5c88b7f095a00d45ca84d706b21cc43ab8e71172a178c82c8b3f05162d02231c49709ee13d45ae836d17910e5e5c88427172a19d4341860d0bce2f2c5ea8bcf0bc21adc2318b5d072e2d745e781d5092e1a0c24a8ac915a6244c208843f1bf627145d082bb02a629f41508bae872f13dc0fd85e109aa0d1422e8bcd07ca1d441cb85710e7d118e5ea8bcf0bc213541a28497092a0db45e484f508c611745e6834f1bf60f943a88ba1072e15c40fe873f8de639fa231c1d5092e1a0c24a8ac915a6244c208843f1bf61d444e284bf02a6020c15b8e3088c3118c2308dee8d6f2e5434186750c1a125c57b80290d6e2d741b683928d6f2f3c5ea85e109aa13dc02685150f221e3c360878900e6414435b84108bcf1a0c21386750c1a2e445ca84d7006a0d6439d86fb0bce1cfc2f0876d16991cfe3c6873e8e0f125c5b2836d17b5179e5ca85e709ee13d43aa45e7972a2fe401a84d706b21cc439e8be90e961ccc357873b0d861aac1a086830cea) (q (ReplayFast.packedGroup 6 0x80c79f4f1981063c627d6c10f02bd3e8e08782e102c53e86080815c8cc30b343304ee383da128275ac1210b7e1ea20bfc17f049139460f48eb51ca2110c34b8ee29f3306fc19d4f838b66184278cc2e1021e3c627a9c67b0ce63d4a7b6c35d08313dae29a85509ec305dc13f82fe9e8f12340d94f4383fe080c15a4f399f3e187c18787bf0c8d3cde27e85249cab0bd4187816b1ca93c9e14382fe9e4316447b54f11841a0b5c6de4f0f80860462786c20d05ae08d2783c3bb0cb13c061a7834b08611df6101834f0b1a133a168c2d11e4208343be4ee785b60cf2771ce1901d63c345e14ed785b60cda767c283056d3b361608bc28cc30a0c76145f5888e3b322f8c5f50cc217c2766c3df1b8d24c60f189309d97121c2384e71886e39c4218449b83d2048424d47c78c3a05b432387c703313b1e103822e8f3f0c4c162879e9d833c1c3244bdb858a2f6a3d4c7a90bdd3ad62218e7d8d2e128224dce7d09353a9e13f8dca9d4b04dc15d4e9d83ba1a3423e84430c973c1c3254bdd97ba3b5272cc06904612fe672c849e948310fc52047438e862fe273fcaff05d929fe16282bf14fd39e623e831517b139c609883e89c770834165822e9c6709fc7144afb84fe38a40e482ba8d5b048457d407180e21af43564de18d3e378458f4e2b8d2e3862217c5bd085d38660f486ee9bfb1a6c2504dfb8242052a377c2a708861bba6f7c43f1581370e06f81389b8316fc16185f28d9f1b3c0a5417b830605ec1f44dbd826e0ae25fcc4fb201906de0848f1a833f078418a879e833b06740db819e95ab272421f8ad497eb289c1608a1497db260451382bf14292fa6243865497c72f8c566406580ca087a03acdf900e92f9e221892897bb02f45ee4be3888626da5f0c48107ba10425efc05900ae0aea05cc69703d2110c250400f801e02e23a1c6ff0e8637525ebc1ef17ad2f6e0f38bda97bb02441374bdb88862f5a5ecce611bbe2c7a5ebc69f1dd22c7a5ccc03509ee2e625e8c01f01552f2e82584a0978716fc2f94bbd851606aa5dbcdf90f152ed672884a0976705dc17f4bb194920c4c5134ba994560c5c4e94b9f867606fc17f4b9989ae3c425c0c4411b792db60f48f4296d311dc7b64b67806e3702381c55b0e052d9626b8fd696c3078c7c147bd83d63b0210dc21b0f792b8e27e8ae2905f078c4174ac983da2b2208fc43d023d2d7e01b820496b7135c73c4b55a03e406a22ac4551f452d4618f8fcc969f0c5c7634b4983da3a7259cc3111d490bd618782f4966312247b04b2f83c23b9a593c1e31dc51ec631a87b0963f1a7c1964b1987f638ea589c4d70f152c2e26f8358960b3b541224aff8baa3cda57ec4fd09fe1a2a57dc5bf05492bbe24f8f3907a12b9e0e481c103592b8e29a84e5099d04d63448681092e04d421b805f80be076210ec2cf05c60872570c4f704112b6614581ae905f11e424e482d905a20bc26741f9887a07e2484c43f12112b260578abb9e963a0a559c1e30d3e3c023dac69f0f6929f62a4868f0ad5281e058855907a1160e2c185b893eb024412549c78d421832174c6a505d119a6316827f05fe0724159452788a2128e2d986128763156480b43a785ca05821b8c1e303310d0e0f68f8683f31a5c7b5411f8d2e07a408f842c83af0ec40fc903d0686075c58b8beb076a143c1ae800d17ea40e41d38be483af07e481e837103ae0ed45f641d786e20d0c0fc850f03ae03c400683b51631075e0eb81f9083a0ed459281f906860dc424b81c7039e2c640d68527031a2f0a1b8c1d7068607e428784a3083a11d424b81c7039e19a429381ad01e2103c006837108ba0e9c589466986ba11e41b8452786ba27da251c475068607e481e83b1038e073c2878b15001a03c40d6838301e207540e3815f15fa050c1ae902486e3125c24a841d157d0d0e1dc81f98762075c1a180410a1e2dfc26b84a3001a2c9429988f50cd20dc458b8b4d17ee2fac5d381f9007615ec71585270a521e3c5f243718cd2143c2518b2511ea00345bf84d703ae0dc45868b15160615ec06d841d00763fa21b8c6690a1e128c59288f503ae14cc5bf84d700820eb47688343167e2d2c5a88b4903fa10742bd80db0a520dc23cbc757068d19b620e8faa8cd32b8c251c4a30cda2dfc26b83b10cd239b45d346698cda2dfc1d884d7204e39d45f544f181aa034c5d244ab88ce19a435c44a38cda2dfc0eb84d700720d6439886ab0082128c1b48009150d128e25186c509e1128e33684a316fe135c25580830f2e410c383479796fe00e41d884d706b21ccc35780f10826010424b8e190d0f10f451a44ab8cda0ec40eb80f1092e1a1c3838413095626ca383c497092a1b062c083ea8d0f19b45bf84d7208519b65bf83b109ae00e41ac87330d5e2e3402084431c3113c60eb84ab883a2e22251c3b103ae0d841b34463806e370c10243b187620dfc5bf43f7871a2bda1f1cb4f03222d0a1d8c1d709ae0ec4592803906b21cec37d820516790ec626b8ed1080e0ec4017838d15d90ec626b804106b21cec39986c30d5e14542ec8e33071a04ec7ed8aec86e33e641a3436f892e18240ad845886db00ac7ea43678a1e0e4a13dc49706cd075e24b8b8106da2d5a043c0d51fcd01261ae8414808313d427b80410e0e1b042518ed106dd010627a84f700821d540248463010e) (ReplayFast.packedGroup 6 0xbfa7cec0b11f393c8e0588f23140d40863529020a1c325ec49389b721c2259c5a78f111375403634b900c9e4f18c479350e7a10e37da872c2c90669438e16d8334a1c307cc8704e8f9d1e3a0a382c5490c3e08ec32287051c0d438619a82db12f5437e248865c85ab0b542e58614a1bb156c86dc69b202a425228fc69b1dde4252283c6810a0e0ae228cc5190a3e133a6e1cdc303b143667fc8b19052933b626b8ceca1af12f425a8524a1ab130c25d852484ef080413b50d38b960ada868cef90355433e0418162a19b08b41c7822ea16b110c34b909ca13716bc85a418f831e30cc0c88c58873b0e747fa40fd8d26152484d80fc8c971a4432550cb8b5a271a864c57307b5431e23e81e31c6d431684a8ddf206d430e0e0833ca18317242184565864e159434550bf8b0238420c0c487074505f60c0817c812700f40494ff383e2057a31bc119216611c20c1c1830c6e0bfa2f6cff30bd942f615e833ca17712ec26685b8a173139c2dc50b3869a13ac859457f8afe16042be81d3086905f60be8026a16f0b940b150b58d420b943084edf87423b7a762c1831d8918be243846a823318bc31984ce804b005401281189fcf00447f345cd89fe173426750b38a72133a7e9c6fb1fa542c60d48f1a8127024c01350af8d460cda7eec529073d3d0627b804d0e623f7437e8f40a15b11f418a8b489bc307bc6f04d999b32088a855c5d1086d429e85382708b1316242c2868aa153173434585890871429e05e824aa14b140c110457f8afe15f434550a383be0c5c051819aa14307ac1898da89e53077c794509f820604447324ee983d60c146d443338d3e07bc7748332a13b1cac3bd8ee28b8b171c2e284cea137199c32250998a460b8c11b50978d4a0b7c70b456b8ab215aa750c1eb1d42032a217c123088210ba849c5172125425634d8ee2a127147431446558d421952848c6951dc61ddc3bc87b30f3217ac335856c8e6b0b146ee447f8b9210da1adc35b0e6a11fa284c5090d15423e70781aca11b162c0138e6500b209d213bc1ff04ed422e1a68349078d3b9677282ba8d8310643608412a11307ac6d44fed89d63fb42a84eaf9d5e0332843c4b3097a1542842c5370aa1408616f83369d6f0b9475b4ebd81e23972196c1d7172903f634e8ebd065903de07e800501ed274634d902083270c244e8418f831e064c643507d869641f2841c9d314560c3c50d4d0584a234126e6c4db1b990fd60d483f49e231a8c76b4ecf8b9e3b3a6dec5cb1e211ab616186ac961700bc58546618b9e19825d9c631176514362ea8dbc80cb14340324b318c662cc2378c1fd0de11d7606a875c9f1f10f47c7411d82420472636d04b18d942060878418a0fb14142674f779eee34726d3c6970939369668d8b071961355683085e50bd23552484cda5121220da6d2c443087a20b26cbcda520fa369c1288c64989b365c6d18c3d04a631326d1c25f1b45053e0a781d88edf27b423c8aa28a0f016428347358ede1cd261ccc3904aa328a6f7cdef136d3a4634d8e910ad529065068307139d25f65208983087a25f2520c4431481418e8319036a0ff09fc72b4e9983de3a6283ecda504a6369a751cea320c73a548314c4784b6093c6234c01849e3002608c255182133b626f8cec90df205421f886ea0f70a74154829aa0f3006c11045078a0e087a83bc02f1b9d26fe1f789be942f285c27084e31a7541d668082531a950fd602183f5137d41ce0a18c8ca0e315cc2ce439d8e8e0e7260dcc291826094c60d4bf597ea291a837c5af138d09b6136901a99ff14a467f478b824e059203ac78b005e01d2836c0391b9d33c6027804d19e13fe62c68ff88e7f00bc39f8b12a0d3341c834506b998234141298d5299fb33ec1298cb4996f32dc1298cfc9a0f3654683824f198541a667c8d2f04a632ca7e5caa7088626822f8c6990be20cca760cfcb1d81352669e8d491a662d9465e506782da11e41b850658b6e104281bc69d06653f2e81b82c51f95418e34e856a9d1f3a3c2b450619a3235242f18d4ca0bf1a6c749505d858a0b0440e505b83de415e34f84a11bbe3a7a82ac5af0c1d2b0e561843f1371414e2d78610a0a33a54751500b8886402a0bfce5702fe38a2825c34b06920e4a760cec110712ed634b843d176a07e22f8cff30be1082e0b68b6c80a7014c1054bc38a1e2f0a824c1150365410e08a8f468f9f1a3422187cea07f07bc250503d8f2a190a5e5c6970b7a10f45e54ff981da0fa24a8c1091c59252e084829c928f09fc7fc82fe9247252c49182c50586251a4a5c95112560afc4a545678a6a159a534c43f14d140e60718410a06f3f2c160881e9d83238415f88b2977b11f47604ad582ee2ef417f4225856e089415d4a7f8d320cba4dfc0e30231269656a8443087a26fa4cac99505822692537ca7f14dd40d60f781e303d2258a815c4dd1fbd4096047808d03b1407e02280aaa03714f41244fa1824e3e840135017889e37a2809c1f102120b8471e81af00fa01dc0b98175004e080c149500d887a04947ea500b887a26ca800c27f1c523fe60e482b69fd30d3c1a484109fcf007c08c4fd783960c0a76fc48108d536ae76f8dab0c913f5623c816d1b8911be1a7846f1229394616d8e509f9b10f44c94bb3850e2eca7e5c827058622927d8c7ed05861f7279fc20103fe)))) (q (q (ReplayFast.packedGroup 6 0x156424d87e505a243bc3f6449b869e0d34762880505de11d430e86230c422044351849b1c660b24378c1bf0679126e3f6869b03c6127c3bb87b30e260cfc77087dd1f62110c24d8e191b821ab407984f70a221bc2872c7f908ea0d341a790e50fda0c7484b880d0d2e16fc404855922421dcc3c18619200e201430e84911021448634b80b909321f7421e806d100143960f990e493931f84710880484e301ac13889c8a23f1a5c34d89189b6736cc77e44498892134a88ec11508253df60f98f7c9b5b07cc19c4271a1c607cc00e84c104e24394110427183e60cd40118dad039607cc2638e6b15b219cc6cd824b04e1438e0f990e2939301ac01180170156272288dc5b70cb944661a4834f0b661042804c6a51dad3cee87e88129ca30b0c7284c0790863dc442949c99392422c25c84c70aa1300623c891497ff301c6008bfe9dab10fc40949c99e761a8c19d81c31daa272432c4ed58046131c33d862d049636da4e4d0af13920a3474949c98d460cec0e190af003a008c26089c91da93fa61a6834f20113e662ac905e9e770d241a683c70972131c78885509d271a8c7cc8e28914b19bc19d486988fa11dc42a47d588fa2142377c12d0865134e2e48f00889f0d2c1a785bf0b7a22947b888d68837045420b43d59c4223621b3c27f05290d0e1308efc80d7237446887f504c60d0c034886900d6148c825845111a501ae34d81ed0ab202c41a4834b11c201ac03688d7087a12843bc86c90f3215b488c8f9a80db0d2c1a7812d089e10ca035c8e10d3607b42ac80b106920d2c1a6834f104e02e4221806b00da1dcc3bc8e931e761d3c36487990a8a14a45038efd0ada027c04484f509a63e6c1e3836708363dc43a186ef11490d9e41388e10faa0cfc46b8459023e120446c83d707a90d0e46e869b11a223743fa83670686238a1b3c7f511ba21a41b388d1016207b406586c90ef24254741843b08ea234c0418fe9104e16b405c88e086cf23442ac80b106920d2c0f680cb0d921b2c3bc87a3212a15b421d8366a233114c4694f5d8b5a3fa2317c34d069e18ac3174d0d9172187476288d8868702c40f680cb0d921de47418343164e11d446c8e21109533a60e481c1035d197e686865f19d13436127825d1a1938860bc846c8ddb21440c5c6ed0366062c0bc88f902ee22fc18d81690ffa07b46af8f5d11a63a044808477021220ac47e90d31c423a0a88bc55911c93d760c587fd1abe1bb40d9817702d21a7c0f688bf06363ba439581bd21a6042441546ed831605dc45f86ed11a61ff434f809f1abe0c1475f46ed83161ff46af8177117e0c6c0bc88f902d223f434d81ed013e0d3c1df86ed0192434c36490e10ef20ba47c384a111fe240421d843d1dee38444794d5f816223925b4ce290c5a0a3c32c418b97b220ac0f48b691ac23d7445f8e291abe234c0c588fd218a1ff26afc6a303e6357a7aecb69222e234c7ae886ca22f2f644158d610d3e1ff484e8ee89ac3110c21f8d6111fe172447950d386960d3c09081232229358621d843f1e0223ca5b4c46d11f2240423b8b69117e358447f909711a60c247afcb490ff9358623688f9120211dc5ec882b03d2110c6d387750f2a2da445f846d11f224041868f5f11f92da623688f9120211dc5ec882b03d22da4469909711fe110c6d387770e2635846cd8e6a9ac309e413f86ad114d357e56c8e1696d324045ec8b6910552f660f88109035d2da623688f908ee062c1898de08317062c26382bd058a0afc47f88a710da172c13f82b505f608344aa418b88da23e46cf81b3036203c408481db03e620ac46987fd16d222fc5ec890108ee062c15e82c5057e23fc453827f21a5062e1a5834f208a23cc219843b03152f66415834b069e38cc714862d114e0a3c15f86590ce21a8421c88fd11fe402c8624b698362076c23688f906920d3488b8bd912020f1c2a28b6897b3445c0d881f311a61a7c3fe81b3021220ac6cf846d11f20d2c1a78bd91dd21cac3bd8bdb11fe1a8432c8679087223cc21f8ee297b30d341a785af052223fc22182c517b2358422e8d5ea22f06c40f9830511a544564538f7111e51f3e0f981ae8e2f07a43e787170d59444e0f88f62a2230b3c75350ff8916105a7f0c4eb22113ace2d8861287d316241f443a588fa078c759409981320e9229bc34b06d63f8487f45358a6a14dc345510f88860484161814ca1f343e419d510d83820744775833aa217287c1848a4aa2133854267853b1b6d441e3508614a20b25ec2218a3a89df16c427743e187c2104a098c13121fd440e34086730c2916862d085ab099d0b5635282d4a2032774221895ea0071a8c80150ff8b9210d287ec2dd1f2d43ce29d90f2a1f7137c73645f586960dac2fa84cea1f3070c13a45838b060a4a87bc443130143d62ba827c934343844d050f3884e091c04a82749cef00e473b50f183c611e424f4e7d83da39f2877c31d0b7e1e12705ce0b01ed3a963d78cc304b631922eac5d51d491ad635a8b12a1db051c7ed4fc5809a3f1206ec0dd0dd5433e22b90ce9d6f172c75b4eaf83d60c440518eae9e0705ac187819a9de7078c23c8e011e06119a5b0c4971de5272616482208c93161c14441b98e3611f40b58edd061e192412c8b60819b29bc4e440c7818e06e406646e9863a048437450eb838a074c0af50e98392) (q (ReplayFast.packedGroup 6 0xeec6c442d183c611d420e841f07b62eec06a80d90332324c370840d0f0636043488596837b0d241a5834f1af610746bc405180a2046c473811b00a206f423a843b087e23bc1688b490ff10b461a4834f05a216b420a810f1051119e1a5834f18e2107463944218ee643c20dec06b11ce10fc47782e9105101460b6811b08ea132c25c84c70982122c0f18711002e01ac0de890b121a224c174861d0d223e1c18f8561017620b43b9877f15de1da435c87830dd2119c02884f90aee170c3a08368837b10fc0f1816d0e2a02c40de82e91076206c348856109562bba0dec1e302da226c48c911f123a0c7c2b0861d037a10847794715901a0ba43ee471188761c44486849f862a1a7c0f1816d17f2127c078877513de1e542c887588e2310fc1688f048dd71ae479644ab89563cb2168c315123a20ec2d9810f05ca0a720dec1bd0dd61e143b582d0854b0d2c1a6834f1afe10746c1411b88760d2c1a6834f1ee23c0421984d30dde16ec3388679023607240e084730e42207c15287150e221c8c4408839122623bc44b885b03ba05b45a8889b002e067c48e887b891621ea44bc43b09a61bbc41c8889891a3582440c34b069e3dc421d84d30dde3c04338843303821c84221882b11021234409488188761bbc221834b069e10cc1a68f011052072433c8473106216ec08d881f054a1c44391871503c605b45a8881b002e0c4453f481f88760d2c1a786ef09a63dc440f844311651c8615e872090f710ec377874690c7122c486484b869a0d3c72e884b11823b14481484b83c205b40cc47598c3a1a4c32344ab8ed2107421184aa8ddf0d2c1a786ee8e8f3584415470f8e1e096c1278c528e1f310c12a8caa84fb09f465e457ba0ea32f213ecd0104a2317a06dc5eb0046131c1a6834f0e8e338c6728ce701b615ec22e83db0ebe1d64387874904fa3f0c177824b19551d1e6a38747069e35143fac03b09c61fd241ec349007200dc66a482786920d341a78413193a327c650845d0d8d1fd674590588fe3172c15a470d802e2242018c0310e191ace35983528f9b043c20a47af9cde166a3cecdb321291d1e1a68d408e430cf476046c791f23fa471087d5120117ae1a48d328a63005c124444984fe0ad4159867921d110ae2ac88ee84d30d2c1a483930892148c287834f223e10ac40489191dc607b43bb87b304d23b344578f71120e2f2c16288351f4623f2134c34b06920e4c4048523223e23b477187790d921dcc3a78df1002e225c7788349069e30946998d451dfa09a4017853104b2352c1dd8d4715d61d1c1aa442b86960d241c984490a46447c28785eb0d8e005c3f4842b11151b1e1a584491a7a309402783491a660e4c291911f0a1e1c8436387f9205615640f7905e8e4323bc2ac8e988d8f0d2c69e8c25009e0d2469983930a1e07ac01790c521220b1426f8623976e01ca2f5c34b089234f4612804f069234cc1c98523223e143c2ad856d0f3a1ecc363880d1fbe188c26f85ea8d8f143c86e46238b7616f4780880088930d2c1a483930a1e1f9443b844910d5126e33c866f0c2111963509052889f213459788f088931a6c215d0950ab24052212c45d1f85014e27d805287ab22d47b8890c84e311d423e84771391088618e831f110101ae03588e304e23fa446c8221013e005c46e88890fea02bc01184c703da2b2406484790d8e212c6f88e07049208ec1ea422184e208821eace1f117108863fa81ed002e222446e855b00d6238c1a4834f2116151482f843b0442234c20885ad11c109c603588e30916234a035c27100d6212c23a847707a909c6469806b1096123413885450d22005c444908b013e1fd405781ed1e96127a168c41f08cd09c646e82d108ea09c2168c06b1096388446c847704e3005c444855b09361fd2035c27100d62384346844f002e222418f834d069e078c23e8221093a1dcc3bd87851f3e3432138c01704e22222110c43d0886235c036882680d7088400b8889063e1a440f1847d11a6112446b806b11b205b430e82d10e4223442b08785083e10946df846685a305b422488d703c6005c444831f093a3f543b9876908ce10ac3c182718ab62372110c017111202bc3fa406b91a6112446b847d0d22005c444831f06920d341a78ec5090222e4236816b037e072446880bb0b661154208882708761f3200ec8691802217200bc06b04e2005c1688623003a20f416d8e5110b606e63528336803b06e423a90970242079418e829f003a13041a5834d069e386c735911f05b619c433786730442401c8868275087202b424f87730e9e1ae443b886b10e221cc43d8eab08ca047a311cf3b0c46386c16d881685a3005c03587af05a20b2470d883c8f5f210c70d82db10c5188e16e8e1a855f0abc110449b83da3a4200bc06b04e2126c00b46218a46412a0efc43f1cf5005e0dc80a3030a008c00b80ab03be11d425c84c70aa21884632854911e202c455d4621814623b47a7891a893701ac13881b9030a008c00b80ab08ea42bc78886a303be007426082c90676126c11081c30f5e09d42a98e9110ed126e6f68876837320240dc90211019121e3f68f71100106e624d87f106361a6c23a90e50fc2078c3fc849f0eea1e54371877b0ee615643f282d10fda06e42df88110f0a121c312880489371a6c23a90e50fc2078c3fc849f0ef6) (ReplayFast.packedGroup 6 0x151476281e910aa127430e818c80070d241a6834f0216186430e861b08d6244c42a88311d3a03cc6be8d851b0e000c1ed425780a20d341a781ef0626398471b87750efe186430e87950e5a11ac12b88308477014423a83ff0476014401184c7002e092413883c504f909c6028857a823702242c8848d023508ee1898e44823703c4710811b08ee244c418823b06262f6a11dce2108ee1a4400b806b112a1f3c0bb88c304e20c343828910823703c43488051023612740f681e90fb9046e71086910eea1dfc3ca872d047607a412b806b0f9e05dc08d85490196191c18688c684af0c4c3cf8759122508ee71088310c3a191c1868313104601ac0bb87ce81130374044811504ae388434885910046131c64d8477122620c40f48371058a005c03588950f9e05dc461823b049231fa1b8c05106960d3c5c08eb5054b240c7b888aa84af3884348859100a2008c263830d0626005c03582490f9e05dc46188230c3a11dc0f48c83093a095c0c6d03d0ee903760288023098e0ffc2068c7d19320c4c127801704923202044c089080e0372085c051218e38dc0f4881281bb1a441a5834d069e037464a8c931652325c64d847d10d2204c236846b03d205a40e486790c3210e44298429109903762c880dd003a323206ec69100a20d2c1a6834f1d8a11b423581bf039219e4337843901ba0c3c184881310b6214c035812303d216f419e82bd0f51037634880511196208c42388c10b7a048c0f483150f5242f403540db862e0c34423408980a20d341a780db104e0a3c6ad8d5908fa21a41868ec5108d01461a4834b069a0d3c21d805101123dc4780843309a61bbc3388679038211ac3a38411082603742db8291003a042c3908d65067a0c4c035410b8876022437784d31076110c48e40dd869e10ec028834901121bbc88e874681130e6c152805108760d241a7843d0112062c47f408982160a9421d8089031a2142044c2a500a2037404482e900d60c1c1b886a1073e22fc2d7862d0cb10dc6152843b031a240206ec0dd00a20d3c1a4843b083e10442c8841301e210ac23c816d06e21b8c3ba842303c6380448d442b88f2078c34887c6883f0a9421d841e88470a9421d839f083f0c74436439f80a210ec7ae40dd87360a94028843b031a1b1c06e439b854a014421d8349069e23cc0c5c10f0825042e15280510216062a1b1c5591d45042e028843b06920d3c0858412854b014421d82a5073644641b1439b80a210ec15284cb0972131c260882d088644644854363887a10fc41c4051877a0142152c2a511e50c760418620830f0bac867411b8c86032e30f861d1185022618a82e900d5014618e81870236014413c847508760d241a5839300d202240f68e830ef21dfc364872d019602c40578d5f1116122c246844f002d0c7608d805104f210f421f88fd123220d4245848d0902398c48d8859122222bc0b6831d024a078c593880911da3a1c3b941bd8d3a15b20c3c50f0236014413c847501120ec40c3884d091a23920c3c47513a2061c472848111d1061e2ad84750876445c24588f11116127c00b4089887e10f43ee880d0ffa398c245848d09021fb440887e1100a0c742e0861d0ff21a6c2ac8088823710ec08d84d30dde061c0de84431026123441541bd9072222442d4187869610ec780834d069e10cc0e4867908e6207c18e85bb0dde134c43d8187223e110c489891d123210ac30e808981121e120c3c839106220a441d86970c3a43c441a8f730ee5046e479818700d6046c485805104f2132c25c84c70982110c416810f05ba0a4a0c3c11b1216123442984750876132c25c84c70982122c4868315088620b424081871205046e246885300a211d421d811b00d6218c13c831506920d3c2d98415052a03c415e884b1dfe067a08dc6a509162434348811b037e0b7c19e411b891a214c194848b121a005c449805104f211d401184c704920c5c17d8c4d1b562302028c11b00a206f4429848d11e50b46246848b10b906f602881bd05a210ec1b1818d087a216a1b1c051091a06f2168c48d1da906f623a82d1120206f406ec43d01b90b462488850837b0a940de843d11fd0a9621f882a837b04ec42881f110560ba40358309117e0424739418d86920d3c2d987cc80a3014421e8051023611d421d84cb0972131c2608443105a23cc2458481121a240c0c3831521fa01aa0c3c69706920d3c3e6890d0c3a164432387c501131dec878405188ea014404480dd91fe358441582e91ebe01aa044c8ff1ac220ac174831100d5014608d847508760d341a780510112240c0f18ec509062304486861f05ea1a441878e550e3603c43df89ef0b22191a044c0510112119c01184c7069e037420e8c410622093c00b824918a1037601184c7069630fc12783110a62313a044c1bd0112096c1a5834d069e336c20e8ce0811306341a580dd083a0224206825b18f1022620e83490696022412d8cd0811302241a5803506aa1cc439e839f095a373c12d8cde81bb0d2c1a782a5081a037412d8cdc81bb06340c381e308460c5c1a4834f01ba096c66940dd81120cfc1a7803506aa1cc439b873d0f120e7c1cd84a5095a12bc1b183cb0b2e1aa45f880dc854b06341a7825b18f506f61a5834f054a02240de803506aa1cc439b873d0eae1e241cf8fdd094a12b4296852f05a2))) (q (ReplayFast.packedGroup 6 0x11e40b685b706920d3c3ee80a30186065a065c697105d01ae0598003016e01441a4834f024616dc035885503ba034436d877301b6105c07880cb0295036e02884751b4d034600180b7016601ac42a8761085a02dc31c805101a2032e16280cb10e5034634b81dd02463e2c5da8bcb01e6432426a87570f4e41c2061c0f121fd01ae059800303d21a5c2db812300a2036c07880b9023e3e2c3bb877301a20af416286dd0ec61da40b684790f76005c0358149085e1a8c19c8069037e09a4200865916d2186423480dd1faa10a406187f881bb0c6c18f888481b716dc1a4834f21fd03463bb87130ee61f8406880db0d7202c442640db82d205c44238e291c6609e4356884281a30c6418f80171081032e788806a816f120c7f440b3800602262478349069e16dc20d407199ee32c41298d1c809707b428f402399ee32c41288c568007000c78c802280531a4484e90a0804721f4001810f027601441a4834f0046114c209841501ba20f407b86d50e6e0d542f54023862e000c087845308fa078c0288023098e0d241a6834f082a164471b864b0c3a1514138824b1d8a21ca00ec44b0ddd000e025801d0052000c0388089002e01ac028847d0d22078c24e87730e36061419f80b312261f5c44a831f016e03c407a80d10196230c18782f51dba05ac08585750482047435c80af1009034606888ab0e2e09e414b82db10e50346164827f052d02de028847d0d22078c24e87750dc61ddc36e834b069e02d446180b70296411409082a4816f0af41618367115502d61878e5a8167014423e869103c612743ba86e306920d2c1a6834f1d8a120420b846d08d603c40b481bf039219e4337819908720c3c460833d057a4112044c05108fa1a440f1849d0eea1b8c1a4834d069e39e416289131d8a12044658ebd082d01c6028847d0d22078c24e877f0e5a01c4597806a80e30ca400b808901e227bc0b680b3016a01c405780b1111502d6164829c80e3078c028847d0d2212743bf86e9044201c2059c329002e1fa4028847d0d22078c24e877f063e095c6e286e902460d2c1a784868113014423e869103c612743ba86e3062e419a038cdc502460dc2025c051003a00a423e869103c612743ba86e3000601c4418804b0fb901c61a4834d069e3b142408823082e0c3c0b580f10331012e028847d0d22078c24e87750dc605b4851402980060d241a7802900e2204a014c00306920d3c014807110b500a601486dd0eee02e2014c01d00060d241a5834f00523dc4044807103d21a44028833f06920d3c3e9818d10a6048c0a6814b01e200ac20b8475093a1ddc3b987630f661d3c217842d009617bc2f984f5009e03542ca8dc90da21aac3ab86f30d521dc48648399016a15741e7408983d20af4162801700d6386c3f0884100a2147c42c402980520af41618ec11c36210a014c1e90d2201441a4834f0112105c23a849d0eee1ecc014910f091a210a044c05101e204540a58121108500a60f4869100a20cfc1a4834f0e2600a402580b3024216fc3568dc1054e052c2f781fd01a6135427b804d01e200ac6e484170da211d437e81670de6127457080890ee6157c7cf40b386920d3c4218071822a123420b404b8aee164c2f740298e261d8c028806904d207a42168029029604841b8402980a201a413481e90d220d241a780f10056105c23a849d0ee61dfc02580d101f61b440b38071005205c41b880898b7e1ab487a85ee80e30cfc1a6834f1d8a121442387d3108605bc82082a680971da423a802b00a20d341a78e8900523b142428847031a210c7cf85f30d5a1ba4153826509e6034c025820901f61b5c37f402980a201a413484471205007600e82d1069a0d3c014816d02d6245476288ce8053014441d81e9123a1a5c00e8475093a1dfc39687731076046c48e81e90052227c39a801680530c7c197401d9076046c48e869703d21f640018051067e0d241a5834f082e03c408a885d01721ddc3ba86dd0ec61b8c044801d032e036c0a58149058a0b0c0148017116a227c7b8831f121a3f5421680b3015e02dc1eb807082370d2c1a7812302420f5206dc08906960d341a7891508de11b423588cf039219e430c831b1cba10e400b890d11e2036c44f401d90ba022405c87770ec61dcc34b834b069a0d3c23c801d08de11b423588cf039219e430c831b0872243447885bd085e2db41e68782811305a40b6846d1229000e2c880031076247404480b90eee1ecc08d82bd058a386c03540898006247434b883b03d2164402884b90046131c42e808908ea0ffc24e87770f66046c16280170492154413840898d2e07a4028834b069e022400b889f063e08ec3db811b058622d47b8890d024602e43b9839b1faa02bc408439b863e24542368169065f204405786b884771dec05c411b8d2e01441a5834f0235022634b81e900a20d2c1a782c50112046e2f781f90b7e0f52044c0510f6e1ee43bd872d105e0cbc2378307119d000e044811b0476000a1b8c4471151095e05d87f8831b0d2c1a785bd0b7e301a06dc1230b7a036a001c59100061a44028834b069a0d3c23e88691026216c762846d08d607a44238169039219e430c831b0872213442981230b7a036c42080170f3e0b147fe40db8ac23fda001c69100a2008c263834d069e095c00b824900060c5c32f80db1026) (q (ReplayFast.packedGroup 6 0x2b42a982e7024a1fdc3f7830504b307bc12c880f0a923a8a12cc20304020c0c3f783190d363a7c39587230e521d4c3cc83cf0ada0e5412c8ecb1005096628786250f061fec2dd85db2196202a050c26504d10226194819b01123e743858305062609c42a28265119a124432e85b7117902262ac81ef0d3607fc10080a10112151c130825f04b23a7c651872b0e521b2c3a987991b5e281c2b68743087a10fc7124089813e0ca40cd820303fe08047519063052e0c14138808904aa096c23a82651b3a367c6548ee505422282173c1250d36066c2c586811e7e0b9c451831b0336162c3408f3f05df0bdc45142e785fa066a092c19b03fe0804403858b04de19cc0e181251dce236a092c19b05ce0bbc475832904ce049218dc1ff045a3dbc0418069104a03ac29188de85ef07fc15e82e105c6209417b88de85fb162c10081ff04de070c3398ee685ef110c07580b900d21ddc11887b31785049605881ed03fe08042c5826f0d02154c33d81cb03a23cfc4568125057a0afc11680831065049634f8319163e37845eb872b08ea10ec3a983d1079e0d841ca843708e2241448785c1024a1182173c20303fe08042c5826f0cf63f5c46242d18d26428215ac0b11d410a9623e8f04852f07bc7484277909e11e447b427184ca09c4424830b116d09c61828311108909a618288ba84cf236c18288c484cb080c10082fb05fa072c33d827684af07ac1b14241891a04547b6419b833608e6100820904430efc834420984023d5a0cdc209110e0c14189888303362272104c23910fe43f440c824111320b0c42f8209040612ec264820105b60a541498cc71a12088412985511ad1090642f823910fe0824101802103fe005435282e70fce385c41f80ab0146312463582a118d108e6164820303fe0ad415986712185082e34785490c89082610582091106080c14a829304422274187883f212e045485d42218b6e36b4770802484170b6c42f4209840608040fec2fb037e229417e419b8406080472b41998886052a0cbc6991d41063e33c86710de20bfa0a5c5bf02421b7438987b302961ab40c6c5ef01e23e020c5c503045238c20b7c00308a216b433c9093138d05a617f82fb0a7e25520a4c1ef0ab2005a08ec5f90c021a2a08dc4f709b21452085c4e309ae330207ac6810ce61832065c18f18c1030e4eb8a251cf228f2028c141028a309200bc69d1d2d000e061800308a21ff4061800308a203d400b810b00a2012c44840c38236014413480c31a3208ac065411b8006014413480c31a320b9471c410b90ee000c291810b00a2030c00185d906920d2c1718cc91ada35cc5b28d748217000c22888fc81eb030c028833281b70ef40d540c381ea000c06184570639030e06190990005030e03480c30fba07b40288829106a1a6c06d40f58006014407a845704d201a43f2887703da1a6c06d886a81eb030c40b40f3860a415a018c55b00610376350905481b702c435b40c3800604ec0618e390a460e34065c0030bb201441a4834b1a91030e15e800300a209a40618523046d030e001845110d902ce38c86f480db19ec32c4031840e09aa00ec5cb0571000e00e800310a20074059800309221bb200ec031000622fc1a7834d1d8a030c00e806d06321a5c001805111f2434c7ea8d5f0ff9030e1a7834d1d8a007434b806d0006014400b80c311f2434c4488fd50176239205ac3bb0cad01b6059806d0922061405a406d816618bc036801d0006014447c80cb10a101b6059862f003a000c3b98df101ba01b406188f90ffa21444158d5f201a229c43682cd0cd241fc103820d0472099c448406d800601b406d40dd8062000c45f40db800620aa036c06d11e502de01786228167000c472800300a20074480834f069a00c445f8ec511f211dc05b868d0ee6187405980c30f06156447e40c386320c7c38640b78d2e1262035c6790cb100c6035803100062142035c06b006202d600186ec80d711d400e806b0d1a187c18d800300a2122406180b3114e239405b872b0f0a15844488017061202d2061c01d00d61a3430f831b0006014405988f902e2239405b871d0e561e142b08891002e0c2458f82f7057a21b411c8f14816f1dec24c406b80d6000c48040b585822c7a018c00300d624040c280030faa078c00188e50166007434680b71122005c0188559000623f2018c30f0d1a187c0b5831b0f0e3ce4373872d0e3e16540cd80b5033e00c417a40b78c3e0c6c02885610f0a1dec24e406b8c5e01aa059c01d00060d2c1a780b28113311c61c406b800623f400188f9223e01ac04440b38b7a16fc88a408980061ff2035c625063600740018051212a1dcc04485bd00d5022602890950ee60074001834b069e23cc7b888a70b7e01ae88b8782803b23fc001c01d0006005c44d880d00a2012c48c400380d60074477801d101a02c418c8329003a02cc41c8003016e244c028834b069e1a7c5eb8ec11ee20224485820b10b501ae00e80030622022442d401d80a201ac061801d08a609a4041887081a31d5c7d540c38186000c223848b069e000c1a49064818701ac00184cb0972131c260882d120e07a434b80b90ef21b243cc8349069a122c40088e7016203242bc856a80d701ac059c45300060d241a7848b031501ae00180b300d6014405b88311026032c3ba86e303c6) (ReplayFast.packedGroup 6 0x121a24ccb95065a3d0458944878192121c819448f819211d433e8675090e196481944878192125423e900e890b02c42ac85491bc5120e01b8eec88db01e401343e58c22018a091cba5083a2e8a064c1cf08ea071c0d881af09062d541f2848508ee256c55c80b103da073c0e381b1013e19d45ec8df50246385c55481970ef21b240644123839e2f644dd81231bea071c0d780f10cfa0af456c846d05fe199454881710d9d121633e8675039e12545658313061a2a8c2428a8c87cb0f9424a8bc1075a0efc5df8bc508ba2b2c2a48ac6890b385c14582fe890711d40e381cf036219f433a83bf0cb512065888b8888e704543e7446f969a2f3c5d38beb0fea2f92236c1231f1911a60f78ea288cf06445e044618ae615d45e6844fa04e2e8221cc48b0b5a3922217c99912c20c244b1418f8592063c4a382b70cde430a216c54d0a9e0c0a0a7c0110032025c0428159029d10ae2d885a3047910a64c5844314c9108e21189af087a26b2211c43f2099107e245806287b717841a987370e661e24357874c87af028c7a643d58c562fa2064c1ed01910f4634d856c879f1b8c85143cd824e057a1d9c4e50aa1018e8058ac280bf018c02f439f8a3a145c11e439d81463afa0d6c31d0359026e04d8541049102867b0827f025e02820d5c1f11c8606aa1cdc28f056d0e661888f048003000400480f886e3130c281850100ce009a1b3c5050a110d8e04190988007000c884434f80063f821a6c0030b410d2e0018f328693000c28c433f800618da049c0030125046600181188673000c2e6417d800605f2197c00321a10c7e001908c863b000c77c431b8006424a181c0030b890bf6001909e85ef000c76442f380061e2a177c0031f410b9e00190128547000c571427180063de2135c0031c29099e0018e0284cb000c3e04263800637fa12cc0030c5104be001812e824f000c093423f800636c2013c003004d08f600184ce83bf048c34f81de8413080c0ff82cf0fe104960f18124837b156c0de41e7806a0d520cdc4970afd06660f790c4832f1a7c81f414d89c633b20a5c4d916bd0226001826301123992092c691177902b615e8d54814319e415d40158142005404482011de9028600a8203040202b472b80890fde231405088b7196641a41048cf903d615141e183b3047e08f41b18d21073a3492010cc4b049e30ea00ac015015a3a0401040a1815a3a0400a40218142236c01088668143080c10080ad1cae02841338265060a2322050c14d087602841018201015a395c12c8699040607fc1388199024a1f6c0f382c5206e1c9c3d9814b0fd6175416587ff1e420a52092c125057a3dba092c089015e07fc72c819680430994138819b040608040568e57116e1fcc41288df004208e409288a284cb02b410185af05c60a5211cc44301720b0c0a58776824b0224057855b063e080c0ff85d504d2099446a909511be2db42de81250ee5053611c80a1029a00844338f6f05960bba0a6c0ad0406080472b81ff04ce3dbc1188271057a0b8c1658069033640dc393872b0dba1b2c135814d05460224221872f0fb50a8e044872f1015053610181ff040234046898cf305e20a8c0a6882084d7207445887eb08864312133c203040202b472b82588473236c43a8199815a080c0cc82950b6e23ea0ccc271106607bc34f82bd05c60b2c6ee8917115a066439340a1802a080c056850f014216bc14d8295022a042415e82e3033623ec43382e70111028628780150112080c86a82710336028414d8295022a0af413582e7040608040568e5704cd028686a8271015a143c2db826b015a16dc2c890d504e2066c287823921aa09c42878269014109c600a8203021209c2050c08903362f8c05082e78ab6005a11cc089047217c416287db21ba20ca135c0890fe6236c7e590dc8473022440590dd122d028682e82e71161009674f8df304d5008634f86970d36236c0128916802b028401080150472093c12a80ab187502861798203040202b472b8021002a02ac0508c4a85e708040448021002a02ac62682f30fbe215c2ad869b1df6381a179c30b04110b9e15f82c1106d09c6170829284cb080c0ff82d70fe1066e0f781e9104902b625d84c90402154483440a1908a028c3f740898112099405080250335028604487e303da0284056905710cd009684b802484cb02240568271033709940cd4271811202b4050820303fe219c43c8bd717b60af416088151ca62182012c20305be0ba414982950b660092050c0ad014109a62668203097613240ff84c30baa09a416682cf121109a610181ff0baa133425d84c90986394c3f889088143066c050808904cb219c1328259860a2192092c2f30f05028604480a1015a219a079c69b0ab21b3477e40ad833607fc100858b04de19cc35840a18d3e07bc044819b03fe08042c5826f0aa602b40508ebf013e21d41008c4d1d4502860cd858b040207fc13781cb015a19ec2a9843b0fee09644034089814210ec04440a1824a066c17380a103de099407987ee814307bc6fe87790d36066c8629057057a02843cc86c903fe15646d7856d00d23c2a044c2e703de049434d819b03fe08042c5826f0aa602b413880891d7e368c75140898406066c2c5867b040207fc13781cb0606022413442718406066c2c5867b040207fc13781cb0606))))) (q (q (q (ReplayFast.packedGroup 6 0x373c3988757087a3eaa10ec049092e006c03180051722102c0afced316fd012610e85910036075424b81c702be0122154cb3f163a2d140a190fa843b006c10e800517220e5c24b81d5038e057c03183f10552050c59242a9964a43ec5bf421da04e2dca08dc4b70a49029600d80051722075424b81c7092a129c2b884870aea15cc1cd815f076a018c0a1832d014a0fac1f880cf150e1182052c39b076a050c0168ba516c62b9415480a51f9e2e52052c675038e089c19d82ec803719f433a81cf0d060b3c171811b0b220dbc30684a70ae2121c2ba85730a2e0e6c1da8143065a0f945d28b630406401410e839f0036029414443e5892e125481383eb20f22d621dac497092a1e321cdc00517220e5c1458ba48237176433a868307362c94148811b0c190e6e17182e50bb2050c1cd860702372d4c1c0811a873719d4341860d0b6625ea1b7c5d90cea1a0c2c8860d07020dba1bec00517222d2c1cb8b1c86df164483b8b45023700b408d4365805a3bb208dc497092a2e7408d85750ae60dba1a3c005172219d424b86830d8a0fc41f2432d805a374a180c38b17290a6600283bb172109ee00283bd172109de72682ba82372dfc6e78b9c8093012403140fb800a0ed45c840d997aa2c047c9875481af00b47dc406f95be15cc002827b00a6013c642834706ca01bc2ef80d701b202c40f686ea819312ec24f401f803e092a052c2430601014e5a5841d04f5001602980c90902103c0028b9501f602945a08b07175d02960028481065a014c0648407081e2e5426585e902362cf2029c053093a409c07d829880a702940028b2509a605045ca8041019209dc201805305860e6c1be83f709062d121fbc005172a135c5ad8ed10e663ebc5a3439b800a2e5457b8b0715d9014e0648277080600142698b95014a2c940a0805316b60fda029c005065a1cc437e8053071a0ddc57c427789a62c94052814509862d32052c0a5164a09dc06484950b6e043c08a896a814b001413b8b95167a13645af8fb30df2033c36b8707014909de0028b95167a1364064847504ee0e6c0788b67082e3b44227439b964a00145ca8b3d09a609dc34180fb0cea183c26c80c9092a3b445ea85e3021e04544b7847913890db61b68039005e2ba21b6cb2d00562bda002c38b0009029605280f701aa119a1aacb4b1c462c72002c3790009079e08a8f1a8317051c7c94005800a03241ae8bc91da62d1a002c4d301920d7407d847503aa125c0e38683092a001481382b703ce058436080cf06aa0e6c5968ba1028a11bc1508b5d03162bdc5a280a501de0db21cdc355092e03241ae8475092a079c36080cf09a63b4c1cd8b1c88df125c2668fcd132d0e6e0a280391ffd0d56064835d09922d320f3cb8d071e079c23780050ea215c447a84d3077e0d545808bfb028e00bc1ab8df91fb5079e23780050ea215c447a84d307360e3c0f380350e761b0c8768b010bca373a237c0c906ba2dfa1cdcb1b06ab179426f87ae8247051c4b5400581920d740028b4d024640c45b783550f1e094458b4355a0622dbc29c825317ed048e06484750822104c147846e800b032423a835d0826104407d81d50d060e6c064847506ba104c20884d3000a048c147818b06aa2d2c5a28b3f15da19b4017902c86ab0d547698bcc86ab0d545d08af70cda051c027802d1f921d7a1aac03b1fea1cc439d87570d8619b48768af4824703241ae8b63166e2d741478ff516b21cc43ab866c800b032423a835d0822104c1b0828f000a37541aa84bb02462f3415080530dfe1ce47fa8b4a86ab032423a835d082610441478bcf174e0a841aa83530e621bf4029435581920d745e784e31699001606484750822104c3558731000a2f3c7fa8b4c800b1aac39887410eb60a3c1b084f302462e845d2835306aa129c002834689e71d1435d82a100a5134e07d8b76899f107425d8fd11f55133607d80c90cea1a0c7c144cb969a032420784c99da62f3a260c4e70c0e0f8e1138e4c82372e54020811b0f221ce47fa8bb904ba2f4c241853281f703ec5ca80c906ba1204148828d164a0f8c26183ed09810f8e23a8b45167e0f8c26b835300723762263c0391c151306064835d098213c426c8ed108c606445dc40fb871603ea260c0c906ba11d458e8b4516960f8c06a83d98072404207dc0c906ba11d424b849509821b0406784c7163a2d1401c83d90e761b641f180fa898f1304261c49701920d7423a84950d82007c0678413204e120433e81cf0b6e0bfc5bf8ff500761cec36c84c301f62cac12e824f1666109c59044c388ea071c0e781af16f612541858317152d13061488480897710746ea448184ee120225cc4e11da1120650b848080173f7400590c8895b041c01344878ae615d42438b4a893f0de45a3449d819211d47c2448f892e12545d58b1117dd121e8138b3e89032cf47688b7e86df12045b9427786ba03220aac0d31759032613b848f02aa0dbc064849c82ab09dc24780c9065a081c24f848702aa121c24f80831c7d121e2478277090e125c2d7845884ef09dc064848f093b0cb424f8207046109de24e849f171a125c0418062819312540648675093e123c273848704ee11d433e84ad0cb61534257c51b047912b624785a7090d127e0648495093d12ae24b84a58d0e28ea24fc9d708f228da24ec48f0b5e) (q (ReplayFast.packedGroup 6 0x9121f4ca71058626a2157c50b055d02d605a855081cf081c33f80e70562076411e43e58b5e1a8432b43d18396070c0d741a3834e068c02443cb888e3cd21e4c3c906260c444ff43c995520c5c4f643b597520c4418989de816b0c0c05a43a989b23f947e98792829f3d5404a814e873718ec3208d30872f049c6e8437d998a36846ab4119823211aa066ca6f132a03321b7ccb71a7d094e65f8d0304a6353a1b6c4e116bd0da619c843086cf1a1433b8610801734f467984fb00150d1608c84708017352c6a28d4119e6351c6a681fb09b614a41a2845d0ae61e0425887490eb6002a1aac6a50c210d46182905a868f0c940958048817302e46ef873482030404086808886030b344a8418f84fe063a17ac3dd1dbd0aa60b6868f062e11ec79e8ea91d110186030805d00910a662718e6c84f70684024426788a21062131c5a9069d08a604b8048843b07cc739405f816207b436487991f360f42000c00100bd086e0008366829f00040a7411d800204720ecc0010a69075e00083e883ab000488941cf8002370a0e3c0010c91067e000856483170004854415f800240920aac0010b1103ee0008d9881f3000457e40e78002161a06fc0011ec5036600080e681af000413340d180021f0a064c0011c5d0316000821a816b000413140a5800217da043c00101bd014e000868a809300040ec404183e22b9c0b0401b92f610fc51a400d800207fc326864f0a9a38bc11e40059c5216e2000c001003602941c78b9500822d32000c01b071e00145c883bd00a6000420e800517220124592800d072e2c52024c04900a6000420e80b5172a2d6c39b8789010e03145a985e101ad031612f8b9d0092014c5ad87370f12000420e8005172229341dd848e816b2e540028b910d8a01045a54087800a2e4458a86c5204e2c6c5268b0c80a7014c00d837b172a2d1c020cb07009100060208001016a2e12037c05904523ac2020c43b000a19d424b868300822ac42d98611057a0b7c3da8a9c8083125c00d806f010628ba000c0051722125c24a83cb0792021c0008063083e1234064869101a2010459387730efe1c6c06c89c1137a187406281d5092e1a0c15b827904fe0bd44ce40d983c6075424b8683092a110c569816d0dd229ec15b827904fe0bd454940d19402110c4b440c995ae110c4e14041857a125c24a8691164e1dcc3bf872d033e01044e089bd1346187416480c58952264a020c1e3092e12542218ad3155605b416486e914f5000609d804906c210ec1a8801b071e2e5402084d706a61cc439d87370d561b643b38dd506d211140eb8b57000203142f089f91669021e21d80d9019210ec00d8675092e1a0c06889b303d2021c24b8005172212542c885af09262b1484b8f870d22187455087750f2a0c4c32340d1803619d434180d081b310ec00d8675092e1a0c24a8abf01a316cc04340c9800a2e440ea81c70d06125422a909b05ca124c0848160814b0e3400d4087871e1832037c497084501260028b9101f601241de8b0e809303ec0248b4480a70e3c00dc01b1da60322024c25b1771006e00d82bd000a2e4433e81d5092e071c0e7868315da01240b28b4d028e014c58e806f081a018c5a18465051e0bfc4d089bb0612266a037c053163a01245768b4d00360af40ea81c702ca00145c88675092e1a0c3088b5300c6121c2f2840b20ee2d12029c04915da2d340028b9101e201bc02986c5204e0aa45a9405395da006c0248b4d028e01bc5a2802b01e22d2c1aa80d51cea062c36884a700a61e5a037caed005601245a6801b028e0af40ea81c702ca00145c88497068e2d2c04386d10da61aac3ab86bd0eca3f14037805316a610244d9404995da006c068804902820dfc2ec8b45014a2e543028b5301af121c836404981a217645768b1d00922e54302838516a62d14243907681a30c04576801b057a00145c881d5092e071c024815d163a11640a083fd01490126576801b0082143c0028b9101e2003458183c1168a1ad424c85e316a5006e59e801b15e603241c58048819309ec14c800517221d2c0028b9104be144a05ac00507522e42052c00517222d1426b8e7516961b148138b5321f62cfa024c73f1729006e5c68af316ee006c024849700c60b84255404996ee012405a80a505222e72052c01b014a19f424b81cf019227040a18b350b6e0a3456b8b2b05fe0c3454940c9800a2e44068836d02be2d4c58e8b450d8a0a340a180c881a300145c883f108122fcc5a98b3501aa1074016814301ad02d65bb8049000a2e4405a844101a203641f8840917e62d4c59a80d5083a00b406bc0f90eaa1b4c35e80d681b32ddc02480b5088203440028b9106da057c5a98b1d168a1b1414680c989e22d2c0298355150e1b4426b86ab01922e52068c00517220e5c148840b17e6107406c40b588860d740528005172202d41b6815516a61b141468b4b06aa2cfc06886d082ab00145c8867d0cea125c0e381cf02aa1b142db828d13860bfc4ce821d06120cec4d1421d97722f0459584e31ce905565ea8b35082a138c543902702a902d633e8497039e0a2c1488115178e0bfc4b4830b133902960ea81c71f5901262c88b77000a2e4433e8675092a01240528109021e02d424940a596ee012414580f1014a006c0028b91092e018c205821d06fa2cfc5a2802f1616) (ReplayFast.packedGroup 6 0x3d479386631c4e08740b4828d029e002c24183e91bde152429a81df158908862d9824081bf00d401e808500ae01540088f4501be03a45828220803b00d401e808501d2028402b82cf003903a601a803d1c8102861c180a081cb039407440a1814200d401e808500aa016402b80111e8a07cc06f84b085670c947f140a181420acc3d08da51a2d0ace0508035007a021402c8057056609fc01a803d010a016425840a1806a00f404282ed00b2004400a8f45014212c61df80f520d1125e34286770c29123e27581d90c9a1542241c7b507d10ad634e82b488f71a8c2bc441d84d6141a1fec3250b9607620c5c56f03150fde35083fc87cb1a8432c431f864a125a158ce7100c50abe23d8a2a84d314fc08e4263930217ac513421f8a7e1624125414f8c4e0f9208dcd53191e330c2418cf481eb00440428055160900d601a84f2818b12fc08d40c392f2284415f8a22816b25d41848984807f1a842584035871e00d41c6803f0c263acc2d785cc807f00d41c683b7002a00fc2d786a120de03d406286850b8e087c29d80b4807f174c0088015006a0b7c16782bd06f60e341db90871c62087c29d8e67029e109c215848f069609d401f81c303a20a1c739847f0036030a10fc5d9063e168461d8ca5173232d2075c4b70aa103161678059055e0314718906f09664212056c0ad20c2346c2f08d1e806b09a4075821f006a0e34882827c843f00441908f55084e0fdc0c782b0806b09a407590af06ba421c873801107760e341d5821f083a008c18f827d0bd2168452585311876329c65f810b08ee00d210fc37b07560e341dd835d0ba6005472580591c62087c143841315fe13ac2d4826307d6072c1a2441d87ee3d5218fcc631a0a3302143c3bb083904964ed8a49024a287210ec26b04e903ae134801100420b242e980151eaa109c18f80eb0a9e1a8c2c38e9321f20a1c13540eb8022109c10e80690d7e13ac1dd838d1eda032c87089e501d627f218fc03f05160c7c339867b173d17c66318cc104b634b22c3c6a30022161c06245eb858a291a2efccb30bb73b4c69042838baa1162134c38d093e09a414184f98f4213e2158ce4b1c620a7425984bd097e00342a842838bb60c94725907b05060a4c275800d05621a9c25545dd9a2e3b4c65845db8a1a25f22e9c0131c69162e57f8dc70bea3efa134c269093f32f462f825b1a5109a61768269064a174c2a6849f0a9e162c327864d0b6e169c029806320fa2bfa2e9c58b0b9f13ac2e6c6bf0041162e010801105da0c940a7842704fe0a6c01f858b010a1a047a4458b9c96004401f808505ee0a2c5ef400d8a9e00321cec3110739000e00a8002869f00541a7432f802a0cba1a5c58b0695099600a82648b8b078c3e842f58c660bd2180c12b0601170e040807b0b83005401340c9840e032229bc53708fd03f618980fc852f156414b45bd83e2423a138cf4304e11686769853085070a0c14940118022375a27dc4fb1a510306060804884bf32d469c825f18b50a9e63b8c8f04be30ca0ffc2a703fe0aca17bcf4305ed165e6658ed31add163e1a6861081d303a402445338a6625ea0c9c58f0325165650d8a0d0582287a23dc47b1309163e8418315060e28820c9c9df0326274a0ceceff033912a6254829a8b130be414d446b8b92441a187c46b00a50496187812489630c0c258864d00a5161e31684268aff042485b45798c56014a2bbc67b0cb515b60818111004d032633f80c88acb2a1418589ec8ac700540d881b3007e0c72128c2511839095662282551959157e12d824f18a915767bf89d68a83342c63a8251199d14d64da8477137514ce51282bf1425120613f84808317062c855823c86b305343594035806a0d64398873d04a23f0c65c453198b632d41288cfa8a5f27744e782c113a514b625984bf0b710ade15b8d468a53049c013808702c1091e29f82468a17141428589e7061a27c228fc53f00a5146668a8cb104ba347228acb09172e097c59d451399fa34e2285c305062627aa284c42f12e11416188831706162a2227dcd4b04ba32f2241c4f7090500867ab802104b6095465344619cce118227ccd1509eb315c12d8cb089e73a946598c5904be34ba278ccbd1da634ca230cb6b1eb62c2201cc03918ed0ade8398c26854f110415b412182421b7c153445d88c2117226bc1d10e0209d2269c37915fd03ee07d822c899b03e46f244cb821e129207dc50301f50bbe08682ee8553152415444c98bba11f423b8a0289871a043398610869318c431a83488977140485544b186061832255c1d90aa112a65568416893f153c2a68440893b111c20c4499859608da24bc44100a51256167842b0c1d124e0488f44891f10ac07a44878b960b3c06e4481859a3b0a23dc2bf143111be0fb82ed055a0122235cb610ba208f21f4c9a1087e2a821efc3e9155d011e0548046827307a449240d98b1e03641ef813888cf11443094461986a2ff40a28c0888bb30d46024455954a26dc15f8a74889f2b4423e89fc888b249c22189588883174c2e7823c82fb05f423840b58a9e02d220fc53b047910761c68f6c882b025c213440d862e26a2204c56304d62ecc12543f187e210246c785e51b1510262f185e91b19100e52882bf131d0ff6181860e87ef0cd419b81c31dd50fc66b58d670bc2358a122c09102d2))) (q (ReplayFast.packedGroup 6 0xa0e14182ec861f19e4340830e875f3a542b442b593da27ec49982b513e50be6172800a852f19e43408685061d071e2278aa7159a0a5c55b401f8a7e0be400f81c686fb115c00d437583da0f5a114c1271c59025604a82288027004c5e8436f8152029c09342ef86de0bbc4b1436f862210321b2ca77057e2a9a19ec2c3058a29b217fc4f706c9036e06d81ae85df0c4c4b842a39a6234bc31d8d2a84e71a441ef41ff83d208e20cec7370f1237320c5cfbb0a3e27d20b4c73d0849037e82d80b5058a442a068c9d5062e28ca03accc71da63572038c4dd0a960d5a032c9c3087a2732028c42f0a1226a4183899e807f307c0d380508037006c0b1810901a201c403a861309d6006c881826f00ca00542a6803e80cb034403880750c2613ac00d85d901be0e7c09d83b51a5a3084659802d09b23894691908700b6000c032832d19dd01d600d8163021205a40ce80d100e2006c0b1818b025601d4275828f0a9a07fa0c5c19d00e201d400a8169033a037c068801b04de058c706864f0c9a13ac14782ff0a9a062c2528d191a5214bc1888564831704b4187818b0d0242fc83e4169833a037c06880710036058c0788109076a05a41f884eb1f7e16e42be8e11094a34a20cec01b021e058a0b4c3b513ba25045148a4b014611f40ce8e9e81bf005400d81f502ca04a46f580d100e20e7c0b18e0d1dc20bbc13980df09da0ebc0b44273877e0346068906880eb02b451d407180e201d400d826f04e6005401084e50a761afc18186a10c22123c07c834c84e70efc038c0d11b2e034460d80710af60ee4289802f06f20dbc7c890ec81a3006c0b1839f01a213ca137c1c503a6059203ac07505460efc01040758546006c0b1807509a60df203ac33d0546006c0b1839f06ea0df404f812d1bd212ec0e281f10a4a003c26884e904e609bc09d8c1b1a0e01c42898bf500ea1a6c0878a0b0f7a28921bec4cb0af50a8e00d81631c1a04ec10080c506fa439c6dd8df7054643cc72f8e29051e132c1f4437d8036058c1cf80d106eb006c0b183f91cbe14942738f751eee0df42f2837487f3006c1fc816281a3080402180911f76049c06843f989963dd219ec01b02c604ec0fa82d31bd6059419e81290d464294062810f094a42e41f4ccf3197a3534612804d1f290e7e0e18e8480a334640288c8a86d311dc3da40a58402029200dc369076e006c1b483b91ee90da600d84f086cf3e644ea4355927e248449b833983d23e62198c9831242257c4bc8e7d014636ca18fc48d022a1062167ced318250aa6556829283bf26dc2a489ba834f051c0a28c0a814b17fc2d181a7014a03e429e842a834f080429f839e82e314ec010411b8a9a08f207ec4e70a4903d629e853f01490396072828881bf421c6364087810e3c3a050c59f094e166200dc01b220a028407e898301be006c07e80a101ea1a6c88289850a92046a077c0ef01ed046e08d874f0f3615ac4bc40fd8142006c07a844302e244144be85b70d360d7407e824117c21d3c4ee8421148905c622180a1003603d434d91051496152407e874f0f3615ac51840a1803644144be80a1130605c42f281a70b6e0d74245824117c2257c4bf84791b223b4c67541a79306179407a910512fa439c4c285491aae261486a90d709ce149419c858b0a02391c2188f670f4207241e983f307f625fc3e782a912bd05c6050801b220a25f40d385b706ba122c1208be112be05c44bf41a78036028407a910521ce26142a4835d1ae23b4c66640a1803603d4882897d088602840a38145034e16dc1ae848b04822f844ee8a4508f2305c7698c2c834f439c5258549181e04544ee847d183230c4769840b185d0286221801b01ea44144be80a10b6e0d74245824117c22774522817188f2165a050d0d521ae439c52585490141037e2db80ac818715ac6f38a06814330ac0a18c91199a3b4c6b884e906e60fe41b4401b81be028430985b30036172430a86a512f616bc2d98a3d028e051429982cf1449028606f80a1147226042d9843f0936130c1b38a3f0b9211940298a490d4a2fb45138bb122223c4c6e58331143a2a5452182790e4605c43e440a18a3a030c05084648187143c06f8379034e030c4c28b4f063d030e21f814703be172457f80c3147a0abc2d98354818707b45a780850f461b2c6d789d5212e030a18fc95f044225ea167cdcb06260a3c60640df859e184c2c885b30b5e006c51c85c90c2a1a9451e80df14490b3e1c085dc83bf006c51785b3048203cc05189d8834f24fc49081e9087e24ec49c85c90b6609041ae84650c222f8449789430d4a24f418b847d0a923b6449a41698d7e02720a7c1170959046e1ae839312420d84503897881fb0d741c9894106c2281c51840f5a1ee291a075c1c11c8d02862e4886f0036028418140e98cce40a206fcddd0e4a1e5407e40a18a9a10e2042c5490ad1004629a843f0021016e26280ea80af156c2ac89e080ab193c326831e806b268c21e89a680234074562400b871e0284008838d001500761998a248023004401a90971e89002e01a803d010a016c050805708fe00447a285d301be06940d3800b1c260ee41df83ad1d5a1b0400d84fa8017028400880351e8a00f400e8221057a037c0d381a5037e021402a80e900b6015c23f85d3002a176403483b9077e0eb4277811b20d2) (q (ReplayFast.packedGroup 6 0x7200fc01f01be03e4092864f00f2046c23281c503a640ea03cc0f901be0494065807902a605640348653057a16dc1df85630569046e06f812501f2007c1c9864f0c9a13ac00a82910b4e43ac08d4125803e03e41dd908101960af400a812500d205640a9807900fe0efc0d682b4824b007c07c83bb210215140928109099d049607c801f077642042a28e0f17b2133a07cc0df0196007c00a800b05da0c9403684eb0c9a193c2d380f90726046e10d811a81bf0efc2e780cb077e0eec06f8015024a05640a9807900fe0a1c254412581960eec00f83bf01be049484081090819049600f80cb07760efc06f8f6d0b7a103206fc5cf00d9032e16e80df077e0eec00f82910366127c065910081bf0b74036401f877e007a068ccb90e7e350a00fc43b057a034409280df003e0bb419285b7051a169c0068282824b03443518e69003e194c19d81db1d0210ec2a2812481bf114c00e40d181a20eec02d9087057a0c0c22981570366037a181c01f09d6080c01040d1877603440d981570522007a068c43b0a8a0b7406841258522049208fc11f08fd067e1a68303033d088e0648222824b032c09243399ed225ba0e8c959085e249a080c1c303a204040b043318b060a72104c5230c2506c610481b082ab08040aa42758d1e1212110c4510441087600a821c84ab17441b54241864211ea10ac4610a29080e100841e81b3074406c405f8ab2017a0d8c5cb09290556204901a81cf080c0734121889a14da08bc4eb067d01d62aa85570de501b61df83b700ea045c190801f07760054090854f0d4601ac036833b00a6070412c8e4700c6127a090c075022e02840d88545220a034203ac1170642007c1dd801508221104090854d0a9e1a8c035806d08f60cec0aa807507d50486050801f0016006c1dd8f6d21ce098a08bc01f0142002c00d82bd0a8a03bc00f80a100160eec00d8f6d0516045c22082ed064a06c400a824102420854010817f1e92022413a846f029d085687382148483139410a41b18142007c2a2824103e60eec0d880208483002c00d82bd048203be077849e847311e452241b19c3a06c40ba8426813b0efc04e421789ca12ba050c3bb003e0edc1df821705b6028210bc3bf076e0eec00f8545093e028415e80ef003e0eec1db83bf01423db42208411022e0a2c01082150a760ecc11c808902fd028624f85df142e132c10b8ed306a632fc65887370c7e17943c480a0842f085c65a40ef97c63f2c0778559017108e629d84e50a36089c1d981210efa09d40bf40b9935602e455b41cf89a2282423b8a0480eb03ac11e40678806296200fc1cf00ea0c84033843b0a8a0eec1bf838b077e08e416480d10d4601b432c8215003e008211cc43b215e03420e7c07505b612b2068c33906aa0cc40f280d1024a028c253412586ce276a068c69701a23e6411c8125031e285209bc4bf04aa150203ac37700e9047e0e481d107bd01d61df807500ce047c22c81cf1fce0d64176828b026e3dc41f489bf06be0eec10a4359852a0084213827f09f1073e08f8067053a0af406fc43b0776037a08fc44706ba047c0788401039e0a2c1c58214839f01d4033843b0a8a132c1c585f106720d542f184390146315a08fc07500ce111c1dd8f8501960f4c08f89dc80eb0efc03a412180da3daa03ac38b06fe0eec03a8067095a085415e843b0516037e0658097866627b203ac3ab07160e341dd835d088e019c0fb801509320fc408b8107095a0a2c118820701be19fc1078089039e009c04b802080cf0efc03a84e906b2386c16482bd03e610ec00a83bb071a0ddc7ac81b31b3a367c26980f100ce081c09044ef982230521acd0e300eb0efc03a83bb06fe0e2c0d982638516085610a8ed3042f348412d8c5a842b32cc65a8cc5197e32bc31f857506b1037e010817f1eaa421c7e34075877e0edc25683bb09d2116421d801509de13e47ac80210a76367c2a28ea71d9e143410a821709a608f40ed854f01be13d403a40df84c63e6406f8a2289df12b4010829509d210ec76d827f0f420072001d08700b6000a1c8c391045913a61df904289a70c740d841138226041401344d188fa11e456d4339930628c419c8a4682434384509893914760794090446f812e11ba1edc4d507b505fe29d817f1db5133e51689d7127228e451d80b10ab21a5479444cd803e014a265ccc51a62096c63344bf8abe150225bc08904d636da14bc671052d12ce0f68930896327944fe82c113d912b61c6838b046d0dae1b5843080e7050c03943e99bee36ec1f443b59a4633bc69384cf1a1d05361da814d19b2135466b44a9835a1032253cc6f1da630f215ac0cb05690be617182f8849f093c65a44a5850a170a077cbe301de3f2a1f9c3f31f7d126e339833a884b126c212898e8937110c534448384ea040475c44658c9a1332220d039083103be0f7906280e703bc039411f92be047c4ec443993b23e3c4af43f18952198c1f8442f9c562522212c43d08862632156c6970bdd030603082ad0181108630b8222881b28f449c8a25215a275a205c0891b6d0fe66778c211f263482036c67300d90fc6811829a80d719c403543e99f120bb2183c94f12660c1c4a643df813a08fa07cc0f91bed0f5e4fd89ed1266095c4f943b5829a138426c8d9284ef110413b43af875e40da187c671061d) (ReplayFast.packedGroup 6 0x37ea08dc5a70b6a08f204ac073012a14a208bcc210c9e30a412e8c1280ef01dc0ae40d381a60cf44c882c11341034e1b289b8816b07c41d3407382362e6c7fd8b3b016a2e4c26c8117164601cc5ba828d16e2034c5bc846304b606445c783c11611046e59d8117164600dc270819317261db437b8789035e2e1c7de8b710aea166c33f8b3b02962e2c270807316ea046c09d815b065a2bc208dc5d902962e2c7fd867f032601cc5ba8207064a0c8408d41af8cfe2cec0c98b93022e2c8c01b876d0dee1e240a58b8b09c201cc5ba8ffb040e0c9419080d5061e3ecc2ec813b0235064e0a58b8b070a3fea0a5cb3b022e2c8c270807316ea0c94190814b17260db437c86f704f61b5c3c48b871f7a2dc40698fa51f661c242ec813b15e208ac176414b9676045c59184e1006e1db437b827b0f122e1c5268fbd16e1046e08d82ec816b0e047fd40739ff60af40398b93029602d40398b93057a3fec33b8685070a184205ac07317260af47fd83230642064c3028b8b035e0e24578826f028e25dc2d780b516f106be0398b930a46064e0398b93057a3fec0a5c67f040e0e141c4822d04de0a0a039c2bd1ff619fc10381d3064607140e683210a1e045c039822f16f23f040c985af050605741c3816080e701cc5b8811716463ef45c38b9b09aa178c18787ad0df6052c59d4117822e0852039c50f057a3fec039837f092d01ce039867f04f2143c15e8207045e0a0c08481ae80e719fc1508b23046a2c8c33f850f057a01ca11ac50f057a3fec0e98677038a0c9434283871f522e2c0b085e9028a265a039c20703a60714192823515e205747f5402b805601ca193c4dd02e50bfe24182ec85d730840a18d2883c326dc4d581491341061e0f08ff082d3148c22b8187051e05a213dc6f70f121be401b85730eba0c3a11cc2391d7502ae02180ab034a045c13d42b183de12ca06cc1d301b10a8e21d82b0842f005425b405589d601520f3c5ad0ca9071e1ca8eac82d30bac309414d8a4212ba09ac4eb0aa1039e6e580e70a1903462038405071605340f38091075a0e3420083ef077e094c60d851320d60d4c39f80d10e62329c0b48cba8003009c000823f026a071a0fdc2a3042e07ea178c0a7004d02e67ce80b88567137405b4231835219720cdc22b0015045e1dc8b7d022e2cec25c8b9a82370e1c11841178336046c08b8109051e06be33f8323064a0c845b88b7905422904507419b85222dd208dc11b022e0a4433f832506422dd40058b3b17262bc472782fe8237046c5c58117064a0a3c33f819b0c0e0e3c1378b7516e22bc4150814712e5066e08d838f022e0a44190826f0565046e08b8325051e0c8c19383210522181486b824d16ea2dac5b88b7905e2165208bc117052219fc1038390822f06bc291833f052206bc08b8fb51ff5045e00a81d30d1219dc0e686850682066c21a84bb21722c641fa811702350d060318b8a867f103c7fd42a78786007a0d7c2911d8e19fa0b9c1911ced023e0f88015035e06cc707808f02e600f4236425f8682115c0f8816102c60e0c085818502760cfc57383bb054e131c12f434188ae0e3c2bf42e583e2115c08482e502c239cc19fc01506dd0bce00a80d705e50cee1c58d2886371564234430f8ae6166a181c30f086100b6270802d040903fe07f801285f7050c26342f9839605cc1b842df8c5a196a0ebd0b50e6904e6276801f0271071e21b84330ce219e423881d68273153c09c83bb05be0be42a284eb09da139430981c700363e5c00541c78036002c84081c685f3139417c808305310be627584e50c2601b216fc4eb09ca02b2167c5590ab6297209cc4ed003e04e215ac08300d904e670d854f09da13ac27285450c2602b418f895915a22a9c566831302710a6611b801a825f029c097405f940e0d841ae805e83630d240d8428984120a1e005801a85070c8419287a0837b41440de41d58d4210b42a6858e824f19cc2bb40898402049c125824901120752133c4910365098e1c0801e83ff1a5c0ff4251876e007a127cbff09de096c12842398a7e092210dc24502ee3eda10bc63f0736355a0fdcd4f0c7a35420d6d02f05f505662958cfe82af13cc20a802082a708e44ee40b381661db207dc0fb046d04b600a825907c9046e33b8f0881df321c6598d210532343a070c44b025a0582065c4791565030e33c866f091d03060f780c2814334e47698cc28117005409780c10575007e050811b003e032c04182bd05b60b8c1468291011615141df80ee811713ac2db85510d7e038404585df1da632bc63b80d30a0a0f6209cc257156d04961dd849c82370e34065410b821632d426c8d3681f333047698d3681bf34ec7698cc48197032c050801f0b4e193432784eb002a153410b823d019208c2065c3bf0b9e028600f82e305c20282061c1ed0271022e690824f19f500be0178d3480f30b3c611402f9da632fa00fc01f05f2007c03c86070bfa182c017801506363c1a026c49107c900be27285d90766016c25586bf0a720ff4191867f16fa07ec1a08b9b15e22dac5c184df009a2c2c017808b0e621cdc3548789019e0a247d28b7080f3007c03c85af003e01e42fd860309d63fec2554079803e0b9400f800b0a8a0efc1dd807907260d840658a39145a24e434d80c28197098c1334079803e114421d82df057a)))) (q (q (ReplayFast.packedGroup 6 0x49e2d5819e80a71a84216805282331a8421683d4822f056c69640fb821e0382016c4e10bca3e9c01640d795ce38b2069c1fb147902ae2728236811b1f3c176408b862a0a9203fc06d200501ce286821301cd01ae34f827280cf26141628a2a80b3019c4c38988807b0d747f6403b81462592013c3a1023100760098f0e803300641df807e803300ec00e800b003216dc2d78e81004e0a44147801b08b2372c3d08518804f00ec00e800b004e006c21d829309223bdc093807f003216bc740851920d201543d0806b04fe045c0a0897706a225d2013c4911dee049c03f802700d641a2013c019051a12446748ef7007616bc00e8e8105da0aec7a88127001601fc2da85a70cde045c01e83b91c9a00540c2810b20d202440548027019e015402c815b00e632fc0b98cb480e7097439f8d3880b339dc690405598ee323c12e8c86807b00547a482191f6e08f41d68542803b01fc00c85a7021200741498055092204240f88ef719d20f447988e3d016601cc01e827100b20ae202ac109003a0a4c0f880190b6a169c01d80150ca633a41e88f311c7a01cc20e854d00a9007603f82a700320a347a882cd057a04240f8807f0b6e00ec740808b0ca233a41e880b320d227d458284bd1c623fcc21d801c811700641468f5100fe12440938ef7031641a203fc08b003216dc2d7803b1d02002c279865303660a44147801b08b2372c27c400d801a08ba03ac22f046e0164111403b803200ec329807503660084147803b003213ac326864f002a3d440bf807f00a6169c135407f8a7613ac340857d00fe080a03ac3bf007700642db803a80d70b7c0c54035806a10fc2218aaa80c30184116403b89223bdc00c85af00d63a0401d808d200201d2046c03b09e6124477b8f53011a3c5c7db9068811b00ec00c85af1d0201ac03ac0d30a3100ee01c84f3092200642d78e8100d60af4146829105963d4483483d10bbe3edc5ee8207007610ec19989a114da07fc553403b89f63f2c6ee83050e561b2c05081d106862a2a01cc3b909e500de01b8039196900de01d8037191101ae24882e680bb06840bb8156803301744a5805d0032005486f807500d9006686f801900d6022e084826680d713940368517092204b202ec25121bd00662488019054e197200cc019053a06a4081823102120a5431383e500d9006600a80190396070c054808b209e02340d4856d00d6017417b408b8152006404681c30396005405581a905160bf4035808a815700640e181cb209d0066055801900860a7200cc015003202ac18e812f0092069414e40ab8032005405580a70ad902ae00c829b05560a0406b8f59002a0bc200cc0190266035c32e82a701560a72074c01b0a460a62072c17908e502c60c884c6810b03ec8608fee80eb10b406e404d809a282c2918074809b02c452b8a630d3a0134042898b057e293c4a281e500ea121c533831305a2152407287251d46164407440e580ea01340588a57057a184c21d905a8163282c8048074809b01d40268a570d4a3b5c505404d810a262c026812b14bd0136042898b128a0794026832b0e561d4c365877b0e4601d42e4844d032e3c1452d847506322514042898b03ca01d40588efd1b5e04fc50586b90a460394171818914ce384c4f1847714c629840e38e9a825710fc199404d80ea0c4c188830514ce278c52985af0c5a0132042c07506c6282a03aca6514c61a5403a8a57010a0af416282c11316282c527808302560c044f1831120b6057421d8164810b298c0aa894500ea021452b415594c601d452b8a65128a066421e8a5f0d2a282c0aa815d928a07c44f1839d0162296a0aac08305c2405a042c429033101d653190fd1316251421490950ef21e6436487750f2a1b8c53280750586293c0c78a5302aa278c7408a67010a0c3430f85e3041505560f280a302d60c2c0638141032901d653190fd128a10a484a87790d9201d44f180a31dfa296a03aca6321fa251421490950ef21e643bb87b314ca22344478e8114ce15240428a7d0a2219ac50582ad05b616442c9806d00ea35dc398837f071a35c45898c2a816f14fc05b41518a923a4208ec6990bda061a086c22d003501fe108807e81cb0b8c06e407380e60392000c0730001040603982f281f701cc18140f580e603ea045c0730115035e03981a2819701cc25540c380e6030a030c07300c102de039811c816b01cc0ec40b380e6057a052c07301ad014e0398052809301cc024409582da032a037c06f046d021e1008249042210aa037c0950a4642e42738fef00de01cc4fa8f27176606fc0e580870661025603980a50113031485c406f812206dc0378331012202247a2901f09ce08dc2ae83bd005d02260378fef13ea02440548089050a0a4a037c073012208042d8806f03e20dbc172810902aa0584134824a80df01bc0488f1d1e8a42dc30085f900e6025429e851e812b01cc2d885a301220804124826b099a0a4a027c04f016d01fe853821c801b01cc006406f85d2115c3308e6305023adc0ae80b30a0601bc03f805902560b6400a8101053a130c0868151012a102a03fc073002a16c4215807f01ea085a059c5cb090204ac73182d9053e04ec2ec80dd08ae184c14780b50a1634546968c8719660b1c01b80b282bb057416c837c82bb05a4731415b998209746a9414b83ba) (q (ReplayFast.packedGroup 6 0x169c03b4057851a005430385a9029a0bb42ea897c80a3066c02882910056181c12882bd07160154175813d02863d944f4405180ae01f40cd802b06ba16dc02883f880fb0af428781e080af015c303807985b6435a02bc60700ae0b6c4be82db07160054015860709ce0a5c03c808906ba16a411e850104aa3d9c1f9896b005d01e600a811b01d6381203bc50109fa0904151405785220a34015860700ae01dc00a86070716046c28d85011cfe018a03bc4e71f7e01442ef83730769015e1ae85b700a203ba023c1c10936135a01ec251052201e40a18054802f005c167811d00ad00ae00a8291051a181c1c584e707020de41c78047007a0ef4674802b0a4a034c099808c80570614128822709e2015403c8cf1005500f600a82910c0e09441c584e71e8e099c7df808500c63dd2014c38f0035009600f803d05c601dc567802513f6255c0518029154a0254563803d002a16bc291811901b900a603b8028807b00f403bc02513f601fc4ab403d959a00944fd895701462b3c01e8ee1154a0c4434c90890e561b2c03b403d959e3c440458aa480533c445674025804a26dc084801f05c201f401e4025804a438c00f4025803e04ec00c8acf154a255c04582e3004a37bc014408b959a26dc16289b712ae07ac5668ff104761caa03ec0a70152005407f838d04510096226852308d62b3c552815300fa346422a8dcb0a1a36f455a827f040e0134547856101760c24012407d82a626dc226852308d62b3c0ad8aa500fa11540a28dcb06260a3c643407d8a46056c226846b01162b3c226801506d22b1c03e835f02220204023408b889a148c759407d8a4612245988121047e0b8c70983a280ef3bf455a40758c9a049a01ec10903e201dc0d5807d065d00ee1288335037242bc0e081c303ea0a1c045803b050e0cdc338908700b601b401e834f004e0a3c1178225084100ee00a803b03ea0a1c045835d07763db42098581215e13ac0139087216606fc0e180030d7e020403d822f084201d4338809d04e101d600a803b03ea0a1c1ae83bb1eda13ac01384130b0242bc11781c30006421c21082d5216606fc1a286bf1ed607cc07383eb002613c401780f9004617a40e7403b83ea0a1c0e190af0076009c2758fed0186000c35282d500e900ee85781f503e60a241db83bb0bba13c401d80de81173c4404580e900da009c11b408b815607d41cf8e0d05a6000c07a403b805e17942274027877e098c28d801507760e3c291838b09ce022c78c85b7209200ec09a86bf07f6009c13e8023026e048c127403b8776146c29182630a8a139c04585b7026a1afc01d870f067500ee1c781b30a46143c01180e1034e30dc07980a300760ce44b683b105ea25aa070c45d01c224ac079cbe7125a04b448f40e181c225b403f89ca81c33a3c079896b05ea108a045c0151fda153408d401f94720384095805f003e110c4c082dd01150386045812b00be007c221898103ea10f407d8a3e803f007c15e808b02963e5c4c0401f8116052c4c081f5003e29240a885c50eea1b8c3bb87b30e2604ac02f893f03da050408782dd143a03840c78a3f142a07e47c08f2e8297007c52481510b8a1dd437187770f661b74045812b00be1a4449f81ed028228740c78a150b7e1c5c161818d0295022e0a8801f1492022c513415193b612340b08151130105860b08a270256017c0eb893e82c304ac02f81651302058416481ff1429059616e81619c36276a020c1090081054e084825e8257007c49f8a4900fe08844ed407f88fa01fa00fc01502a616b43508451025606d41ae801f03a9054e24581611302043c2db815282c30d742458161003e446a0b0c05f127e075c8578a2682bf0b1454d40f18d3a07ac0518b3906223abc1ce872b20b601a40dd86e508760654078816282bb042404740318e5600c43658f2482b7113430941578ab63a8a0aac44904fe3d841098d9b0c6a06c20a9c4531ed9052e161814a8293148c293412982522f2c5668aa702922ada0a8c11508a6023a0a0c47d01463c0a069d0d704ed00060a883ad01a605041df811502060b8c00a81a903420694084804300c641a4048800082a305041df84fa81a706a4148811504a208c4069414181a205040848459054e182411880d103520b8c069414183420a2c0a08245054e41a20a0c043002a06840d282fd0092029c11f413f815a017a094caa1156240645604099813206b2093c6a1024d01de09480768267072409940d983820362099c17505f1039607c85e301bd017e02f8a4680ff0dd459381bb079e1dd202fc05f1496039409689dc80bf017c52380e513ba01fc23a81530cc60e54518894101463a6c097ce8d1df901fe02f80e513ba0e645148ee1147616dc03f405f947603944ee8a1f061604bc514805f128104be50f89411462291c07289dd0146122c09781530c561c2c2a28e08825f03944ee830b148e37b44a0405fa0b63a7c21d872b0e521d4c523805f1461039652380e51452006452583130a920c6c51840e5948e04bc4a081ed01ca027c13a8a3081cb2504099847508ee28ec0728a44826707cc3e5830d1cd6386c50f866f15a904be00c8a4a825b0c5c0f1847d0a92054433383a48203024480f40ff814e0e5c0f881a101fe0402018c0af03d61a7484481bd0e46143c6f88031046504ae0b7848b03cd) (ReplayFast.packedGroup 6 0x446a01dced3195d00c60018016803741a408084f2800f006415e80070036386c557401b807600640038add057a04ec15f805f1506006c287838b071e0de401f8aff022a040c088806321ba436c5358553041a0d2a00dc019000e0afc541805f007638ec5358add03ca04ec025843b008e051c55e801b15fd001e0038019057a3df451580191efa148c2938aa8800f0af401d813b00320ca415f80410876001c157805114f1001e15e869f0032001c1108a3c800f148c2e5843b0c2a3c7c00c800709462a44012804d060a00c2020c2bf027600ec19481e50d3e12843bc86c920b60104001802d00320d0c03b4041808200ec0f2869f09421dfc39687790d92416c001802d00320d0c7748eef04c2031c0348a330a46001c7868a548083006400f8a81000e0d4454c403b80322574110895a806b0354193403384ba3482016c4f307720282000c0010053010c6dc9068804f00141c58286804702442528fb68043015427d81450a31006e1b08f22802b04bc50340118006005c32e400d800a023a003c2d701c1000e00180150022094400684ad000d0036128802700ae0032003c03b0006153412883bb0a9e008400d80150022104422080070a360ad411b4007942e18e405380990efa15c42c284f101be16743d387ab0f5a059c39c86fb06a632d468b8d11005a08146118007006601ec04185c3053e316c06c808c80430d74008400384a2000c01d84ad0029000e00880151e32421c00d82510a8a1a9c00185670042111c01481390d7e01cc066802280530044010844702721afc0148003210e159c00d86a704a200540108011088e04e40398f190a8a0164491806b0e06081c86640218006004400a8f1906ba006c2a28021008213c40608047006a01f421240418042004400a8f1906ba006c4d284f08043005412884ac8007006c3538011002a0d7402d908704a2013c78a802109ca009c13280030196083c05e85d7015e0492010c01504a2004400d804f1e2a1a9c1ae805b210e08dc0408041096a02d410b85d7020e111c1f083c50041010600a801100363c64020404f9e3214ec020c13500d9006e00a801104a2052200ac01b002a0efc2e7402984a21514011401b802a16dc00840158022094400a802908a61144036401584a200441db846700be03942ee4011802a00441c683bf08760eec01282510a8a006c02081e903da078c4d08079126501062a28025003609447cc8ab9153604b470d89f2803707bc82d8f9906262ae200ac019002a01941588011087615140128f9913e500561df81e304a2004421d8545004a3e6400a801b12a603c454d401584a242bc008843b0a8a078c0128f990a9a09444a980a30096315c026838b002a025200dc6a31b69004600883b7077e09442a280250082006c10480530a1e0de41c7804f007615a43d2872d0f461dec22f869b0562128421e807f13da27dc1d78aff096101fe59c80a3129d013e62d8c5718be319c62e8c0309be051c0274053815a25644fe807f0146316c62f8c6307b6319a00dc25100360e3c309813e808301047f6864f0076030c0128011077e094402990cd019205c406e4053850e24e451280f113ad0106061801107760944810804100360e3c88180530819010681080c3004a0edc1288545004e440c02983c907ae00bc23e895b1552095c55c4011876e04e41df83bb04a2006402083ab0aa21afc1438b3101363fb40138237005e13c41bd80810176004204dc25107760efc020828900d90056128854f002a0312045c09b011501d60f880da802b005403a40e1802a055206ec0150235014e00a805281af00542b640d3802a0532062c01507ed02ee00a811e8167005408940af802a053a055c0150799024e00a8092814b005405240a7802a096204ec015047d026600a823c812b2adc0af89aa811f0e2c086408d814e07dc059408b8cc608e41238f2a8113138c17d4085802a05f4756800e806307ac05780311b5101f6189815680f3042406b4077953e29cc15f89b080cb094485740578b4a016a011c023077e3472028c5230945011e7bd8064807b3f641f38294805718ac0c04005800a094400bc3bd09e500161c580050522005c2c085e6802f0a4400b838b011e00ac148800509ce181c00b838b051a0b8416e85b706ba149479b841309fe397c09d801307d603bc3538ddb0a1500ae12884f2800b0a441c0802b002e0e2c1c78e0f007a0d1c30384e7051a0f8c12882e105ba13cc06290d71e6e0bfc002807c807b005c1c5838f1c1e181c273828d057a143c0ed81f103ea0b840628525000a397c2ef8129060d00ae00b838b071e3ae200bc01704a20e2c27d40178056011c11582db002e0d742db85df007a0bba00bc051051a139c023851b05b600ac30382bd071616442878057098a1ec4002817b039240d40318fcb17c610d42dd801680af005411e85810afa3c9c0e4843500c5011e26080510c0e03f486b84ff008e0b2457d80570a59011e30380fd21ae0a34028818304a20e2c27382ed00ee0d742db809900f20a34028860705da07f41c580fd21ae01dc1ae8183052200ac1de80910492004c0238e470d8101e61e383f304aa25f2028c60709ce0f8c303805100f2014416d860700ee25f400a84e70b5208f4128838b1c8e011c279807d849a41a203bc01509ce018c14b80890236))) (q (ReplayFast.packedGroup 5 0xa4005807b001202442e1802d000e152427d801517c62694246835d07c10056014801505c6002a00ac4f320d2124c014800b00f6002404885c3005a001c2a480130a32386c866820d019a0a4c2d9801b01da13ec0988dee801313cc834809101ad001e2799069012200a4003800b092601ec06b8007005a002412e83830bbd002627983b9000e32d465984f320d20244014800b005a170c0678055064e0ef465f4007802613cc834802d00520044003838b000a009c037800100aa00841ae89cb0a8e01046098cb5150e00241594007802a004c0148011003a0a4428c8e1b046e019c0038984802b00b4014801109e6027c02a802f09f600cc60981430032272c01c89b107260d8400a4033805a097401c85de805f015400984f3077200b401783ff07da00fc018ccb3196a32fc01a8cba805f10ec279809f00520044017401389e641a4048802d0076136c01e800100aa010c009901f006e011400b84170832177c12e8cb5006200cc2c6845b07950116279804320d2024480f803b005a18f42ef4043807a123401e800109e641a4048829b0772087c054831f08360eb4076858d010a0f2a000c4f320d20244014801d0002034402e8105034a02cc14380a500c100f62799069012200b401e801d000242c428c8e1b03f600a400881df15520b14003403d807a00ec0168039006e01046598cb5197606741ab403d89e600f41dc8044807b13cc8348091003a010c00090b101c600f402e81a50b82027486c8239017e0122022c03b09e600b402a80250a920a6c7fc845b077a01040198cb4808300b401fc25d0bb500ee0168d3104ba3312019ccb3197e06441ad403186ae1cdc3c49047007500be0128ab90f3a256a014c02f000613cc834809100523d141de815c805300bc00184f3077200c40148163000a0154016813b077a00aa018c02f000613cc8348091005200c40b18033007e0ef420c865d05ba0f242ef403f805200bc0188e0f00e900ce022901f03e202aa018c029000613cc834809100aa00b409d8f45030a0ee401b80f70daa1cdc1ab8033196900be014800300aa13cc016813b07720ef41c5802b8216177c12e8cb5016232fa014c1090006007601484f2803709b405b8086803324b42a489288023004400180190035004600184f3002216bc00c8041003a004c007809f0062000c0168639006e00bc0058f450926024c788802b1b2a33f41298159071a13c43b7807101721112017c0030032010400e8055005a00942a38031005e00fc2ef825d032232d460982fb13ae00647888237057a025a01fc0110032010400e838b000a00fc4b389a10622177a020c0310006) (q (ReplayFast.packedGroup 3 0x400e84f300160024014801120d2004c0168091203e006400b80050826015400780070a9212f463683dd09920adc0154005882616040028027001a034c10682430551006600084f3077a00b4003854920d200a4008808b002b1324695825d197d0006004802d000e1524009906909e600a4008801505220004037801e802b00b40038549004a002c27d8055030a00240168007091a0d7400a825d0c8232fa00accb318420224690400b80aa002401680070a92004c27983b90716045c01283bd06ee0fb40058cb318420ea4691400b805a09740184009805213cc834800b0012124c011821a80130e3427990690926) (ReplayFast.packedGroup 1 0x600b40038549004a00042799069012200b40148011000e152400b83ad000a092c3318014800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22925 : (runProg 6 (evenMask 217) (s22925,get4 s22925 0) p22925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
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
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h20 h22 h24 h42 h48 h82 h88 h90 h94 h100 h102 h104
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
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
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s22925 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4028 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5181,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2175,Z6716,Z2175,Z2175⟩,Z3109⟩,⟨⟨(R u100 Z183 100),Z4320,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u90 Z1264 90),(R Z5651 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u102 Z2379 102),Z7077,(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u90 Z488 90),(R Z4672 u42 42),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1497 u94 94),Z6028,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2623 113),(R (R Z7406 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3506⟩,⟨⟨(R u79 Z659 79),(R (R Z4934 u20 20) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z6368 u24 24) u88 88),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2946 113),(R Z7704 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4074,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,(R Z5257 u20 20),Z967,Z967⟩,⟨Z2193,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2193,Z2193⟩,(R u63 Z3136 63)⟩,⟨⟨(R u22 Z259 22),Z4422,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1343,(R Z5732 u42 42),Z1343,Z1343⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z7163,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z4734 u20 20) u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6112,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2689 100),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3613⟩,⟨⟨Z702,(R Z5005 u42 42),Z702,Z702⟩,⟨(R u102 Z1905 102),Z6412,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2992,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,(R Z5301 u20 20),Z1037,Z1037⟩,⟨Z2252,(R Z6911 u82 82),Z2252,Z2252⟩,Z3197⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4492,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,(R (R Z5840 u42 42) u120 120),Z1401,Z1401⟩,⟨(R u113 Z2532 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3357⟩,⟨⟨Z579,(R (R Z4782 u20 20) u72 72),Z579,Z579⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6188 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7541 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3647⟩,⟨⟨(R u79 Z743 79),Z5045,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1968 102),(R Z6512 u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u63 Z3037 63),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4202 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1096 22),(R Z5489 u42 42),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2303,(R (R Z6955 u24 24) u88 88),Z2303,Z2303⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z437 65),Z4548,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1434 90),Z5918,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2550 49),(R Z7266 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3451⟩,⟨⟨Z614,Z4909,Z614,Z614⟩,⟨Z1765,Z6264,Z1765,Z1765⟩,⟨(R u63 Z2826 63),(R Z7637 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3716⟩,⟨⟨(R u15 Z761 15),(R Z5094 u103 103),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2113,Z6600,Z2113,Z2113⟩,Z3085,(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4040 u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z940 u20 20),Z5192,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2179,Z6726,Z2179,Z2179⟩,Z3113⟩,⟨⟨(R u1 Z201 1),Z4328,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,Z5662,Z1287,Z1287⟩,⟨(R u102 Z2383 102),(R (R Z7085 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u90 Z497 90),Z4686,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1504,(R (R Z6046 u24 24) u88 88),Z1504,Z1504⟩,⟨(R u113 Z2634 113),(R Z7423 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3553⟩,⟨⟨Z680,Z4955,Z680,Z680⟩,⟨(R u100 Z1860 100),(R (R Z6380 u24 24) u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2955 113),(R Z7721 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4092 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,(R Z5266 u20 20),Z1006,Z1006⟩,⟨Z2204,(R (R Z6804 u24 24) u88 88),Z2204,Z2204⟩,(R u127 Z3152 127)⟩,⟨⟨(R u102 Z291 102),Z4448,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1369,(R Z5737 u42 42),Z1369,Z1369⟩,⟨(R u49 Z2514 49),(R Z7189 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3317⟩,⟨⟨(R u79 Z543 79),(R (R Z4748 u72 72) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1606,(R Z6125 u94 94),Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3617⟩,⟨⟨Z715,Z5011,Z715,Z715⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6436,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u90 Z3001 90),Z3847⟩⟩,⟨⟨⟨Z88,Z4146,Z88,Z88⟩,⟨(R Z1072 u86 86),(R (R Z5311 u20 20) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2271,(R Z6921 u94 94),Z2271,Z2271⟩,Z3201⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4506,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1421 90),(R Z5845 u42 42),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2536 113),(R Z7233 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3395⟩,⟨⟨Z587,(R (R Z4831 u42 42) u72 72),Z587,Z587⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6204 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u22 Z2768 22),(R (R Z7558 u24 24) u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3665⟩,⟨⟨(R u79 Z747 79),(R Z5054 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,Z6536,Z1989,Z1989⟩,(R u127 Z3050 127),Z3880⟩⟩,⟨⟨⟨Z141,(R Z4212 u20 20),Z141,Z141⟩,⟨(R Z1153 u24 24),Z5497,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2319 u47 47),(R Z6960 u94 94),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3240 63)⟩,⟨⟨(R u65 Z449 65),(R Z4632 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1439,Z5960,Z1439,Z1439⟩,⟨(R u113 Z2570 113),(R Z7288 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3460⟩,⟨⟨Z618,Z4915,Z618,Z618⟩,⟨(R Z1789 u36 36),Z6292,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7641 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3733⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5136,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2134,Z6628,Z2134,Z2134⟩,Z3091,(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4048 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z950,(R (R Z5239 u20 20) u103 103),Z950,Z950⟩,⟨Z2183,(R Z6749 u82 82),Z2183,Z2183⟩,Z3120⟩,⟨⟨(R u65 Z226 65),(R Z4344 u42 42),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1330 90),(R Z5692 u42 42),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u102 Z2394 102),Z7116,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u90 Z502 90),(R Z4700 u120 120),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u22 Z1514 22),Z6068,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2658,(R (R Z7491 u24 24) u88 88),Z2658,Z2658⟩,Z3572⟩,⟨⟨Z690,(R Z4984 u42 42),Z690,Z690⟩,⟨(R u100 Z1864 100),(R (R Z6388 u24 24) u88 88),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2965,Z7765,Z2965,Z2965⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4104,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5290 u20 20) u103 103),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2236,Z6879,Z2236,Z2236⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z309 15),Z4462,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R (R Z5817 u42 42) u103 103),Z1382,Z1382⟩,⟨(R u49 Z2524 49),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3323⟩,⟨⟨(R u79 Z551 79),(R Z4757 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),Z6148,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3632⟩,⟨⟨(R Z721 u94 94),(R Z5035 u103 103),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u102 Z1957 102),Z6460,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u90 Z3006 90),Z3855⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4164 u42 42),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1082 22),Z5441,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u100 Z2282 100),Z6940,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3215⟩,⟨⟨(R u1 Z411 1),(R Z4524 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1425,(R Z5852 u42 42),Z1425,Z1425⟩,⟨Z2541,(R Z7248 u82 82),Z2541,Z2541⟩,Z3412⟩,⟨⟨Z602,(R Z4857 u72 72),Z602,Z602⟩,⟨Z1712,(R Z6228 u82 82),Z1712,Z1712⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7563 u24 24) u88 88),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3684⟩,⟨⟨(R u79 Z751 79),(R Z5061 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6556,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u127 Z3061 127),Z3886⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4232 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1177 u88 88),Z5607,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2345,(R Z6983 u94 94),Z2345,Z2345⟩,(R u127 Z3249 127)⟩,⟨⟨Z459,(R Z4648 u103 103),Z459,Z459⟩,⟨Z1452,(R (R Z5974 u24 24) u88 88),Z1452,Z1452⟩,⟨Z2594,(R (R Z7311 u24 24) u88 88),Z2594,Z2594⟩,Z3465⟩,⟨⟨(R u15 Z634 15),Z4920,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1846 100),(R (R Z6350 u24 24) u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2912,Z7650,Z2912,Z2912⟩,Z3756⟩,⟨⟨(R u79 Z785 79),Z5147,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2167,Z6669,Z2167,Z2167⟩,Z3095,(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z963,(R Z5246 u20 20),Z963,Z963⟩,⟨Z2188,(R Z6762 u82 82),Z2188,Z2188⟩,Z3124⟩,⟨⟨(R u65 Z238 65),Z4362,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5706 u120 120),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z7123 u94 94),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,(R u63 Z3271 63)⟩,⟨⟨Z507,(R Z4724 u120 120),Z507,Z507⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6088,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2682,(R (R Z7507 u24 24) u88 88),Z2682,Z2682⟩,Z3582⟩,⟨⟨Z694,Z4991,Z694,Z694⟩,⟨Z1891,(R (R Z6396 u24 24) u88 88),Z1891,Z1891⟩,(R (R Z2988 u26 26) u42 42),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4116,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R (R Z5295 u20 20) u42 42) u120 120),Z1023,Z1023⟩,⟨Z2241,(R Z6901 u82 82),Z2241,Z2241⟩,Z3177⟩,⟨⟨(R u15 Z318 15),Z4472,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1392,(R (R Z5822 u42 42) u103 103),Z1392,Z1392⟩,⟨(R u113 Z2528 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3327⟩,⟨⟨Z562,(R (R (R Z4777 u20 20) u42 42) u72 72),Z562,Z562⟩,⟨(R Z1655 u94 94),(R Z6176 u82 82),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2732 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3639⟩,⟨⟨(R u15 Z728 15),(R Z5040 u42 42),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6496 u94 94),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3012,Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4180 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1086 22),Z5462,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2291 u112 112),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z2291 u112 112),(R Z2291 u112 112)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u1 Z424 1),Z4536,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1430,(R Z5867 u120 120),Z1430,Z1430⟩,⟨(R u49 Z2545 49),(R Z7256 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3420⟩,⟨⟨Z608,(R (R Z4887 u42 42) u72 72),Z608,Z608⟩,⟨(R (R Z1736 u36 36) u42 42),Z6244,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2814 63),(R Z7583 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩,⟨⟨(R u79 Z757 79),(R Z5067 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2107 u42 42),Z6580,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3071,Z3970⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4246 u20 20),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1235,(R Z5637 u42 42),Z1235,Z1235⟩,⟨(R u48 Z2352 48),(R Z7044 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4656 u42 42),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1491,Z5996,Z1491,Z1491⟩,⟨(R u49 Z2608 49),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3495⟩,⟨⟨(R u79 Z648 79),(R (R Z4929 u20 20) u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2929 49),(R Z7688 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5173 u42 42),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2171,Z6688,Z2171,Z2171⟩,Z3100,(R (R Z4020 u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4030 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5184 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2176,(R (R Z6717 u24 24) u88 88),Z2176,Z2176⟩,Z3110⟩,⟨⟨(R u100 Z187 100),Z4322,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u90 Z1265 90),Z5652,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2380,Z7078,Z2380,Z2380⟩,(R u127 Z3258 127)⟩,⟨⟨(R u90 Z491 90),Z4676,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1499,(R Z6036 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2624 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3536⟩,⟨⟨(R u79 Z660 79),(R Z4935 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z6370 u24 24) u88 88),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2947 113),(R Z7706 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4076,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R (R Z5260 u20 20) u103 103),Z969,Z969⟩,⟨Z2198,(R (R Z6796 u24 24) u88 88),Z2198,Z2198⟩,(R u63 Z3138 63)⟩,⟨⟨(R u22 Z261 22),Z4426,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1355,(R Z5733 u42 42),Z1355,Z1355⟩,⟨(R u49 Z2509 49),(R Z7173 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z519 15),(R Z4738 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6114 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2693 100),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3614⟩,⟨⟨Z706,Z5006,Z706,Z706⟩,⟨(R u102 Z1906 102),Z6416,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u90 Z2995 90),Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,(R (R Z5304 u20 20) u120 120),Z1064,Z1064⟩,⟨(R u48 Z2261 48),(R Z6912 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3198⟩,⟨⟨Z354,Z4496,Z354,Z354⟩,⟨Z1404,(R Z5841 u42 42),Z1404,Z1404⟩,⟨(R u113 Z2533 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3359⟩,⟨⟨Z580,(R (R Z4783 u20 20) u72 72),Z580,Z580⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6192 u82 82) u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,(R (R Z7543 u24 24) u88 88),Z2750,Z2750⟩,Z3649⟩,⟨⟨(R u79 Z744 79),Z5046,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1969 102),(R Z6520 u94 94),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3042,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4204 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,(R (R Z5491 u42 42) u120 120),Z1129,Z1129⟩,⟨Z2304,(R (R Z6956 u24 24) u88 88),Z2304,Z2304⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z441 65),Z4552,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1435 90),Z5922,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2551 49),(R Z7267 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3452⟩,⟨⟨Z615,Z4910,Z615,Z615⟩,⟨Z1783,Z6272,Z1783,Z1783⟩,⟨(R u127 Z2847 127),(R Z7638 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3719⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5095 u42 42),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2130,Z6608,Z2130,Z2130⟩,Z3086,(R (R Z3982 u20 20) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4042 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z941 u20 20),(R (R Z5215 u20 20) u42 42),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2180,(R (R Z6734 u24 24) u88 88),Z2180,Z2180⟩,Z3115⟩,⟨⟨(R u1 Z213 1),(R Z4340 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1317 90),(R (R Z5680 u42 42) u103 103),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u102 Z2391 102),(R (R Z7090 u24 24) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u127 Z3263 127)⟩,⟨⟨Z498,Z4688,Z498,Z498⟩,⟨(R u22 Z1508 22),(R (R Z6048 u24 24) u88 88),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2635 113),(R Z7440 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3559⟩,⟨⟨Z686,(R Z4959 u42 42),Z686,Z686⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z6382 u24 24) u88 88),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2956 113),(R Z7724 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4096 u42 42),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1016,(R Z5267 u20 20),Z1016,Z1016⟩,⟨Z2205,Z6827,Z2205,Z2205⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4452,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1370,Z5741,Z1370,Z1370⟩,⟨(R u49 Z2515 49),(R Z7197 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3318⟩,⟨⟨(R u79 Z544 79),(R Z4749 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1627 u24 24),(R Z6128 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩,⟨⟨(R Z718 u94 94),(R (R Z5029 u42 42) u103 103),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6444,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3002,Z3848⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4148,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1074 u86 86),(R Z5312 u20 20),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2272,(R (R Z6932 u24 24) u88 88),Z2272,Z2272⟩,Z3203⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4508,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1422 90),(R Z5846 u42 42),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2537 113),(R Z7234 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3397⟩,⟨⟨Z588,(R Z4836 u72 72),Z588,Z588⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6212 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),(R (R Z7559 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3666⟩,⟨⟨(R u79 Z748 79),(R Z5055 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1990,Z6540,Z1990,Z1990⟩,(R u127 Z3051 127),Z3881⟩⟩,⟨⟨⟨Z146,(R (R Z4224 u20 20) u103 103),Z146,Z146⟩,⟨(R Z1154 u24 24),Z5508,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2342,(R Z6971 u94 94),Z2342,Z2342⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4638 u103 103) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1440,(R Z5962 u82 82),Z1440,Z1440⟩,⟨(R u113 Z2572 113),(R Z7289 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3462⟩,⟨⟨(R u15 Z621 15),Z4916,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1799 100),(R (R Z6294 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7642 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3735⟩,⟨⟨(R u15 Z766 15),Z5137,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2135,Z6656,Z2135,Z2135⟩,Z3092,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,(R (R Z5240 u20 20) u42 42),Z952,Z952⟩,⟨Z2184,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2184,Z2184⟩,Z3121⟩,⟨⟨(R u65 Z227 65),Z4348,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5696,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R Z2397 u112 112),(R Z7119 u94 94),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u63 Z3268 63)⟩,⟨⟨Z503,Z4704,Z503,Z503⟩,⟨(R u22 Z1515 22),Z6072,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7496 u24 24) u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3575⟩,⟨⟨Z691,Z4985,Z691,Z691⟩,⟨(R u100 Z1868 100),(R (R Z6390 u24 24) u88 88),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2966,Z7767,Z2966,Z2966⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4110 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1020 u82 82),(R (R Z5291 u20 20) u103 103),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2237,(R (R Z6887 u24 24) u88 88),Z2237,Z2237⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z314 15),Z4464,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1388,(R (R Z5818 u42 42) u103 103),Z1388,Z1388⟩,⟨(R u113 Z2525 113),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3324⟩,⟨⟨(R u79 Z555 79),(R (R Z4761 u42 42) u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),Z6164,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2724,(R (R Z7526 u24 24) u88 88),Z2724,Z2724⟩,Z3633⟩,⟨⟨(R Z722 u94 94),(R Z5036 u42 42),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u102 Z1960 102),Z6464,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u90 Z3007 90),Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4168,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1083 22),(R Z5447 u42 42),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u100 Z2283 100),Z6941,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3220⟩,⟨⟨(R u1 Z414 1),(R Z4528 u42 42),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1426,Z5855,Z1426,Z1426⟩,⟨(R u49 Z2542 49),(R Z7251 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3413⟩,⟨⟨Z605,(R (R (R Z4876 u42 42) u72 72) u103 103),Z605,Z605⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6232 u82 82),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2806,(R (R Z7564 u24 24) u88 88),Z2806,Z2806⟩,Z3686⟩,⟨⟨(R u79 Z752 79),(R Z5062 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2083,Z6564,Z2083,Z2083⟩,(R u127 Z3062 127),Z3902⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4236 u20 20),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1179 u88 88),(R Z5631 u103 103),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,(R Z6986 u94 94),Z2347,Z2347⟩,(R u127 Z3250 127)⟩,⟨⟨Z460,(R Z4652 u42 42),Z460,Z460⟩,⟨Z1457,(R (R Z5976 u24 24) u88 88),Z1457,Z1457⟩,⟨(R u49 Z2595 49),(R (R Z7315 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3467⟩,⟨⟨(R u79 Z645 79),(R Z4924 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1847 100),(R (R Z6352 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2920 49),Z7655,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3758⟩,⟨⟨(R u79 Z787 79),(R (R Z5165 u42 42) u103 103),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2168,Z6672,Z2168,Z2168⟩,Z3096,(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R Z5247 u20 20),Z964,Z964⟩,⟨Z2189,(R (R Z6779 u24 24) u88 88),Z2189,Z2189⟩,(R u63 Z3125 63)⟩,⟨⟨(R u65 Z239 65),Z4364,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5725 u42 42) u103 103),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R Z7124 u94 94),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z512,(R Z4728 u120 120),Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6100,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2683 100),(R (R Z7509 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3589⟩,⟨⟨Z695,(R Z4995 u42 42),Z695,Z695⟩,⟨(R Z1893 u38 38),(R (R Z6398 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z2989 u26 26) u42 42),Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4120,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1025 22),(R (R Z5296 u20 20) u42 42),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2242,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2242,Z2242⟩,Z3194⟩,⟨⟨(R u15 Z320 15),(R Z4482 u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,(R Z5826 u103 103),Z1393,Z1393⟩,⟨(R u113 Z2529 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3328⟩,⟨⟨Z565,(R (R Z4778 u20 20) u72 72),Z565,Z565⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R (R Z6178 u24 24) u82 82) u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2733 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3641⟩,⟨⟨(R u15 Z732 15),(R Z5041 u42 42),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6497 u94 94),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3018,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4184,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1093 22),(R (R Z5481 u42 42) u103 103),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2295,(R (R Z6949 u24 24) u88 88),Z2295,Z2295⟩,(R Z3227 u94 94)⟩,⟨⟨(R u1 Z426 1),(R Z4542 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1431 90),Z5868,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2546 49),(R Z7257 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3432⟩,⟨⟨Z611,(R (R Z4888 u42 42) u72 72),Z611,Z611⟩,⟨(R (R Z1737 u38 38) u42 42),Z6248,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2815 63),Z7623,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩,⟨⟨Z758,(R (R Z5070 u20 20) u120 120),Z758,Z758⟩,⟨(R Z2108 u42 42),Z6584,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3079,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4248 u20 20),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1259 u26 26),Z5641,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2358,(R Z7047 u82 82),Z2358,Z2358⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4662 u42 42) u120 120),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1494 u94 94),Z6000,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2610 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3496⟩,⟨⟨(R u79 Z656 79),(R (R Z4930 u20 20) u42 42),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2932 49),(R Z7691 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5175 u42 42) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2172,Z6712,Z2172,Z2172⟩,Z3101,(R (R Z4022 u42 42) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4032 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5185,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2177,Z6719,Z2177,Z2177⟩,Z3111⟩,⟨⟨(R Z188 u72 72),Z4324,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u90 Z1267 90),(R Z5656 u42 42),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2381,(R (R Z7083 u24 24) u88 88),Z2381,Z2381⟩,(R u127 Z3259 127)⟩,⟨⟨Z492,(R Z4682 u120 120),Z492,Z492⟩,⟨(R u22 Z1502 22),Z6040,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2632 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3538⟩,⟨⟨Z671,(R Z4936 u20 20),Z671,Z671⟩,⟨(R u100 Z1858 100),(R (R Z6372 u24 24) u88 88),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2952 113),(R Z7708 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,(R (R Z5261 u20 20) u42 42),Z1004,Z1004⟩,⟨Z2199,(R (R Z6801 u24 24) u88 88),Z2199,Z2199⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z269 u38 38),Z4428,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1364,(R (R Z5735 u42 42) u120 120),Z1364,Z1364⟩,⟨(R u49 Z2510 49),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z531 15),(R Z4740 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6116 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2695 u120 120),(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3615⟩,⟨⟨Z708,(R Z5009 u120 120),Z708,Z708⟩,⟨(R Z1923 u103 103),Z6428,(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z2997,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4142,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u86 86),(R Z5305 u20 20),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6913 u82 82),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3199⟩,⟨⟨Z364,(R Z4502 u120 120),Z364,Z364⟩,⟨Z1413,(R Z5842 u42 42),Z1413,Z1413⟩,⟨(R u113 Z2534 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨Z581,(R (R Z4806 u42 42) u72 72),Z581,Z581⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6196 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,(R (R Z7552 u24 24) u88 88),Z2753,Z2753⟩,Z3651⟩,⟨⟨(R u79 Z745 79),Z5049,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1970 102),(R Z6528 u94 94),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u127 Z3045 127),Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4206 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R Z5492 u42 42),Z1148,Z1148⟩,⟨Z2313,(R (R Z6957 u24 24) u88 88),Z2313,Z2313⟩,(R u63 Z3236 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z4624 u42 42) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1436 90),Z5934,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2568 113),(R Z7278 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3456⟩,⟨⟨Z616,(R Z4913 u103 103),Z616,Z616⟩,⟨(R Z1787 u36 36),Z6276,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2850 127),(R Z7639 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3726⟩,⟨⟨(R u15 Z763 15),(R Z5120 u42 42),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2131,Z6612,Z2131,Z2131⟩,Z3087,(R (R Z3984 u20 20) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z948,(R Z5235 u20 20),Z948,Z948⟩,⟨Z2181,(R Z6737 u94 94),Z2181,Z2181⟩,Z3118⟩,⟨⟨(R u65 Z221 65),(R Z4341 u42 42),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1318 90),(R Z5688 u42 42),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u102 Z2392 102),(R (R Z7091 u24 24) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u90 Z499 90),Z4692,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u22 Z1509 22),Z6052,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2636 113),Z7484,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3560⟩,⟨⟨Z688,Z4960,Z688,Z688⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z6384 u24 24) u88 88),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2958 113),(R Z7726 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4098,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5285 u20 20) u42 42) u103 103),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2212 u47 47),Z6844,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 Z3154 127)⟩,⟨⟨Z300,(R Z4458 u120 120),Z300,Z300⟩,⟨Z1375,(R Z5750 u120 120),Z1375,Z1375⟩,⟨(R u49 Z2518 49),(R Z7198 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3319⟩,⟨⟨(R u79 Z545 79),(R Z4750 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1628 u24 24),Z6132,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2712 49),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3619⟩,⟨⟨Z719,(R Z5030 u103 103),Z719,Z719⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6448,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3003,Z3849⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4160 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,Z5432,Z1075,Z1075⟩,⟨(R u100 Z2276 100),(R Z6935 u94 94),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3208⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4510,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1423 90),(R (R Z5850 u42 42) u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2538 113),(R Z7236 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3399⟩,⟨⟨Z590,(R (R Z4842 u42 42) u72 72),Z590,Z590⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6216 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2787 102),(R (R Z7560 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3668⟩,⟨⟨(R u79 Z749 79),Z5056,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1996,Z6548,Z1996,Z1996⟩,(R u127 Z3056 127),Z3884⟩⟩,⟨⟨⟨Z152,(R (R Z4228 u20 20) u42 42),Z152,Z152⟩,⟨Z1168,(R Z5601 u42 42),Z1168,Z1168⟩,⟨Z2343,Z6977,Z2343,Z2343⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z4640 u103 103) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1445,(R Z5964 u82 82),Z1445,Z1445⟩,⟨(R u113 Z2573 113),(R Z7291 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3463⟩,⟨⟨(R u15 Z622 15),(R Z4918 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1817 u103 103),(R (R Z6296 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7647,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3739⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5141 u42 42),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2165,Z6660,Z2165,Z2165⟩,Z3093,(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4054 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,(R (R Z5244 u20 20) u120 120),Z960,Z960⟩,⟨Z2186,(R (R Z6753 u82 82) u94 94),Z2186,Z2186⟩,Z3122⟩,⟨⟨(R u65 Z232 65),Z4352,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5699 u120 120),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7120 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u90 Z504 90),Z4708,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1516,Z6080,Z1516,Z1516⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R (R Z7501 u24 24) u88 88) u94 94),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3578⟩,⟨⟨Z692,(R Z4988 u120 120),Z692,Z692⟩,⟨Z1871,(R (R Z6392 u24 24) u88 88),Z1871,Z1871⟩,Z2976,Z3808⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4112 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1021 u88 88),(R (R Z5292 u20 20) u42 42),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2238,Z6889,Z2238,Z2238⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z315 15),Z4468,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1389,(R (R (R Z5820 u42 42) u103 103) u120 120),Z1389,Z1389⟩,⟨(R u113 Z2526 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3325⟩,⟨⟨(R u79 Z556 79),(R (R Z4773 u20 20) u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z6168,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2727 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3635⟩,⟨⟨(R Z723 u94 94),(R Z5037 u42 42),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6476,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u90 Z3009 90),Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4172,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1084 22),Z5453,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2284,Z6942,Z2284,Z2284⟩,Z3224⟩,⟨⟨(R u1 Z415 1),Z4530,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1427,(R Z5860 u120 120),Z1427,Z1427⟩,⟨(R u49 Z2543 49),(R Z7252 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩,⟨⟨Z606,(R (R Z4884 u42 42) u72 72),Z606,Z606⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z6238 u24 24) u88 88),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2808 63),(R (R Z7565 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3688⟩,⟨⟨(R u79 Z753 79),(R (R Z5065 u20 20) u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2095,Z6568,Z2095,Z2095⟩,(R u127 Z3063 127),Z3930⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4242 u20 20) u120 120),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1180 u88 88),(R (R Z5635 u42 42) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2348,(R Z6988 u94 94),Z2348,Z2348⟩,(R u127 Z3251 127)⟩,⟨⟨Z470,(R Z4653 u42 42),Z470,Z470⟩,⟨Z1470,Z5980,Z1470,Z1470⟩,⟨(R u49 Z2597 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3489⟩,⟨⟨(R u79 Z646 79),(R Z4925 u20 20),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1848 100),(R (R Z6354 u24 24) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2921 49),Z7679,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3759⟩,⟨⟨(R u79 Z790 79),(R Z5170 u103 103),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2169,Z6676,Z2169,Z2169⟩,Z3097,(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4070,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z965,(R (R Z5255 u20 20) u120 120),Z965,Z965⟩,⟨Z2191,(R Z6782 u94 94),Z2191,Z2191⟩,(R u63 Z3127 63)⟩,⟨⟨Z244,Z4366,Z244,Z244⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5726 u103 103),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z7147,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z513 15),Z4732,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2687 100),(R (R Z7510 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3595⟩,⟨⟨Z696,Z4996,Z696,Z696⟩,⟨(R Z1894 u38 38),(R (R Z6400 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z2990 u26 26) u42 42),Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4124 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1026 22),(R (R Z5297 u20 20) u42 42),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u48 Z2248 48),(R (R Z6906 u82 82) u94 94),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3195⟩,⟨⟨(R u79 Z340 79),(R Z4486 u42 42),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R Z5837 u103 103),Z1394,Z1394⟩,⟨(R u113 Z2530 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3352⟩,⟨⟨Z569,(R (R Z4779 u20 20) u72 72),Z569,Z569⟩,⟨(R Z1657 u88 88),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2739 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3642⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5042,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6500 u94 94),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u63 Z3024 63),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4188,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1094 22),(R Z5486 u103 103),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2300,(R (R Z6950 u24 24) u88 88),Z2300,Z2300⟩,(R Z3228 u94 94)⟩,⟨⟨Z429,(R Z4544 u120 120),Z429,Z429⟩,⟨(R u90 Z1432 90),(R Z5872 u120 120),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2547 49),(R Z7259 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3434⟩,⟨⟨Z612,(R Z4903 u72 72),Z612,Z612⟩,⟨(R u102 (R u100 Z1749 100) 102),Z6256,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u63 Z2820 63),(R Z7633 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3704⟩,⟨⟨(R u15 Z759 15),(R Z5071 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2110,Z6588,Z2110,Z2110⟩,Z3082,(R Z3976 u72 72)⟩⟩,⟨⟨⟨Z181,(R Z4252 u20 20),Z181,Z181⟩,⟨(R Z1260 u26 26),Z5645,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u48 Z2364 48),(R Z7048 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4664 u42 42) u120 120),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1495 u94 94),Z6008,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2621 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3498⟩,⟨⟨(R u79 Z657 79),(R Z4931 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1853 100),(R (R Z6362 u24 24) u88 88),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2940 113),(R Z7693 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5176 u42 42),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2173,Z6713,Z2173,Z2173⟩,Z3106,(R (R Z4024 u42 42) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4038 u72 72) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z5191 u120 120),Z917,Z917⟩,⟨Z2178,(R Z6720 u94 94),Z2178,Z2178⟩,Z3112⟩,⟨⟨(R u1 Z200 1),Z4326,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1268 90),Z5661,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2382 102),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u90 Z495 90),(R Z4684 u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1503,Z6042,Z1503,Z1503⟩,⟨(R u113 Z2633 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3543⟩,⟨⟨Z679,Z4953,Z679,Z679⟩,⟨(R u100 Z1859 100),(R (R Z6378 u24 24) u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2953 113),(R Z7719 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4080,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(R (R Z5265 u20 20) u120 120),Z1005,Z1005⟩,⟨Z2203,(R (R Z6802 u24 24) u88 88),Z2203,Z2203⟩,(R u127 Z3151 127)⟩,⟨⟨(R u102 Z282 102),(R Z4444 u42 42),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1366,(R Z5736 u42 42),Z1366,Z1366⟩,⟨(R u49 Z2511 49),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R u79 Z539 79),(R (R Z4744 u42 42) u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6120,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2700,Z2700⟩,Z3616⟩,⟨⟨Z712,Z5010,Z712,Z712⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6432,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u90 Z2998 90),Z3842⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4144,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1071 u86 86),(R (R Z5310 u20 20) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u100 Z2270 100),Z6917,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3200⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4504 u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5844 u42 42) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2535 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩,⟨⟨Z585,(R Z4827 u72 72),Z585,Z585⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6200 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u22 Z2766 22),(R (R Z7557 u24 24) u88 88),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3661⟩,⟨⟨(R u79 Z746 79),Z5050,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1975 102),(R Z6532 u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u127 Z3049 127),Z3879⟩⟩,⟨⟨⟨Z139,(R Z4210 u20 20),Z139,Z139⟩,⟨(R Z1150 u24 24),(R Z5493 u42 42),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2318 u47 47),(R (R Z6958 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z447 65),(R Z4628 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1438,Z5950,Z1438,Z1438⟩,⟨(R u113 Z2569 113),(R Z7283 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3458⟩,⟨⟨Z617,(R Z4914 u42 42),Z617,Z617⟩,⟨(R Z1788 u36 36),Z6280,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7640 u94 94),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3729⟩,⟨⟨(R u15 Z764 15),Z5127,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2133,Z6616,Z2133,Z2133⟩,Z3088,(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4046 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z949,(R Z5236 u20 20),Z949,Z949⟩,⟨Z2182,Z6746,Z2182,Z2182⟩,Z3119⟩,⟨⟨(R u65 Z225 65),(R Z4343 u42 42),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1324 90),(R (R Z5690 u42 42) u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2393,(R (R Z7093 u24 24) u88 88),Z2393,Z2393⟩,(R u63 Z3266 63)⟩,⟨⟨(R u90 Z501 90),(R Z4698 u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1510,Z6064,Z1510,Z1510⟩,⟨Z2647,(R (R (R Z7490 u24 24) u88 88) u94 94),Z2647,Z2647⟩,Z3561⟩,⟨⟨Z689,Z4964,Z689,Z689⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z6386 u24 24) u88 88),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2961,(R Z7731 u94 94),Z2961,Z2961⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5286 u20 20) u103 103),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2214 u47 47),Z6846,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z308 15),(R Z4460 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,Z5752,Z1376,Z1376⟩,⟨(R u49 Z2520 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3320⟩,⟨⟨(R u79 Z550 79),(R (R Z4751 u20 20) u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,Z6136,Z1629,Z1629⟩,⟨(R u49 Z2717 49),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3620⟩,⟨⟨(R Z720 u94 94),(R Z5034 u103 103),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u102 Z1956 102),Z6456,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u90 Z3004 90),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4162 u42 42),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1081 22),(R Z5436 u42 42),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u100 Z2277 100),Z6937,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3214⟩,⟨⟨Z406,Z4512,Z406,Z406⟩,⟨(R u90 Z1424 90),(R (R Z5851 u42 42) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2540 113),(R (R Z7244 u82 82) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3403⟩,⟨⟨Z599,(R (R Z4852 u42 42) u72 72),Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6220 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2796 102),(R (R Z7562 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3680⟩,⟨⟨(R u79 Z750 79),(R Z5060 u20 20),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6552,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u127 Z3057 127),Z3885⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4230 u20 20),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1176 u88 88),(R Z5605 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2344,(R Z6982 u94 94),Z2344,Z2344⟩,(R u127 Z3248 127)⟩,⟨⟨Z455,(R Z4644 u103 103),Z455,Z455⟩,⟨Z1447,Z5968,Z1447,Z1447⟩,⟨(R Z2593 u82 82),(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3464⟩,⟨⟨(R u15 Z632 15),Z4919,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6332,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7648,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3745⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5146,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2166,Z6668,Z2166,Z2166⟩,Z3094,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R Z5245 u20 20),Z961,Z961⟩,⟨Z2187,(R Z6760 u82 82),Z2187,Z2187⟩,Z3123⟩,⟨⟨(R u65 Z237 65),(R Z4360 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5701,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7122 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u90 Z505 90),(R Z4722 u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u22 Z1520 22),Z6084,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u100 Z2681 100),(R (R Z7502 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3579⟩,⟨⟨Z693,Z4989,Z693,Z693⟩,⟨Z1885,(R (R Z6394 u24 24) u88 88),Z1885,Z1885⟩,(R Z2986 u42 42),Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4114,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5293 u20 20) u42 42),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2240,Z6896,Z2240,Z2240⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z317 15),Z4470,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1390,(R (R Z5821 u42 42) u103 103),Z1390,Z1390⟩,⟨(R u113 Z2527 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3326⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4776 u20 20) u72 72) u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6172 u82 82),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2731 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3637⟩,⟨⟨(R u15 Z726 15),(R (R Z5039 u42 42) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6492,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u90 Z3010 90),Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4178 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1085 22),(R Z5457 u42 42),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u100 Z2288 100),(R (R Z6947 u24 24) u88 88),(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u1 Z421 1),Z4532,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1429,Z5862,Z1429,Z1429⟩,⟨(R u49 Z2544 49),(R Z7254 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3418⟩,⟨⟨Z607,(R (R (R Z4886 u42 42) u72 72) u120 120),Z607,Z607⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6240 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2811 63),(R (R Z7566 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3697⟩,⟨⟨(R u79 Z755 79),(R (R Z5066 u20 20) u42 42),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2096,Z6572,Z2096,Z2096⟩,Z3068,Z3954⟩⟩,⟨⟨⟨Z175,(R (R Z4244 u20 20) u120 120),Z175,Z175⟩,⟨Z1181,(R Z5636 u42 42),Z1181,Z1181⟩,⟨(R u48 Z2351 48),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4654 u42 42),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1471,Z5992,Z1471,Z1471⟩,⟨(R u49 Z2598 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3493⟩,⟨⟨(R u79 Z647 79),(R Z4926 u20 20),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z6356 u24 24) u88 88),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2926 49),Z7680,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3760⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R Z5172 u42 42),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z2170,Z6684,Z2170,Z2170⟩,Z3099,(R (R Z4018 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4072,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,(R Z5256 u20 20),Z966,Z966⟩,⟨Z2192,(R (R Z6794 u24 24) u88 88),Z2192,Z2192⟩,(R u63 Z3128 63)⟩,⟨⟨Z247,Z4368,Z247,Z247⟩,⟨Z1341,(R Z5731 u103 103),Z1341,Z1341⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z7158,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u15 Z517 15),(R Z4733 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6108,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2688,(R (R Z7511 u24 24) u88 88),Z2688,Z2688⟩,Z3596⟩,⟨⟨Z697,Z5001,Z697,Z697⟩,⟨(R Z1896 u38 38),(R Z6408 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R (R Z2991 u26 26) u42 42),Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1027 22),(R (R Z5300 u20 20) u120 120),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u48 Z2249 48),(R Z6908 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3196⟩,⟨⟨(R u79 Z343 79),(R Z4488 u42 42),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,(R Z5838 u42 42),Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3353⟩,⟨⟨Z574,(R (R (R Z4781 u20 20) u72 72) u120 120),Z574,Z574⟩,⟨Z1659,(R Z6184 u82 82),Z1659,Z1659⟩,⟨(R u113 Z2744 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3645⟩,⟨⟨(R u79 Z742 79),(R Z5044 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6504 u94 94),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u63 Z3025 63),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4194 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1095 22),(R Z5488 u42 42),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2302,(R (R Z6954 u24 24) u88 88),Z2302,Z2302⟩,(R Z3229 u94 94)⟩,⟨⟨(R u65 Z434 65),Z4546,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1433 90),(R Z5886 u82 82),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2549 49),(R Z7264 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3437⟩,⟨⟨Z613,(R Z4904 u20 20),Z613,Z613⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6260,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u63 Z2821 63),(R Z7635 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3706⟩,⟨⟨(R u15 Z760 15),(R Z5072 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2112,Z6596,Z2112,Z2112⟩,Z3083,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4318,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u90 Z1262 90),(R Z5650 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z7071 u94 94),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u127 Z3256 127)⟩,⟨⟨Z486,(R Z4668 u42 42),Z486,Z486⟩,⟨(R Z1496 u94 94),Z6016,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2622 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3505⟩,⟨⟨(R u79 Z658 79),(R Z4932 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z6364 u24 24) u88 88),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2943 113),(R Z7697 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5177 u42 42),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2174,(R Z6714 u82 82),Z2174,Z2174⟩,Z3108,(R Z4026 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22925 ok22925)
