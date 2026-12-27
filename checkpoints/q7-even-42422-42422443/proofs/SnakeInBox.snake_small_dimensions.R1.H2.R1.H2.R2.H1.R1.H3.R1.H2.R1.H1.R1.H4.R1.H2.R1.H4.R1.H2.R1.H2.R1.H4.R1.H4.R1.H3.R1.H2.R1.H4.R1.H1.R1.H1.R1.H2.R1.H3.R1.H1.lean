import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105591) (lf 1098959680724140052) (lf 57349)) (node (lf 85837127663781805736280084) (lf 1080987065535823888) (lf 134148204101720) (lf 85837127663781805736280084)) (node (lf 17248526521) (lf 1008919579651063880) (lf 17248526521) (lf 17248526521)) (node (lf 942183) (lf 5460866824533992112136) (lf 942183) (lf 942183))) (node (node (lf 110510650499207) (lf 3440927) (lf 7453313361573549899818) (lf 110510650499207)) (node (lf 56628540153895) (lf 1008926173499703320) (lf 56628540153895) (lf 56628540153895)) (node (lf 127556839325832) (lf 1004396184787566604) (lf 127556839325832) (lf 127556839325832)) (node (lf 1080992019110461640) (lf 846751501300236296) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745239183) (lf 3178833) (lf 9002902918560800620594) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 123157382332456) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999912930287337614) (lf 122606955724842) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 7453250294686092181516) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 3506553) (lf 1098981670956695612) (lf 3691192343)) (node (lf 66524279136281) (lf 123159127375916) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691900403601495359512) (lf 7248535620) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66527500640313) (lf 6936723450620822208532) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1204359) (lf 2105597) (lf 7453250308979743342630) (lf 1204359)) (node (lf 8117414157133615939724) (lf 981868287690604568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926681079912863791333380) (lf 1135030265090900044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 6124985639985762959368) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033287691) (lf 3359023) (lf 93463857627178) (lf 5033287691)) (node (lf 1333122668064743462) (lf 1116978477548240924) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 129207314800843) (lf 1044957718492545036) (lf 129207314800843) (lf 129207314800843)) (node (lf 1126030764498567338) (lf 1044909887320522760) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 79724190736521) (lf 3277145) (lf 846777889579302968) (lf 79724190736521)) (node (lf 64324987412501) (lf 981894675969933352) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396716465226540187664) (lf 1044932977064665138) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16309182643) (lf 9002812825677532119052) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846103) (lf 3539327) (lf 111056043720772) (lf 48932092846103)) (node (lf 1116994424628740248) (lf 1008926174976098350) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8191345281055680184474) (lf 122609103142986) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 9002776801278559600660) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1105927) (lf 3350935) (lf 846767993974652966) (lf 1105927)) (node (lf 1826977) (lf 6641611576436974796824) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 1117015867520909402) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 747672309497905160) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3506487) (lf 1044928579018293290) (lf 42333143965709)) (node (lf 59927477723179) (lf 1008918477186629660) (lf 59927477723179) (lf 59927477723179)) (node (lf 42336231399437) (lf 81370236452884) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 1044909887320686600) (lf 7584211051) (lf 7584211051))) (node (node (lf 10134659219) (lf 3178857) (lf 101160975990840) (lf 10134659219)) (node (lf 12416622741) (lf 123159932780584) (lf 12416622741) (lf 12416622741)) (node (lf 8929206034056095482002) (lf 122607895412792) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662517) (lf 9002857861673805905932) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094446217) (lf 1117010363385823267) (lf 120953527566404) (lf 101715094446217)) (node (lf 846779546229620890) (lf 1008916279908171830) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853197) (lf 127558314950736) (lf 14832853197) (lf 14832853197)) (node (lf 68727732084845) (lf 8117396136133673811988) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 7305658333200028598407) (lf 3227925) (lf 1098969576328790054) (lf 7305658333200028598407)) (node (lf 15100813465) (lf 1008908581313396760) (lf 15100813465) (lf 15100813465)) (node (lf 48933166964745) (lf 74773166587912) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129453998121) (lf 6936777487219280986120) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 702640716170477700) (lf 3195205) (lf 7453331380370105925682) (lf 702640716170477700)) (node (lf 11745419407) (lf 113254932512808) (lf 11745419407) (lf 11745419407)) (node (lf 14765629642) (lf 122606687125542) (lf 14765629642) (lf 14765629642)) (node (lf 1974385) (lf 666609716570521612) (lf 1974385) (lf 1974385))) (node (node (lf 10182836931262867980292) (lf 3408241) (lf 103359999148092) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 918834384642424876) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 122608163848252) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 76971720179724) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 123154966347792) (lf 1098989367538090058) (lf 12550627475)) (node (lf 95509714816837451367415836) (lf 9298059835337991585850) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 778331) (lf 7248535640) (lf 778331) (lf 778331)) (node (lf 1153060609606975676) (lf 81369766592532) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 548869) (lf 2056431) (lf 990873288056700948) (lf 548869)) (node (lf 121506572230797) (lf 7379400274593406222360) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105529) (lf 1080987069293920328) (lf 2105529) (lf 2105529)) (node (lf 942115) (lf 6789032397843495747592) (lf 942115) (lf 942115))) (node (node (lf 110511187370117) (lf 3211559) (lf 828755797172748330) (lf 110511187370117)) (node (lf 88859811120682653817520134) (lf 9150666008041444212760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081278475) (lf 1004406080392364044) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925227) (lf 7748479262460251439112) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3293521) (lf 990889780731052082) (lf 11745222791)) (node (lf 133603213615283) (lf 918834384642424872) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843434573) (lf 1099000916034355242) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852679219) (lf 765688909715030028) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 3375485) (lf 1098981670956761148) (lf 10268893319)) (node (lf 66524279021593) (lf 123159932780588) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608357357961290) (lf 122608834707526) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554793) (lf 9002758786880050085908) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 872488965) (lf 17248952545) (lf 765703203366191142) (lf 872488965)) (node (lf 778273) (lf 1134990677302902808) (lf 778273) (lf 778273)) (node (lf 47834058006599) (lf 1008923978100293710) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 6936642379230459625480) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3506479) (lf 1044928579018194986) (lf 11476770955)) (node (lf 32438613270539) (lf 9150368772665060474908) (lf 32438613270539) (lf 32438613270539)) (node (lf 8634058124478226456770) (lf 1099000914021089292) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68726792478765) (lf 891787498916200456) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731940489) (lf 3440987) (lf 846777892263657528) (lf 9731940489)) (node (lf 64325524299797) (lf 1135017065582231592) (lf 64325524299797) (lf 64325524299797)) (node (lf 50033618214931) (lf 1004406083345154104) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329415221) (lf 7453313345080875483148) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 48929945329673) (lf 123158389784600) (lf 1098989367538040900) (lf 48929945329673)) (node (lf 32439015923739) (lf 9150485879449511854132) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 1044957722653294666) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 7453286327881157722132) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2617368583) (lf 3293449) (lf 846767996659007526) (lf 2617368583)) (node (lf 1237135) (lf 9150368770466037219352) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 1135043460572610680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 6567806576947399835656) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3359035) (lf 93465736839210) (lf 81000833945388945089052676)) (node (lf 1351139264859291660) (lf 1008923974744850460) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51132727140421) (lf 122605479329812) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 9003001974662858768392) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3309929) (lf 945857082723811384) (lf 12013723795)) (node (lf 16443220149) (lf 138553498501160) (lf 16443220149) (lf 16443220149)) (node (lf 16443482261) (lf 1004413780195098684) (lf 16443482261) (lf 16443482261)) (node (lf 136905641205941) (lf 945832893065232396) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 828750302635278484) (lf 1008889889078575120) (lf 134148204101700) (lf 828750302635278484)) (node (lf 1126002723126591642) (lf 1008923976489680950) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 134148203995216) (lf 15101305037) (lf 15101305037)) (node (lf 68727329366109) (lf 846758098370002964) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 22541666164741) (lf 3375385) (lf 1044926380263669798) (lf 22541666164741)) (node (lf 319523) (lf 1008916277894905880) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 74773166686216) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 8560090965708674318344) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918820095354028164) (lf 3342661) (lf 8560136024794692288562) (lf 918820095354028164)) (node (lf 1433745) (lf 136347495268392) (lf 1433745) (lf 1433745)) (node (lf 14765629580) (lf 122606687289382) (lf 14765629580) (lf 14765629580)) (node (lf 70926084186217) (lf 6272640659568023879692) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268876947) (lf 3506545) (lf 1098981670956597308) (lf 10268876947)) (node (lf 135801968320663) (lf 900822184887795756) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 111057050353732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 1098955282677628940) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 1008901983706660880) (lf 1098989367538319434) (lf 14698373275)) (node (lf 16980091067) (lf 1008926175781404730) (lf 16980091067) (lf 16980091067)) (node (lf 1827035) (lf 1044956066809110620) (lf 1827035) (lf 1827035)) (node (lf 1153060609204125884) (lf 1098959680724041748) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 286731) (lf 1958111) (lf 8560280123490093989908) (lf 286731)) (node (lf 121506840682637) (lf 9297861658262689251352) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 9298239987019668127816) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 7453115184498247565320) (lf 1990885) (lf 1990885))) (node (node (lf 900803497552822404) (lf 3375401) (lf 7453331375972059414570) (lf 900803497552822404)) (node (lf 126455515504774) (lf 783712100156768284) (lf 126455515504774) (lf 126455515504774)) (node (lf 99740291179273090748661770) (lf 1004411577950584844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 846751503984590856) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 3277139) (lf 97863783350322) (lf 1187857)) (node (lf 1089971177462849682) (lf 900822184887795752) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62127843434513) (lf 122607492431922) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 801717704049704972) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 3473789) (lf 9003056046445689634876) (lf 14429642899)) (node (lf 101717107974297) (lf 1117024657037197356) (lf 101717107974297) (lf 101717107974297)) (node (lf 138003542139091) (lf 1004423676470984774) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 765693305077186580) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 801731999043043366) (lf 4630618117)) (node (lf 188431) (lf 900803493190008856) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 1135030265225117774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 7748299118475156291592) (lf 2007269) (lf 2007269))) (node (node (lf 11476885643) (lf 3227955) (lf 8560181056392919564330) (lf 11476885643)) (node (lf 90068884532267569981440010) (lf 9150422815860589019164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 1004403881905946644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722466349) (lf 909801897425715208) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 3277149) (lf 101160975892536) (lf 1204243)) (node (lf 12685058227) (lf 1117004865827602472) (lf 12685058227) (lf 12685058227)) (node (lf 12470512453668770955282) (lf 1004413779926663224) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 112434676557187077582389300) (lf 828739304498331660) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 48932092846089) (lf 138546787147820) (lf 127550328799300) (lf 48932092846089)) (node (lf 94905178124557991190806554) (lf 1008919578308886580) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567320846287716428) (lf 1099000918181838922) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 16980598971) (lf 801722104780570644) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 91265371242534) (lf 10134560903)) (node (lf 2214830105) (lf 7896017195049270280216) (lf 2214830105) (lf 2214830105)) (node (lf 44535120453701) (lf 1004379691844468744) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 7305676339897124077576) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136398098436) (lf 3506491) (lf 1098971775352274986) (lf 81000834017453136398098436)) (node (lf 61026049777679) (lf 9150666010240467468316) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132727140365) (lf 81371108728852) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194319) (lf 6124985642184786214924) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 3195245) (lf 101162318233656) (lf 14161436819)) (node (lf 1499191) (lf 900815587817930796) (lf 1499191) (lf 1499191)) (node (lf 16376283284) (lf 103360469073980) (lf 16376283284) (lf 16376283284)) (node (lf 16980549813) (lf 76973062258700) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 9150287701274697891856) (lf 1098987168514834502) (lf 1269787)) (node (lf 33539064438813) (lf 1135030263614505014) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890863261) (lf 1044950569250971730) (lf 123709890863261) (lf 123709890863261)) (node (lf 114852675792889672658419804) (lf 846758099712180244) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 40134926082057) (lf 3375389) (lf 801734196724121642) (lf 40134926082057)) (node (lf 1474692) (lf 1008918476918194200) (lf 1474692) (lf 1474692)) (node (lf 57730333810761) (lf 1004423672310235144) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404873) (lf 828737102790721544) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154255887) (lf 3260743) (lf 909824986230325298) (lf 3154255887)) (node (lf 16107552912) (lf 900815587817930792) (lf 16107552912) (lf 16107552912)) (node (lf 61028197556295) (lf 122606687453222) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242088) (lf 747674509326467084) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537345173) (lf 3277173) (lf 9002902924058358759484) (lf 10537345173)) (node (lf 1107986675685179542) (lf 123158724673580) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076798001593970114710) (lf 115455096930372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 1098955282677694476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537051025429) (lf 8855337954478412857360) (lf 120953527566416) (lf 33537051025429)) (node (lf 12685058205) (lf 9150666026733141884986) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564941984) (lf 1098999263142862940) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007735) (lf 8117477200926966628372) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1138821) (lf 8658034801) (lf 9003056024455457079316) (lf 1138821)) (node (lf 121508719730829) (lf 837753097467265048) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 1008923977966075980) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8117197971152999383048) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3309867) (lf 846770195682263082) (lf 1006739467)) (node (lf 57728185999399) (lf 918820090991149084) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813212455051) (lf 1004418175020449804) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943787) (lf 74772159954952) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3424599) (lf 9003001997752602951730) (lf 44531361882121)) (node (lf 31339638579221) (lf 123157785034792) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843385361) (lf 1004418177570586674) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 801717705391882252) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026202252887867526) (lf 3383707) (lf 108857557303364) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 1008916279371300910) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855819) (lf 122608834936902) (lf 138003407855819) (lf 138003407855819)) (node (lf 1121531563521933496) (lf 765693306419363860) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1122437) (lf 3260675) (lf 828753596270444582) (lf 1122437)) (node (lf 86441664369572614215221262) (lf 123155503218712) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 1080987070233444438) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274567) (lf 666607518889443336) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3375413) (lf 8560199070791429079082) (lf 1155085)) (node (lf 128654538793098) (lf 8855337961075482624028) (lf 128654538793098) (lf 128654538793098)) (node (lf 59928820162635) (lf 81370236354580) (lf 59928820162635) (lf 59928820162635)) (node (lf 110016382146554406048989228) (lf 1044909887320621064) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5570207763) (lf 3195235) (lf 891813887195267128) (lf 5570207763)) (node (lf 16443154611) (lf 1080977167783411752) (lf 16443154611) (lf 16443154611)) (node (lf 16309248211) (lf 122607895248952) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250566708) (lf 846753701128798220) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 84122774184073) (lf 1135019264605519907) (lf 127550328864836) (lf 84122774184073)) (node (lf 103916399583387) (lf 1117015864970772532) (lf 103916399583387) (lf 103916399583387)) (node (lf 1567320846287601692) (lf 14965997648) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 16846250171) (lf 7305739396888977145876) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355835527) (lf 3457297) (lf 909818391442309158) (lf 13355835527)) (node (lf 1319069) (lf 1008906382290108440) (lf 1319069) (lf 1319069)) (node (lf 48933703852103) (lf 1004403881100640264) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243881) (lf 8117333079141820743688) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 86321394720901) (lf 3326269) (lf 828760195219259442) (lf 86321394720901)) (node (lf 11142328850567594819598) (lf 100059182366760) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 1099000914557960212) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 6936642381429482881036) (lf 16040911055) (lf 16040911055))) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 1098979471933669432) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 837768490630152236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 1044938474622804028) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 909804095912099852) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 1116971880478474256) (lf 9003056051943247773766) (lf 10537361555)) (node (lf 68723570810925) (lf 7600959380553625829434) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353181) (lf 1099000918718709842) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245789) (lf 9002857866071852417044) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 79791760605869319544422404) (lf 3490077) (lf 801734199408476202) (lf 79791760605869319544422404)) (node (lf 15302295684) (lf 1008919576429838360) (lf 15302295684) (lf 15302295684)) (node (lf 128106595147913) (lf 1098953083654496264) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 828737104132898824) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301723143) (lf 3490125) (lf 1044932977064706098) (lf 5301723143)) (node (lf 63225878470707) (lf 1116988373152940072) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532717255) (lf 122606955561002) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132188991568) (lf 6567806579146423091212) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10537312389) (lf 3408249) (lf 9002920938456868274236) (lf 10537312389)) (node (lf 31339772813337) (lf 123158993141804) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426767385) (lf 120952655151172) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926621122665) (lf 1098955282677858316) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51129237020685) (lf 9150503874056812068880) (lf 134148204101712) (lf 51129237020685)) (node (lf 516155) (lf 1008918480139419720) (lf 516155) (lf 516155)) (node (lf 876645) (lf 1099005860212703327) (lf 876645) (lf 876645)) (node (lf 974943) (lf 81369766690836) (lf 974943) (lf 974943)))))) (node (node (node (node (node (lf 90117) (lf 2105583) (lf 8560235087493820203028) (lf 90117)) (node (lf 85837127663781805736280076) (lf 1117015862554853392) (lf 9003056064037875679324) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 8855365006862502707272) (lf 1548449) (lf 1548449)) (node (lf 843843) (lf 6124949611188743929864) (lf 843843) (lf 843843))) (node (node (lf 110511187370119) (lf 3490079) (lf 828755795293700138) (lf 110511187370119)) (node (lf 56628540137479) (lf 1080987066072694808) (lf 56628540137479) (lf 56628540137479)) (node (lf 15570903176) (lf 1004400582834143244) (lf 15570903176) (lf 15570903176)) (node (lf 1117020816129425608) (lf 7305757404690416893960) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13892722831) (lf 3211601) (lf 909824988512075826) (lf 13892722831)) (node (lf 102816619602099) (lf 1080962874132037672) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998050958) (lf 1004423674591936554) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986913395) (lf 765688907835981836) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838675991) (lf 3539321) (lf 990895278289256508) (lf 5838675991)) (node (lf 31339638497305) (lf 1080977167783411756) (lf 31339638497305) (lf 31339638497305)) (node (lf 1549304248486395928) (lf 14966161476) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 113643749955258445950943288) (lf 747678906567671828) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1204363) (lf 17249018097) (lf 765703201487142950) (lf 1204363)) (node (lf 8117414155484147122316) (lf 123155503185944) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940559313576148996) (lf 9150666036628746534988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 6272559592575707807752) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033517067) (lf 3408175) (lf 945849385739649066) (lf 5033517067)) (node (lf 1333122668064743432) (lf 1134992876326158364) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 120410416439435) (lf 76973062479884) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722712141) (lf 74774039003144) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731956877) (lf 3293529) (lf 846777890384609336) (lf 9731956877)) (node (lf 33538930286613) (lf 123158724673576) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396716465226405969936) (lf 1044957721042681906) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9224480056519836713138) (lf 6936804511016068513804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143619751945) (lf 79169333854224) (lf 111056580591684) (lf 18143619751945)) (node (lf 1531963) (lf 1117015864568119342) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 122609103208522) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 6789203541226405904404) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 846767994779959334) (lf 1006706695)) (node (lf 1269911) (lf 7379481339386699038744) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 1135030266030424154) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 747672310303211528) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3522871) (lf 93465736773674) (lf 42334217707533)) (node (lf 59926403964941) (lf 8855355975473992138780) (lf 59926403964941) (lf 59926403964941)) (node (lf 59929625469003) (lf 122605479264276) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 74774039166984) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 3211625) (lf 1044936275599687736) (lf 10403094675)) (node (lf 16443187381) (lf 1117012562409111592) (lf 16443187381) (lf 16443187381)) (node (lf 16443482323) (lf 1099000916973879352) (lf 16443482323) (lf 16443482323)) (node (lf 16980582645) (lf 891789696731480076) (lf 16980582645) (lf 16980582645))) (node (node (lf 101715631349897) (lf 123159933640794) (lf 1098999263142838340) (lf 101715631349897)) (node (lf 1126003273486450858) (lf 9150485880549023481910) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353243) (lf 7248412735) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084829) (lf 8560117993903508357140) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1122313) (lf 3277077) (lf 1044926379995103270) (lf 1122313)) (node (lf 1319057) (lf 8855274908481676066840) (lf 1319057) (lf 1319057)) (node (lf 57729259986953) (lf 122604673859592) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 801715505026449416) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7526974222789667537028) (lf 3227973) (lf 846774591849726002) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 119852807585832) (lf 16040452263) (lf 16040452263)) (node (lf 120960038027404) (lf 1004411579695415334) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856946281) (lf 8559955859918876213260) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182836931263069331460) (lf 3441009) (lf 990895278289092668) (lf 10182836931263069331460)) (node (lf 135802102669479) (lf 927841584031383596) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1099000917242314812) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 990868890010124300) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 1116971880478507024) (lf 111057922883658) (lf 14698111123)) (node (lf 11658900734476825231388) (lf 1008918479199895610) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 778327) (lf 14966161496) (lf 778327) (lf 778327)) (node (lf 9445872513900345000124) (lf 990873288056537108) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 90119) (lf 2056415) (lf 1044916484390453268) (lf 90119)) (node (lf 88521223348365) (lf 1008892088638734360) (lf 88521223348365) (lf 88521223348365)) (node (lf 2105505) (lf 1117015866312949832) (lf 2105505) (lf 2105505)) (node (lf 106994141370981130044981282) (lf 6936606350433440595976) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3260711) (lf 9002839863767970807850) (lf 110511187435657)) (node (lf 127005875364007) (lf 9298239960631389061144) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174300683) (lf 76970377863180) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449976939) (lf 846751502642413576) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706439) (lf 3162451) (lf 1044932977064804402) (lf 13892706439)) (node (lf 133603213631667) (lf 927841584031383592) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523155985) (lf 1004403883919212594) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986896947) (lf 9002776796880513089548) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282175639) (lf 3391869) (lf 8560280145480326545468) (lf 12282175639)) (node (lf 11511308765289750364200) (lf 131956428636204) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 104576584825608357357961242) (lf 1004418178912763974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 6567806583544469602324) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1409359877) (lf 2105585) (lf 6936777503711955402790) (lf 1409359877)) (node (lf 221207) (lf 783709901133545496) (lf 221207) (lf 221207)) (node (lf 56630687948871) (lf 1008926177123582030) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 666607516205088776) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3522863) (lf 93465736675370) (lf 13624254603)) (node (lf 58827831877675) (lf 7379508363183486566428) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 1004393986301149204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 59930564993069) (lf 8560181037701221892104) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10805715085) (lf 3490139) (lf 9002857885863061717048) (lf 10805715085)) (node (lf 11363716799950966136882) (lf 927853678659469352) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12470512453668972421186) (lf 101161445654584) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867109) (lf 828739302619283468) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 48932092846101) (lf 85764591607836) (lf 115454224498756) (lf 48932092846101)) (node (lf 67623924949035) (lf 9298059832039456702516) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605901) (lf 111057922941002) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 801722102901522452) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4764852231) (lf 3326217) (lf 9002857875967457067046) (lf 4764852231)) (node (lf 1826967) (lf 6715425574329711493144) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 9298276037806919712880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 6789167505832317108232) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 1098971775352111146) (lf 81000834017446539126980612)) (node (lf 11068532865973856059404) (lf 1008926173768138780) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162629) (lf 1004423673115541524) (lf 59928820162629) (lf 59928820162629)) (node (lf 110620845065368920025317422) (lf 1044909887589253128) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 3342697) (lf 945857084065988664) (lf 14161207443)) (node (lf 134702859460757) (lf 1117024657037197352) (lf 134702859460757) (lf 134702859460757)) (node (lf 16376365266) (lf 103359462236220) (lf 16376365266) (lf 16376365266)) (node (lf 16712114357) (lf 76971720081420) (lf 16712114357) (lf 16712114357))) (node (node (lf 828746454143238280) (lf 9150269686876188377104) (lf 108857557385286) (lf 828746454143238280)) (node (lf 1548349) (lf 1008926175512969270) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 134155384815696) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 7305757411287486660628) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 22541666230281) (lf 3408153) (lf 1098969576329019430) (lf 22541666230281)) (node (lf 352291) (lf 8855337958876459368472) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 1004418174752014344) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487591464) (lf 801715507710803976) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 918820095555379332) (lf 3162439) (lf 846774593728774194) (lf 918820095555379332)) (node (lf 1974447) (lf 138546786959400) (lf 1974447) (lf 1974447)) (node (lf 1695823) (lf 1004423674323501094) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 6789149493632830849036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537312403) (lf 3178869) (lf 891816085681651772) (lf 10537312403)) (node (lf 828762948696850582) (lf 918836583665713196) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999917328870719638) (lf 122609103093828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 990868890010189836) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 1008905282241593360) (lf 127550328864848) (lf 8043618171440365453450)) (node (lf 103916399665309) (lf 9150566947541339553850) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827031) (lf 1044957723861254236) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 891794097328144404) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 548875) (lf 1153058960071049438) (lf 990873289130475540) (lf 548875)) (node (lf 103914386137229) (lf 83565836828696) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 9298276015816687157320) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 630578719991365640) (lf 1876163) (lf 1876163))) (node (node (lf 900803498022609030) (lf 3424553) (lf 846770193803214890) (lf 900803498022609030)) (node (lf 126456052375686) (lf 810733698323644444) (lf 126456052375686) (lf 126456052375686)) (node (lf 99740291233316286277107722) (lf 1004413776973873164) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 9002857859474782650376) (lf 7181262891) (lf 7181262891))) (node (node (lf 9346855575561) (lf 3293523) (lf 1098976173398622258) (lf 9346855575561)) (node (lf 1089973376486105234) (lf 918836583665713192) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 62127843418185) (lf 1004411580500721714) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846332147) (lf 7305712370893166362636) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 3506557) (lf 1098981670956924988) (lf 12282159239)) (node (lf 136901614297269) (lf 1135039055815114796) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733439131) (lf 1044943972181205062) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284712) (lf 7453250299084138692628) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 801732000385220646) (lf 4630683653)) (node (lf 778263) (lf 918817891967926296) (lf 778263) (lf 778263)) (node (lf 98531217785703672605851654) (lf 9150666037728258162766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 666607517547266056) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3277107) (lf 891806191956049962) (lf 13624369291)) (node (lf 102816082649227) (lf 7527172387765978988572) (lf 102816082649227) (lf 102816082649227)) (node (lf 1679437) (lf 846758098034458644) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 909801898767892488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 3318163) (lf 1044936275599589432) (lf 1543675923)) (node (lf 103915996995733) (lf 1135019264605519912) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698602707) (lf 101161445752888) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250681396) (lf 9002839847275296391180) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 84626873552489231146975240) (lf 918833285130780707) (lf 7248412740) (lf 84626873552489231146975240)) (node (lf 103916399648939) (lf 1008923976355463220) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567303803656044572) (lf 115455096930384) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 16846315739) (lf 9002812830075578630164) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11208302727) (lf 3260685) (lf 1044926379994939430) (lf 11208302727)) (node (lf 2214830097) (lf 1008905282778464280) (lf 2214830097) (lf 2214830097)) (node (lf 48933166964805) (lf 1004384089891045384) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 7453250292487068925960) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720907) (lf 3522875) (lf 6936804531906789441586) (lf 86321394720907)) (node (lf 11142112669538808283150) (lf 9298275991627431346204) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162573) (lf 81371108990996) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194287) (lf 6272559594774731063308) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 1098979471933505592) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 918829986595848236) (lf 31339772796967) (lf 31339772796967)) (node (lf 134155184259220) (lf 122608163684412) (lf 134155184259220) (lf 134155184259220)) (node (lf 16443547829) (lf 1098955282677530636) (lf 16443547829) (lf 16443547829))) (node (node (lf 3959660571) (lf 79167790317584) (lf 1044943972181147718) (lf 3959660571)) (node (lf 68723570860077) (lf 9150666024534118629430) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218653) (lf 1044957723190165586) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 8117414150532183326740) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 79790579942186610048679940) (lf 3391773) (lf 7453286339975785627690) (lf 79790579942186610048679940)) (node (lf 1867956) (lf 8855355973274968883224) (lf 1867956) (lf 1867956)) (node (lf 48933703852041) (lf 1044909887320743944) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 7305739390291907379208) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5301739535) (lf 3162443) (lf 97861904138290) (lf 5301739535)) (node (lf 1466419) (lf 918829986595848232) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 1099000915765919782) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510992464) (lf 747674509863337996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516071190661) (lf 3309941) (lf 909830484191166524) (lf 99516071190661)) (node (lf 1107986125593821334) (lf 1080973869248479276) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882121) (lf 122609640030276) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 990868891083964428) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 7600977371862391160848) (lf 1098999263142838352) (lf 18143888187405)) (node (lf 16980091061) (lf 9298276008120105762874) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564941984) (lf 1099000919389798492) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007727) (lf 8560199058696801173524) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 1098959680724369428) (lf 1204357)) (node (lf 6936696433977169445004) (lf 900803493189976088) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728707) (lf 1008926176989364300) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 8559919828922833928200) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3326251) (lf 9002857878166480322602) (lf 2885787659)) (node (lf 57727112241161) (lf 927827290380107804) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314784459) (lf 122604942458892) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 945830694041976840) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035172900632860393480) (lf 3490135) (lf 1044932977333436466) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 1116994970222805032) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716465226540220488) (lf 122607492595762) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16577880243) (lf 8117369110137863028748) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 3408255) (lf 1044943972181000260) (lf 1253401)) (node (lf 16711622837) (lf 1008918478394589230) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 1098987168514957382) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315186360) (lf 8117333085738890510356) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 828753596807315494) (lf 10000375941)) (node (lf 1319067) (lf 1080947480969183256) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 1117015867252473942) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274535) (lf 9002677715489687502856) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3359031) (lf 909820590465564714) (lf 15944059559947)) (node (lf 128655344099466) (lf 9150485866255372320796) (lf 128655344099466) (lf 128655344099466)) (node (lf 44535388921869) (lf 122605479165972) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623630434348) (lf 74774039101448) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3422740499) (lf 3260771) (lf 909828285167910968) (lf 3422740499)) (node (lf 134702322573461) (lf 1117005965339246632) (lf 134702322573461) (lf 134702322573461)) (node (lf 14698569875) (lf 1004423675531460664) (lf 14698569875) (lf 14698569875)) (node (lf 16712114419) (lf 846753701665669132) (lf 16712114419) (lf 16712114419))) (node (node (lf 101715094462613) (lf 123159128334414) (lf 7248478276) (lf 101715094462613)) (node (lf 138001394393259) (lf 1135030263480287284) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305051) (lf 120952655151184) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 7453313349478921994260) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11208417415) (lf 3490065) (lf 91265371340838) (lf 11208417415)) (node (lf 15100813469) (lf 8855256894083166552088) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874311) (lf 846751500964691976) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 8560054936911655288840) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112709673787525) (lf 3350935) (lf 9002839868166017318962) (lf 112709673787525)) (node (lf 11745452199) (lf 102258474057768) (lf 11745452199) (lf 11745452199)) (node (lf 59929625468941) (lf 1004400584578973734) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 666609715228344332) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182728842672787832836) (lf 3211631) (lf 891816085010546748) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 900818886352863276) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254355) (lf 1044957721713770556) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986798647) (lf 909804096448970764) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361547) (lf 1134986279256391696) (lf 1098987168515063878) (lf 10537361547)) (node (lf 68723570810909) (lf 8043681238323460374586) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053652125) (lf 122610311200856) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224719069) (lf 909808493555908628) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 79791760605869320014209030) (lf 3522845) (lf 9002812842170206535722) (lf 79791760605869320014209030)) (node (lf 1368103) (lf 8855364980474223640600) (lf 1368103) (lf 1368103)) (node (lf 15570903238) (lf 1099000913752653832) (lf 15570903238) (lf 15570903238)) (node (lf 136905372803273) (lf 8560117987306438590472) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5301985295) (lf 3359055) (lf 97863783186482) (lf 5301985295)) (node (lf 92484965266054652776169490) (lf 819754091852234792) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 93464864358442) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194345) (lf 6789167508031340363788) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147990677) (lf 3424633) (lf 990895278289190972) (lf 12147990677)) (node (lf 66524279136309) (lf 1080976068271767596) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248486510664) (lf 122610311200836) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 66528306077785) (lf 6272640663966070390804) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 51131384569877) (lf 1008919575892967440) (lf 1098999263142838360) (lf 51131384569877)) (node (lf 516151) (lf 8855355999663247949896) (lf 516151) (lf 516151)) (node (lf 942181) (lf 1099005867393450088) (lf 942181) (lf 942181)) (node (lf 909407) (lf 990873288056635412) (lf 909407) (lf 909407)))))) (node (node (node (node (node (lf 155653) (lf 2105567) (lf 945837292856688660) (lf 155653)) (node (lf 86322065875085) (lf 702645107438092312) (lf 1098999263142969436) (lf 86322065875085)) (node (lf 2105533) (lf 1008923977697640520) (lf 2105533) (lf 2105533)) (node (lf 942187) (lf 6272523563778688778248) (lf 942187) (lf 942187))) (node (node (lf 84122371432581) (lf 3522847) (lf 828755795830571050) (lf 84122371432581)) (node (lf 88859811120685952419553314) (lf 1117015863091724312) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 1004403881369075724) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465800) (lf 7453331357280361742344) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11745222795) (lf 3244369) (lf 9002920932959310135346) (lf 11745222795)) (node (lf 100617462112403) (lf 1135006070465789992) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998018190) (lf 1044957720505810986) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255348851) (lf 765688908372852748) (lf 8255348851) (lf 8255348851))) (node (node (lf 5838921751) (lf 3187075) (lf 1044938474623008828) (lf 5838921751)) (node (lf 66524279119913) (lf 1117005965339246636) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 134148203995204) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 747678907909849108) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 873778601320824964) (lf 17249018081) (lf 765703202024013862) (lf 873778601320824964)) (node (lf 8117414157133615890572) (lf 1080947480969150488) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940561512599404548) (lf 9298239989218691383372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 6567707497755597504520) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3440943) (lf 93464394498090) (lf 9597722763)) (node (lf 1400875) (lf 900805692213264412) (lf 1400875) (lf 1400875)) (node (lf 129206509461643) (lf 122604942622732) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722712109) (lf 1098953083654275080) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9731956873) (lf 3342681) (lf 846777890921480248) (lf 9731956873)) (node (lf 64325524332597) (lf 1080973869248479272) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728595) (lf 122607492759602) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 828739301813977100) (lf 2007157) (lf 2007157))) (node (node (lf 48930482233365) (lf 900799095143424016) (lf 1044946171204288580) (lf 48930482233365)) (node (lf 33539064487979) (lf 9150666020136072118318) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 1004423676739420234) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 6936777493816350752788) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 846767995316830246) (lf 2617319431)) (node (lf 1269903) (lf 1008901984243531800) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 1117024664016584816) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 747672310840082440) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932933) (lf 3178809) (lf 1098971775352045610) (lf 42333143932933)) (node (lf 59927477723149) (lf 1008919576698273820) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132458688525) (lf 1004418175557320724) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 1098953083654438920) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3228009) (lf 101162318168120) (lf 12013707411)) (node (lf 134702591025301) (lf 131956428636200) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832787605) (lf 103360468910140) (lf 14832787605) (lf 14832787605)) (node (lf 139104933028021) (lf 909804095509397516) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6789122479188201341064) (lf 1135043453861691459) (lf 127550597431364) (lf 6789122479188201341064)) (node (lf 1126003273486450842) (lf 1008918478931460150) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832853149) (lf 7248535632) (lf 14832853149) (lf 14832853149)) (node (lf 70926889558125) (lf 828743702544842772) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13745036271623) (lf 3293461) (lf 91266713583654) (lf 13745036271623)) (node (lf 15100813457) (lf 9150422813661565763608) (lf 15100813457) (lf 15100813457)) (node (lf 48933703852101) (lf 1004411577682149384) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751488355205487820872) (lf 801715505831755784) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 918813498284261508) (lf 3260741) (lf 846774592386596914) (lf 918813498284261508)) (node (lf 131403384971407) (lf 15032746024) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758972044) (lf 122606687223846) (lf 13758972044) (lf 13758972044)) (node (lf 62129856946257) (lf 666609717912698892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86321931657363) (lf 3457393) (lf 1044938474622844988) (lf 86321931657363)) (node (lf 100617327796375) (lf 1080963973643681836) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 108858027065412) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 1044912086343876620) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 1134986279256424464) (lf 1098989367538155594) (lf 12550627467)) (node (lf 12685107381) (lf 1008919578711539770) (lf 12685107381) (lf 12685107381)) (node (lf 778319) (lf 134148203995224) (lf 778319) (lf 778319)) (node (lf 1153060609606779068) (lf 1044916484390289428) (lf 1153060609606779068) (lf 1153060609606779068))))) (node (node (node (node (lf 155655) (lf 2023663) (lf 81371108933652) (lf 155655)) (node (lf 103914654638229) (lf 8855139800492854706200) (lf 103914654638229) (lf 103914654638229)) (node (lf 140750106329248) (lf 1135030264822464584) (lf 140750106329248) (lf 140750106329248)) (node (lf 1892581) (lf 630578719186059272) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 3309863) (lf 846770192997908522) (lf 684626317392527492)) (node (lf 100067236438150) (lf 9298275989428408090648) (lf 100067236438150) (lf 100067236438150)) (node (lf 99740291233317385855918146) (lf 76972189843468) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 8117414143935113560072) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892968591) (lf 3195219) (lf 97863783284786) (lf 13892968591)) (node (lf 837769598330101906) (lf 123157516566568) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 62127843434569) (lf 1004406082942500914) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255332403) (lf 6789203536828359393292) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429659287) (lf 3416479) (lf 9003002003250161090620) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 136354475212844) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825608357357895706) (lf 108858027212870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 6789167512429386874900) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630585349) (lf 2105569) (lf 801731997700866086) (lf 4630585349)) (node (lf 221199) (lf 810731499300421656) (lf 221199) (lf 221199)) (node (lf 56630687883271) (lf 1080987069696573518) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443580645) (lf 7453151213295266594824) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3162419) (lf 1098971775351947306) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 9150404801462079504412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 1004396185324437524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 891787500258377736) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10805715081) (lf 3539291) (lf 909828284765208632) (lf 10805715081)) (node (lf 12416622771) (lf 123158993141800) (lf 12416622771) (lf 12416622771)) (node (lf 12470404365078690807826) (lf 122607895085112) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867061) (lf 828739303156154380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 48930482233353) (lf 4496654376) (lf 5906235460) (lf 48930482233353)) (node (lf 94905178124558541550665754) (lf 1008918478797242420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 122609103372362) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 801722103438393364) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 909818389160558630) (lf 4765048839)) (node (lf 1826959) (lf 6862999526919656341528) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 122604942254092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 6936741458422261956616) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017453136398098442) (lf 3440955) (lf 1044928579286925354) (lf 81000834017453136398098442)) (node (lf 1351139265865949196) (lf 1080987066341130268) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 44535388872717) (lf 1044916484390510612) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 9003056017858387312648) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 3391851) (lf 990893079266000952) (lf 12013756563)) (node (lf 16443154581) (lf 1135039055815114792) (lf 16443154581) (lf 16443154581)) (node (lf 14765670548) (lf 103360469008444) (lf 14765670548) (lf 14765670548)) (node (lf 16980549861) (lf 990868890010025996) (lf 16980549861) (lf 16980549861))) (node (node (lf 828750302635278472) (lf 702640709391581200) (lf 1044943972181082182) (lf 828750302635278472)) (node (lf 33539064504349) (lf 1080987068085960758) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101304989) (lf 122609640079442) (lf 15101304989) (lf 15101304989)) (node (lf 68727329235005) (lf 7453331363877431509012) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 40133852274697) (lf 3424537) (lf 6789203553321033809962) (lf 40133852274697)) (node (lf 417827) (lf 9150485864056349065240) (lf 417827) (lf 417827)) (node (lf 48933166948361) (lf 74773166751752) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205353373736) (lf 9002812823478508863496) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171471) (lf 3211591) (lf 9002857882564526833714) (lf 1171471)) (node (lf 16174669969) (lf 810743593928343592) (lf 16174669969) (lf 16174669969)) (node (lf 44535523139655) (lf 1044957720237375526) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186193) (lf 6936723446222775697420) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12147925139) (lf 3195253) (lf 8560181066288524214332) (lf 12147925139)) (node (lf 1107986675685277862) (lf 918844280247222316) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108007568553951382) (lf 6375997508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 1044912086343942156) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 7527172381168909221904) (lf 7248478288) (lf 1286173)) (node (lf 139100906021045) (lf 1117015865373425722) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827023) (lf 120953527591004) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 9002902902068126203924) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067577) (lf 9003001981259928535060) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 810731499300388888) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 1008919579919499340) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 7748263089678137262088) (lf 1925351) (lf 1925351))) (node (node (lf 900803498022609028) (lf 3162411) (lf 846770194340085802) (lf 900803498022609028)) (node (lf 1035927981531652230) (lf 837755296490520604) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 76972189941772) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261412394) (lf 891787497708224520) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44531361898505) (lf 3359063) (lf 8560280139982768406578) (lf 44531361898505)) (node (lf 1089973376620322962) (lf 927843783054671912) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 44535388905489) (lf 97862910869554) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662547) (lf 801717704855011340) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 3539325) (lf 909835981346619460) (lf 14429642887)) (node (lf 12416639129) (lf 1135043453861691436) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 1044957722384859206) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360888) (lf 765693305882492948) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9002812839971183280166) (lf 9463472261)) (node (lf 516111) (lf 927825091356885016) (lf 516111) (lf 516111)) (node (lf 98531217821732469624815622) (lf 1008926177660452950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 8117233999950018412552) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3309875) (lf 909820588586516522) (lf 13624500363)) (node (lf 102266259726474) (lf 7600959364060951412764) (lf 102266259726474) (lf 102266259726474)) (node (lf 44535388921925) (lf 846758100181942292) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016824881924623630630988) (lf 9002920909869565952008) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1812111379) (lf 3514795) (lf 101162318069816) (lf 1812111379)) (node (lf 134702859460787) (lf 981897974504865832) (lf 134702859460787) (lf 134702859460787)) (node (lf 16309215443) (lf 122607895183416) (lf 16309215443) (lf 16309215443)) (node (lf 13724918087124272316468) (lf 846753700323491852) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 84628054252200188107210772) (lf 123158993141795) (lf 134148203872324) (lf 84628054252200188107210772)) (node (lf 103916399648923) (lf 1008926175378751540) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492372788972978204) (lf 122609640030288) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16846315707) (lf 6936804515414115024916) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355786375) (lf 3293453) (lf 91266713419814) (lf 13355786375)) (node (lf 10805813401) (lf 8855247886883911794712) (lf 10805813401) (lf 10805813401)) (node (lf 57729259987013) (lf 1004393985495842824) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 765686708812726280) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112709673787531) (lf 3178813) (lf 828760192534904882) (lf 112709673787531)) (node (lf 11142328850567594852390) (lf 95660598984744) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59929625468997) (lf 122605479493652) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 6567707499954620760076) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 3260781) (lf 1044936275868319800) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 927837185984806956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16376365204) (lf 990895278490615868) (lf 16376365204) (lf 16376365204)) (node (lf 9298276040563618513076) (lf 891789697402585100) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6107144219) (lf 918813493921382416) (lf 108858899628102) (lf 6107144219)) (node (lf 68723570860061) (lf 9298276005921082507318) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353229) (lf 115455969452114) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672658288700) (lf 8560136008302017871892) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 79791760533807327459983364) (lf 3440925) (lf 801734197529428010) (lf 79791760533807327459983364)) (node (lf 1867908) (lf 9298077831044803428376) (lf 1867908) (lf 1867908)) (node (lf 57729796874249) (lf 1044957718224109576) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 7453313342881852227592) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301723147) (lf 3195211) (lf 97862441009202) (lf 5301723147)) (node (lf 32439284441139) (lf 927837185984806952) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 1004403883382341674) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242064) (lf 8560036924712169029644) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10268876933) (lf 3252619) (lf 8560199080687033729084) (lf 10268876933)) (node (lf 1515577) (lf 1117002666804314156) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 6376063044) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528440393833) (lf 1044912086612508684) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 33537319477269) (lf 1008918476381323280) (lf 127550597431376) (lf 33537319477269)) (node (lf 16980091037) (lf 7600977402648716738632) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668512) (lf 127550597431391) (lf 140752589668512) (lf 140752589668512)) (node (lf 1007711) (lf 909808495837659156) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1597573) (lf 17249050865) (lf 6789167522324991524902) (lf 1597573)) (node (lf 8117288054694580748428) (lf 918817891967893528) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940561512800755778) (lf 1080987069562355788) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1089999768121016514) (lf 630578721870413832) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 5033271307) (lf 3391789) (lf 891806189405896746) (lf 5033271307)) (node (lf 57728185999369) (lf 123155771621404) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410282221707) (lf 1004423672578670604) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250155) (lf 74772696825864) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389073414974177288) (lf 3178841) (lf 9003056040948131495986) (lf 10035389073414974177288)) (node (lf 33538661834773) (lf 918844280247222312) (lf 33538661834773) (lf 33538661834773)) (node (lf 12396576851988690042896) (lf 990889780932476978) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16846315731) (lf 8560090967907697573900) (lf 16846315731) (lf 16846315731))) (node (node (lf 13745439023113) (lf 3441023) (lf 108858899480644) (lf 13745439023113)) (node (lf 136901614280857) (lf 9150503890549486485550) (lf 136901614280857) (lf 136901614280857)) (node (lf 138003407790235) (lf 1099000917913403462) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058410180968632) (lf 8560054943508725055508) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1155205) (lf 3293443) (lf 8560118003799113007142) (lf 1155205)) (node (lf 1319063) (lf 1116976278525018136) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 1135030265761988694) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 6789149491433807593480) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888523) (lf 3424567) (lf 9002920928561263624234) (lf 24740957888523)) (node (lf 1053944579064422538) (lf 9298059818845317169180) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132458688581) (lf 1004411578487455764) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824868412175078228012) (lf 1098953083654373384) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3422773267) (lf 3309923) (lf 909828285704781880) (lf 3422773267)) (node (lf 12685090997) (lf 1135020364117164072) (lf 12685090997) (lf 12685090997)) (node (lf 16309182611) (lf 1044957721445335096) (lf 16309182611) (lf 16309182611)) (node (lf 136905641320629) (lf 8560136003903971360780) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 101715094462601) (lf 1080977167783411747) (lf 134148203937860) (lf 101715094462601)) (node (lf 102816351084699) (lf 9150422830154240180278) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977997) (lf 122610311200848) (lf 123709890977997) (lf 123709890977997)) (node (lf 9298289549712696230074) (lf 828743700665794580) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 1044926379995037734) (lf 13355901063)) (node (lf 10805780625) (lf 9150404799263056248856) (lf 10805780625) (lf 10805780625)) (node (lf 44535120453641) (lf 846751503112175624) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 765686710691774472) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479126669) (lf 3547567) (lf 846774591044419634) (lf 112710479126669)) (node (lf 11745452175) (lf 109955994976296) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 1004403883113906214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040714415) (lf 7453151215494289850380) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931263069331474) (lf 3285391) (lf 909830483788464188) (lf 10182836931263069331474)) (node (lf 101717107957911) (lf 123157382332460) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 103361341284412) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 909804097791148044) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 900799095143497744) (lf 1044946171204337738) (lf 12550643867)) (node (lf 68723570745373) (lf 1008916280176607290) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811278492) (lf 127550328922200) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104664395965) (lf 81369229721620) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 79791760605869320014209028) (lf 3359007) (lf 6936804527508742930474) (lf 79791760605869320014209028)) (node (lf 30239724216359) (lf 1008923974476415000) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490503816) (lf 1004384090159480844) (lf 13490503816) (lf 13490503816)) (node (lf 9150666052579048063176) (lf 828737105475076104) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956875) (lf 3408207) (lf 1098976173398458418) (lf 9731956875)) (node (lf 92487031319406406334308386) (lf 900818886352863272) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717199) (lf 122606955659306) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248952553) (lf 6936741460621285212172) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147925125) (lf 3449251) (lf 1044938474622943292) (lf 12147925125)) (node (lf 31339772715033) (lf 1117004865827602476) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549287205854838808) (lf 127550328922180) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 66528306077753) (lf 6567788569145960087572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51131384569869) (lf 1008923973939544080) (lf 127550597431384) (lf 51131384569869)) (node (lf 516143) (lf 9150503904843137646664) (lf 516143) (lf 516143)) (node (lf 827459) (lf 134148204101727) (lf 827459) (lf 827459)) (node (lf 115457138689183988937637950) (lf 1044916484390387732) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 286725) (lf 2056439) (lf 9002956945263654748180) (lf 286725)) (node (lf 103914386186381) (lf 6862891440528599253016) (lf 1099005860212736104) (lf 103914386186381)) (node (lf 1515681) (lf 1008926176720928840) (lf 1515681) (lf 1515681)) (node (lf 876611) (lf 6567671468958578475016) (lf 876611) (lf 876611))) (node (node (lf 110510650499205) (lf 3162407) (lf 8560118005998136262698) (lf 110510650499205)) (node (lf 88859811084653856798556166) (lf 1135030261601239064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 846753702135431180) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621449416) (lf 846751502105542664) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13892706443) (lf 3260753) (lf 97862441107506) (lf 13892706443)) (node (lf 102816485367955) (lf 900819985864507432) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523156041) (lf 122606955888682) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679251) (lf 8560054939110678544396) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893331) (lf 3219847) (lf 103361341489212) (lf 10268893331)) (node (lf 66524279119897) (lf 123159664312364) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398278219) (lf 134155384815684) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 747678909252026388) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1089541) (lf 2105593) (lf 8560054953404329705510) (lf 1089541)) (node (lf 270351) (lf 1116976278524985368) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 9298276018015710412876) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 6789068426640514777096) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403029131) (lf 3457327) (lf 990885382684442666) (lf 10403029131)) (node (lf 32438747504683) (lf 123155771654172) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768011) (lf 1098955282677751820) (lf 129207314768011) (lf 129207314768011)) (node (lf 68726792478797) (lf 891787498379329544) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 88520417976457) (lf 3391835) (lf 8560136028093227171896) (lf 88520417976457)) (node (lf 64325255864341) (lf 1117002666804314152) (lf 64325255864341) (lf 64325255864341)) (node (lf 63228026216531) (lf 1099000916571226162) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867123) (lf 7305739392490930634764) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 31337759285257) (lf 107212584615960) (lf 111057922768964) (lf 31337759285257)) (node (lf 67624059232307) (lf 1008916279773954100) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956382669815962) (lf 1044946171204460618) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266875) (lf 801722102096216084) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 8560136018197622521894) (lf 4764803079)) (node (lf 1826971) (lf 8855220865286147522584) (lf 1826971) (lf 1826971)) (node (lf 7896134315035445444742) (lf 1135039062526099568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 747672312182259720) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3326265) (lf 1044928579018358826) (lf 42334217805837)) (node (lf 1351139265865949226) (lf 8855364982673246896156) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 59928551710733) (lf 81370236518420) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 990866692060708872) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 3260777) (lf 1098979471933440056) (lf 14161191059)) (node (lf 12685058197) (lf 136354475212840) (lf 12685058197) (lf 12685058197)) (node (lf 16443400341) (lf 122608163520572) (lf 16443400341) (lf 16443400341)) (node (lf 16712114405) (lf 76971183210508) (lf 16712114405) (lf 16712114405))) (node (node (lf 720660063086346376) (lf 684626311150501904) (lf 1099005860212703300) (lf 720660063086346376)) (node (lf 1126003273486385306) (lf 1008919578443104310) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103053766813) (lf 14966161488) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558077) (lf 9002839851673342902292) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 40133852209159) (lf 3326229) (lf 1098969576328855590) (lf 40133852209159)) (node (lf 1843361) (lf 7527172385566955733016) (lf 1843361) (lf 1843361)) (node (lf 57729796874309) (lf 909801897895477256) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 801715506368626696) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918820095555379338) (lf 3293509) (lf 8117414167024857743410) (lf 918820095555379338)) (node (lf 1071952929991475342) (lf 131948911886376) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 120960038027404) (lf 1004418176765280294) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856913489) (lf 9002677717688710758412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190675) (lf 3482023) (lf 103361341325372) (lf 99516071190675)) (node (lf 135801968418983) (lf 1116992771199516716) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 122608834625604) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 76973062357004) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 7527055287578597376016) (lf 9003056054142271029322) (lf 14698111115)) (node (lf 12685107357) (lf 1008923976758116410) (lf 12685107357) (lf 12685107357)) (node (lf 1843423) (lf 134155384815704) (lf 1843423) (lf 1843423)) (node (lf 1139548161054572732) (lf 81371108769812) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 155659) (lf 2023647) (lf 1098959680724205588) (lf 155659)) (node (lf 103914654638221) (lf 9150287705672744402968) (lf 103914654638221) (lf 103914654638221)) (node (lf 565315) (lf 9150666034429723279432) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 7305541231908302716936) (lf 1925349) (lf 1925349))) (node (node (lf 900799099506311300) (lf 3326247) (lf 7305757423382114566186) (lf 900799099506311300)) (node (lf 126456052433063) (lf 85764860084252) (lf 126456052433063) (lf 126456052433063)) (node (lf 99739700883462732043010058) (lf 122604942295052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 8560136001704948105224) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842263877932630150) (lf 3227987) (lf 1098976173398556722) (lf 7600842263877932630150)) (node (lf 1089973376620331187) (lf 1116992771199516712) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 44535523123217) (lf 97862910771250) (lf 44535523123217) (lf 44535523123217)) (node (lf 7718199347) (lf 6936777489418304241676) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 3441021) (lf 1044938474891575356) (lf 12282159251)) (node (lf 12416639157) (lf 138553498501164) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 122608834773062) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 6936741465019331723284) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 801731998506172454) (lf 1409392645)) (node (lf 778267) (lf 819738698689380376) (lf 778267) (lf 778267)) (node (lf 98531217821735768226848834) (lf 1117015866715603022) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908965) (lf 666607517010395144) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 3195187) (lf 7453376411968333201450) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 7379535384781250838556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058123378647646346) (lf 1004400583371014164) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930605) (lf 909801896888844296) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 720655664502898824) (lf 3244381) (lf 101160439021624) (lf 720655664502898824)) (node (lf 134702591025331) (lf 1080976068271767592) (lf 134702591025331) (lf 134702591025331)) (node (lf 12470512451469747699730) (lf 1004411580903374904) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 8560117989505461846028) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 48932092911641) (lf 138546786959395) (lf 120952453726276) (lf 48932092911641)) (node (lf 94905178124558541550600218) (lf 7896134304032744914996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 1098989367538212938) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599003) (lf 8560090972305744085012) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 91264834371622) (lf 9597689991)) (node (lf 999887088542466190) (lf 7379508360984463310872) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1646665) (lf 127558314950719) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 765686708007419912) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136196747268) (lf 3473723) (lf 9003056036550084984874) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 1117015863360159772) (lf 1433647) (lf 1433647)) (node (lf 59929625501773) (lf 1044957719029415956) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194343) (lf 1098953083654602760) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 3178861) (lf 1044936275599753272) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 1135043453861691432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134155184259220) (lf 1004418178241675324) (lf 134155184259220) (lf 134155184259220)) (node (lf 139104664461493) (lf 1044912086343778316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 828750302635262088) (lf 7379400270195359711248) (lf 108858899562566) (lf 828750302635262088)) (node (lf 68723570860085) (lf 1117015865104990262) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218701) (lf 1004423677276291154) (lf 139103322218701) (lf 139103322218701)) (node (lf 68726792364093) (lf 846758099175309332) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 40134926016521) (lf 3490073) (lf 6936777505910978658346) (lf 40134926016521)) (node (lf 15369412741) (lf 9298059816646293913624) (lf 15369412741) (lf 15369412741)) (node (lf 57729259970569) (lf 122604674023432) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 6936804508817045258248) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140973575) (lf 3227975) (lf 891810587452407858) (lf 1140973575)) (node (lf 1974417) (lf 837765192095219752) (lf 1974417) (lf 1974417)) (node (lf 61028331806791) (lf 91266713640998) (lf 61028331806791) (lf 61028331806791)) (node (lf 111225898279995991999184976) (lf 747674508521160716) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 99516339658901) (lf 3228021) (lf 891816087560699964) (lf 99516339658901)) (node (lf 1107986675685277846) (lf 927851479636181036) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1108007568553853078) (lf 14965932100) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 76973062422540) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 1008916277358034960) (lf 134148203937872) (lf 15944730714125)) (node (lf 139100906021021) (lf 1135030263882940474) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709958095008) (lf 122610311331932) (lf 123709958095008) (lf 123709958095008)) (node (lf 1056863) (lf 909808493958610964) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1106053) (lf 8658067569) (lf 1044916484659019796) (lf 1106053)) (node (lf 121508719730837) (lf 819738698689347608) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 8855365009061525962828) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 630578720528236552) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3244331) (lf 8560136020396645777450) (lf 1138699)) (node (lf 31338833174537) (lf 900805692213231644) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509478091) (lf 122604942393356) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 909801896486141960) (lf 16040943819) (lf 16040943819))) (node (node (lf 18143082815497) (lf 3408215) (lf 990889781804892210) (lf 18143082815497)) (node (lf 1482805) (lf 981886979388424232) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 122607492530226) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662515) (lf 7748434228663000907788) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 3359103) (lf 108857020432452) (lf 14429905047)) (node (lf 16711622839) (lf 7527172397661583638574) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 108858899685446) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284664) (lf 7748398204264028389396) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 828753595465138214) (lf 10000343173)) (node (lf 778255) (lf 981868287690637336) (lf 778255) (lf 778255)) (node (lf 118211393167559) (lf 9150566962934502342742) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986815079) (lf 8559955857719852957704) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3326259) (lf 909820589123387434) (lf 7453250302387237781643)) (node (lf 128655344124075) (lf 1008916278163341340) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132727140427) (lf 1004406080929234964) (lf 51132727140427) (lf 51132727140427)) (node (lf 110016824881924623630630956) (lf 74772696924168) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422724115) (lf 3162467) (lf 1098979471933341752) (lf 3422724115)) (node (lf 12148170901) (lf 123159127375912) (lf 12148170901) (lf 12148170901)) (node (lf 14430134419) (lf 1004418177973239864) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781798452) (lf 7305757406889440149516) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 84628054252200188107210760) (lf 1117004865827602467) (lf 115455969345604) (lf 84628054252200188107210760)) (node (lf 138001394393267) (lf 1080987067951743028) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492372788972978204) (lf 6376063056) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16846250203) (lf 828743699860488212) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11208351879) (lf 3326221) (lf 1098969576328691750) (lf 11208351879)) (node (lf 10805813393) (lf 7379517368183718068248) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 1004400582565707784) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243913) (lf 765686709349597192) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112710479093899) (lf 3244349) (lf 828760193877082162) (lf 112710479093899)) (node (lf 11142328850567594852366) (lf 98959536521256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132458639373) (lf 1098959680724262932) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 6789068428839538032652) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004497941) (lf 3309933) (lf 9003056044246666379320) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1080959575597105196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1004423675799896124) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 8560181039900245147660) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 123154966315024) (lf 1044943972449714246) (lf 6107389979)) (node (lf 33538661785629) (lf 7527172404258653405242) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832738461) (lf 122609640243282) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792889672121417788) (lf 846758101054357524) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 79791760605864921497911300) (lf 3473693) (lf 8560090984400371990570) (lf 79791760605864921497911300)) (node (lf 15302295684) (lf 7896134288639582126104) (lf 15302295684) (lf 15302295684)) (node (lf 57730333745161) (lf 74774039224328) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388489) (lf 828737103596027912) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3154239495) (lf 3244363) (lf 990889780730953778) (lf 3154239495)) (node (lf 63225878454323) (lf 123156979630120) (lf 63225878454323) (lf 63225878454323)) (node (lf 100949364644900102929432590) (lf 1004406082405629994) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323209296) (lf 747674511205515276) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12147957909) (lf 3375481) (lf 909830486070214716) (lf 12147957909)) (node (lf 31339772813353) (lf 1135017065582231596) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882073) (lf 14965997636) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528440295481) (lf 9003056020057410568204) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 33537050976269) (lf 8855355968876922372112) (lf 1099005860212703312) (lf 33537050976269)) (node (lf 1135011022429913244) (lf 7896125307828606435400) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 843877) (lf 127558314983528) (lf 843877) (lf 843877)) (node (lf 974959) (lf 9002920916466635718676) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1138823) (lf 17249050849) (lf 6936741474914936373286) (lf 1138823)) (node (lf 8117414157133615939732) (lf 927825091356852248) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953832472922519257092) (lf 1117015866581385292) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 9002641686692668473352) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 3457325) (lf 909820588183814186) (lf 2885804043)) (node (lf 1333096278779019272) (lf 1080949679992406044) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 129206375243915) (lf 1044912086343999500) (lf 129206375243915) (lf 129206375243915)) (node (lf 15772246187) (lf 990866690986770440) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389081661512712200) (lf 3211609) (lf 1098976173398786098) (lf 10035389081661512712200)) (node (lf 64325524299827) (lf 927851479636181032) (lf 64325524299827) (lf 64325524299827)) (node (lf 101553901283135817486237712) (lf 1004423675128807474) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16846315699) (lf 801717706734059532) (lf 16846315699) (lf 16846315699))) (node (node (lf 48929945346069) (lf 3506559) (lf 1098987168514752580) (lf 48929945346069)) (node (lf 16711622809) (lf 1008919577906233390) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 111057050402890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 765693307761541140) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1220741) (lf 3326211) (lf 828753598149492774) (lf 1220741)) (node (lf 1319055) (lf 1134990677302935576) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 1080987070501879898) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 6936723444023752441864) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3473719) (lf 93464394596394) (lf 24740957921293)) (node (lf 33538124898317) (lf 7600977378459460927516) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551710789) (lf 1004413777510744084) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623227781164) (lf 945830695786921992) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5570453523) (lf 3342691) (lf 909828287046959160) (lf 5570453523)) (node (lf 134702859493557) (lf 123159664312360) (lf 134702859493557) (lf 134702859493557)) (node (lf 133605361377491) (lf 101162318291000) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549875) (lf 846753703007846412) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520954912905) (lf 123159665205334) (lf 1044956066809086020) (lf 88520954912905)) (node (lf 138001260109995) (lf 7527172402059630149686) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890977949) (lf 127550328922192) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 828743701202665492) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13356032135) (lf 3195157) (lf 91266713518118) (lf 13356032135)) (node (lf 1319065) (lf 9297978751853001097240) (lf 1319065) (lf 1319065)) (node (lf 57730333745223) (lf 1004406080123928584) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 9002776794681489833992) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479093893) (lf 3178821) (lf 7305757427780161077298) (lf 112710479093893)) (node (lf 16040452267) (lf 112155286667304) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849485) (lf 91265841004582) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855513644349823500462) (lf 666609716033650700) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182836929063844724740) (lf 3375473) (lf 103359462277180) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 900819985864507436) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 103361341546556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 9002920912068589207564) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 918813493921415184) (lf 111057922818122) (lf 14698127515)) (node (lf 11658900734477227950108) (lf 8855337977568157040698) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1826911) (lf 127558314950744) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 945837291111743508) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 84122371432583) (lf 3408159) (lf 828755794488393770) (lf 84122371432583)) (node (lf 30239321546759) (lf 9150548914451132366872) (lf 30239321546759) (lf 30239321546759)) (node (lf 127556839325832) (lf 1004393985764278284) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117024664621465828) (lf 9002839845076273135624) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731956871) (lf 3490127) (lf 891810590002561074) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 927840484519739432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998051014) (lf 1004418177033715754) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541480) (lf 765688907030675468) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6641530511650192507012) (lf 3473785) (lf 103361341423676) (lf 6641530511650192507012)) (node (lf 66524279136297) (lf 1135019264605519916) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900403601495359512) (lf 127558314950724) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66528305946681) (lf 6789149498030877360148) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85835946946058649289785356) (lf 1008926172962832400) (lf 1099005860212703320) (lf 85835946946058649289785356)) (node (lf 1548473) (lf 9298077857433082495048) (lf 1548473) (lf 1548473)) (node (lf 876647) (lf 134155384815724) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 81371108868116) (lf 2105595) (lf 2105595)))))))
set_option maxRecDepth 524288 in
private def p36740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ac79680292262103c237842322a2238c41b8851024239e40558f2d016a4214949809725464502963c7c909b61af2951c02909a60464065528ba4aa237a488c2c5224904868a881210c3e44c49518911227a02d405590851e5a00c4161928a883b103c20e529b84d609b4842929721ad2446346812122624a8c31891530c3e450423386eb258e1ad43e59125122220c494d4911a262103c09080190c62454c46f928512214a6e31891530c3e1a34375812122624a8c23392c70d6a1f2c892840f012e00644798937092209c4198929b21ad4b1e207861f12a620dc471841ca58b182c961c94f130a24da960c2cf05214afe209868d0c154af638387092292054486b52898f921cda475c68d0d71218e01a812901c90486475803922a244c4318861f02423cb426c803110c64ac49448270a563103c2125289862e44c48a884d90c2600e4012813122a6187c30788df11c620c441b88ad12a64a2419890d704da1c2418083a305764214950c68f05861ae2944d15122a6449495087cb0bf149fe0cd815e90c74a248a8412191d6184c01c802522a244c43188121224a49fc950928910c54a9612a81c890c7454431891530f9604a443185f8a54344943098039004a45443078d390582421415c82bb05ba09c49528307069d218e898840f007218c48a98953106e238c9428271011a059c7df412191d6184c01c8025026244c420791510c62454c69c81211f7e00cc95081ed0432453426a928511ca20ec431816125570c5c13852a180724ac2090d2af0426050c09080e09223490c7df48eb91d6014402780171a7244c401880331e5a3efc09480e1040a082c12748eb80a2013c00b863122a6187c3078d3922624544955908511d63cb415c82bb059e244489292a1049e07740948094a5431f2c02a913908aa014c81d82690c7210440208017024e039407084b3041610847df88df11c623941948831106e20ec950888712a625c435a82870cbe1ce2488c051009e005c95783b9049d23ae955908500a640ec898915100aa44e422a82690c7210440208021002e18c48a9861f0c1e136421088df106222b4475843309d6244416282bb224a0e8c94b90d704e21c2418b8347060204dc7df49118c3e454426c842111c620dc4a982690c62454c309860f257a1814346913d0962244489287cb251217e2488c8e51076454430f8271062e0d1c48852bd8c3e108446f8831126e454430592bb0e121f2c86b929722494aae89891510d1e015489c8455082218c48a9861f2556449416087cb24fe4aee21092b98d7a4ade47192ad92ea254a955c053207644c48a8868f00aa44e422a82690822187c95692ab1e5a136404d842111be238c4188837112a21444a982ad01961ae495ac2cf02224ace37082f0a557014402780171a724aaa958c12901c14abe107812701c14ab6028804f002e34e41618f2d255704a4070820f040e093a954c60f057124464888fbea54f1f2c39b528da51a2252952c613006e00940a181bf025a0232951c4bf09b244f40558f2ca4ff132c8a04911922225c493f87370f924532950c68d227a181c30284b309be4a148a688e50f924a7e41d89710e6d4a7615788951062237c212529b89d64a6c3189152a5370bcc136861f0c261834384860b0c7218ec89c903b00be113414992998ede065c1b752978c220cc494ac3b306254a4e1619150a52318bc8a7528f91e64a364c288dea51718bc8a791312516119c8a0528ba2a21a3c898840f0c5e453c21088e3106e254c35c92898dd64502943c1bf0372093a942c62b00661092941c13902c14a063b781970ad949fe2c2858f229249f620a8707027214c293dc95d10c51e3611c8927131a21fa3c4c7890f1a204a93cc1830eae06dc3c3927790de24d44c0527587f606043ac83590f0e22ec4cc8976a4e718bc139409581520382049c095002e024a938c5e70be948de25c9236a4db106493646bf86c21aee02d82928bf31afc2fc86baa4df1a3426186bca4db1a7c05a84aca4d749a47ec83431f6949a61a4833d1f8d499e1a483311f65497e003800524bd499605482db0571498e0bf8023028604ac0704143828605041275261915a26144b55251a4a2221a3f4c6dd0a051f9e3f387ff0fd148de0048003246d497e38482fea4bb17b4281488f85824922420c841111d48be9178894a4b726644af5259930a23ca92bc63104f1495641888eaa4a7001c000863b050d48e60038005063e48e2928c9851281493e01680291e8d49364c28894a49723b447a5249800e000c34782aca48f063412748c79082231a922c68f0d1a427a921c34704e1490641d8910a47f0024000923d8c7210ca91dc835128548e61d28709060122ce41d88b291db20d447652378d1a124291ac34104e148ce3178274a46323cc917c985129d22264c38888a45b18bc8e2522b930a221a914c953106e25bc39b52279162225e4ba8896a44b18ec334485992ce2162911c191032a0092910c193031e009290fc189030e009290ec7af03be168a90dc05f052508d611a822d0f4a0ebc3eb9219919226644c452178e2e0c4289fc1db03be12ba896d217227e13648965217898e130489a521588aa11bc2358ea8a42711c48b252118ffe07741e2520fa24e1bac894520d8a1a3052905c5150a0e27ea904c5130a12300220fc40f083d) (ReplayFast.packedGroup 6 0x239e49988e6a61f18c43aa486592662192986c6fd0df6204a985c03d04e14c261c48734a60f00f413c5305881e135c0fc92850f3a4c0e474886791b6219a980c62f0dfd4bfe30a86170f79486e328921a8a07179c0818502a5fb20b4133840ca5f720843f252f9931626344b052f78d8e1abc37a52f5869a4b72979c40f099618a421052f181364a8a977c6270f961af2976c709026e057c17f92eb915a2172974c7ab1036204a973c4170bda17ac22652db905a4b6a972c1b103523eda3c5c78b0f22204a971c1a902bd498638481370e6e498418048ad930a22b2970d2e10d5e1ac461052e196f21ab45c752df86824b7601f8276a5b7179c13385f4a5b3040c09741cf839e46cc31591f8839f189c31491b48397072c11e81cea5af05442a0435787f60d5a96ac02d084201d4968c60911c14b360168420a597017c964c2e305214b0e8d684d91ec14b0605584aaa57f26644504873931a21ca95ec25f031a0732488c75912214a6e92d88fa8f571eb43d5861c81d71a5c36f40e781ce00640755293815612b27accf59236649948d04f599eb2130425f8f669eb3477c26c8f589d5f3a6475d84bf1d5d4a460ea858ca4cb131c25f8f46a29b1b1c13e82d88fd317b408687e8a29302ac2574ba98f6614e42d149b7936e46cc26b8f66936f135426d8f4693673d8c8f884d9235d254e3178943807a09d2488c3fb04fa1b1c16c823106b123ce3d481d707591ee63dc88958d9a204a443c5e70b9a17c2422c5e90f76204a41bc03f0aa920d63a187e2844b1c840a883108447088c11d82249063182c96186bc8f3b0c8409b81608e5318fc02684348c13261c422412182424a42158c68d227904860908e7925964b2489e84130c62194c30f913122a211bc25f842111be23844188835110e24dc42289430f3a0ac43048729207620dc47991390c72225495f48f38c26183402f848308952256307860d04d609b484290d705b60adc181828e906f454c30986110e0e1c2495e914921ae150419b85c10aa91ca6134863b053601141438077256a199a304c1211cf244c423792cb259244f4209861f22a212fc21088e3106e254c4708835108a237c4188895110e1a3439486b525761b84304903b04d218ec14d8045050e01dc167811105e118268a88271002e00f430489111e591ca60908e79226211bc96592c9227a104c30f9151097e108447088351286237c41889370ca618c43cc91530f964494479903b1366008402f929b2272120431c92bf0e4e1ca45d449b38c3e18c48a981211cf24b2c964913d22a244c42378413097e108446f8831126e238441a894311e640ec3e59125112a1822479c2690c760a6c95f87270cd118268a8868d0c1a09c4148801b007a0b3c16d929b1e5a421404e929305590ac60908e79226211bc96592c9227a104c30f9151097e108446f883112162254346863122a618443068d390aae23cc4d9860906260c441d181970ede15bc1b8805f136e1f2c8929297210a028c94d92c1056126de47986110c62454c0908e7925964b2489e8413226211bc30f9151097e108446f88311216155c4d986090622065c3b783711a7215bc02f868d0c1a4aec1388291007a0b6c41dcf2d25264212304c63122a6048473c92cb259244f4209913108de187c8a884bf0842237c418890b0aae23cc4d988e5107625c4471883712a6221c34686130c1e0c5c1378331224a1f2c35a92bb0e6e1ce416082c50c02182432f90851e5a02a415c9265004a0b3c81d8041050d26ce09892bd02a214bc8a448f3824239e4898846f25964b2489e84130c3e454425f842111be20c449b863122a6183486b929904da1c2495f86390c7644e490d903a8f3b048473c913108de4b2c964913d0826187c8a884bf0842238441a894311be20c449b88f30d1a194c318879922a6184c30689b30032007c04b849109d626dc3e592d1224a0a6c81d879d052618e4138913906624a6422649b7824239e496592c9227a104c8a89131097e1a34237861f084226cc00c88e5107625c4471883712a618c48a986b5136e197c1388b33259a15542e58b2c936f26cc30f81211cf24b2c964913d082644c42379151097e108400c88e5107625c4318915304e20c5c39c49b3824239e4898846f25964b2489e84130c3e454425f842111c620dc4a988e1106a250c46f8831126e1a3432986310f32454c30986110c1a34e4968829b207645343ce86b50cbe26dc5fe8c27257e120438492bd00be486c86b802504de2084148836706260b8c3d888128f3b26cc33286af16f91e663ce88010f3126ce3e591250e4e1cb495f826d13660cc486b514d824239e4968829b207644c423792cb259244f4209861f22a212fc21088e3106e254c346863122a6183431c865922721ad435c805f0f921f2c148914d224a0b6c84292931e5a00f4969c21901d14b468a881211cf244c423792cb259244f425f865309062c72965c02d22614b26964840f22614b2689892c90c621554964914d024239e423792cb11ca20ec4b8863122a6187c8a887c9259a4b3e01f8270a59b0c5c19b87370e12435a964c1211cf211bc96588e1106a240c32992c90b82450424192cd09964542966c5bb17f14b2696481211cf2184c30784af096212cc26f84eb22a2450479681190dd6147a965c61f08454b260908e790c3e)) (q (ReplayFast.packedGroup 6 0x4e9641788dea74709942f953a180724c129cfc87310d54e7612d85f2a73708b41d75399a5e2023a9cbc6c50ded4e5636482d8a727191c9a15391a48223929c6c7a30b154cee01c803f03954c7e4ae894ca63b239c441489b9136221298ac03f260b18bc13c52f784e200e424152f1809e014412752ed907a220a971c239127d4b563688504a59b00d407092c7803e023295dc62b26fd4abe12a938ca5231b4437f5289886e15ba93cc03904e149d60a887210625498e01d9262a4cf103c95d526588c64cea930c26d24c148f613692ec936f103c96a491186fe24424d9c57724f1268601592e2933f205c97b499d870249d24cdc6272511266631392c6932f26dc4d945f18bce17c24c6c2c32639262e26c9314930f00b498f48958f5a2252212c40f0849261620792cc92fb00cc982497585864bc24b8c5e12521259e208923c926b12e49324933806a4aba3cec0330f3920d640d883492570d1c93342fb84da0bea16bc3fd05ad0abe13582ae855b09ac156442f882210ba21ac41108690d661fd8358851309a4144428584d20a12143c269050d0b661fe82d885a70ff41694491882612421aac3fb06a90b561fe82d4860309b418042fd84da0bf2210c40f08412376019841e8a5f10542974431882210c2219c411086514ae20a852a8a5b1054296458d8bc2163227ac5e509e916262f085889103237444048d391ba234a461c8dd118522ae46e88aa847324d411c4879926a21e247cc93511f123fe49a88fe91b724d4495485b926a216a437c93510dd005646d801491b3236c46c485791b6215a425c8db109522de46d88b6907b24cc41e49239266248a484c933121121564998854922724cc489496592ce2592453c967114d227e4b3889e923325f448c4695931a1a524aec98d1315249e4c6892691972634465489d931a227249dc999127520fe4cc883e922b266448a48fb933223ea464c999119122ee4cc88ba92b725744b8493192ba24c2490c95d124124be4ba892e920b25d448248f792ea23da46bc97511ad21464ba88508d97261c365491f930e247a481c987120524de4c28936905f2614417490b930a242a3fec9a10ff925364cd87fc927f267c3fe493d933a1ff249dc9970ff91b2e4ad86ca8d2b253434a460b9276182a49cc9390c1524de49b860a910b24fc3054883927a182a11cc88304712206442823890fb220411c483f90fa08e200ac83f002920f641e8014907320e400a483390660052417c82f00290ec61fc83b0875b0fe41d643af87f20eba2c5c5e10b15157e2f1855e8ac3178c2b044f78bca13da906c5132419123e209848e8927104c249448d88261232298c4150a6117d62f385f4a68b20249a253178bd64c5a92dc39924b54c463499310a583106496052d78e424b5a8a4c41922914a162079284910f096c44348f387f223ca949c41925251ca62088728975317a45d4521d8b8e487291ac03f2469167e2f4859e8963106425844ab883212aa254c419095114062f6850089ff17b427f45058bda14122a0c41b0a81112e20b844a8ae317ac2b8456f8bd615ba2b6c5eb0ad9113620b844c8893105c2244445882e1112223c417088d12b620c84ac895f106425745698bd615a22b5c5eb0ad5169e2f485a68b4717a42d145a18bd216822d2c5e90b4944fe20c913e8bdf179c2f745f38bce17ca084c41702114bd631892f4a50317ac940538f826e0bfc975816090db25f4436538d82e2071a965c65125954e2e775903f0586407243fc87f04714e260198422a70f05849c2d3030845246e09c9352912725f444948c1918224d448d48bd92fa22f29c1c28d051e005c13bc60d04ed4e06019937f8e6a4df6211937b91ce25ca9bcc13726a54dde16e9375815a0ae29b9c86512e5042602f86510899041608481050049108e2078422803b00743098274a6e3062c1b745f18b9617c23f1c7af0b8e1f8a9a8c18d26a14dbe01c934326db183413a536b8c8e48cc00b829290f7237443d536984ba07129b3c7b107854d963238682a6c73e1482281f71de54d8616d8291003e0ad29afc6cf0d9a18729aec18b06d525ee4be897aa6b33a3c70d81f71c6d38669ac8e1903f607f47004e199c6a07dc70c535b8c8e19fa9acce291c1607e47465357806e02327afc4bf09b23d7a9aac801100e1f7a9a9c40f0066057c9818422a6a317ac3b5843d0add4d3e20c869f0c394d3601d8094a69708ec12181c4a69300e4029808c9137236c44d5347804202329a2c8030fc94d0e0298292a683193c325881285ff09b417f533f8f620f1244ac81d11294cf6410840ca67718e4023866900f24ce64a488499266212299bc3710316064c0485335a33e46a427691b4a4b7097c1f9840c9143496c45053338f620f1a998c69f016a0aea997c8150e5a1f52996c631067209e236dc6250cd11b5e36d86d70c3920a6135809b055d17d641485f4a65727b455980bf16d94ca699491b908c6466294ec2c325394ca6237845723a54c9e2bc8c04a64b15dc2ba8c0aa647283c4e580bf14794c8699081b103523b5a990cf2d034e3b8298fc46f0c4a108a98ec68f04d6026c97882af109b4934426531b9c963e340d49084a63300fc0bf5317831a15b298ac03108494c4e11d8243038d4c4613580a3055d10963148424a53b1364314868f081e09ac04d80312539) (q (ReplayFast.packedGroup 6 0x55162638490aa87219c0af554188a654fe26c84208e9f201c400874f0fc154f605980b5078d54ee222844d00aa120aa9cc95b2a6f0c043ce953587aa1cdaa99c78712f62332a98c97b10e954be09f870f0a6154b6a67893eaa5712fc34686bcaa53003c180552792b62552a61c4df2985549618088b71109548e45688d4809309a404f80490029210642088e8aa43180417f551f91ce4a12a8ec1ed01d1546e417885caa2f069ca8b5519a4560a1aa8bc46f26a5545600d802301c9544e34786b8aa23006c01180e2aa1f4ac495b86b8aa1b006c01180e880e701140d38072aa171a3c35e83d52621542638392a6aa0f1df439a55058d1e2662a81c5870925540623a8639008e199c03b8511086553ee02394faa9ff18e4375845b0ccd53f603b93390ccd53ee2768432a9f318e433354f792ae2154a70524ba496124244cd4ab11322154a5754f58222038aa79d2d1084553c6016842325a201daa77c8df0845226e349889b262153b614e802d11d22384425923b00f20e0436d54eb909601e2a74c01704e9539e45e887ca4ef49dc0da54e58efa2ee2a71c047034e01e2a70c09b0195537e1d28b68857b1a7c05a82bca9bb12e435c54db8d1e24daa6cd4d51831535e3498490a9ab307c2bb8a70a9a704dc19094d1a99a4dcc4d054cd8c460c84a6648f1a48223c2a67c5e501f608e2a66c7092971532e9058c010a1627baa64c65100be0a52a63c01f01c553160d88078885f18e421754c38b1e4522a60c055089552fe0518693092552f604e80cea977104431c8936a9731dec39a54b782a21c8418a48ab91561ff2a5ac63104e952ce15b82b52963183c00c8274a6131c2409b94b105fe22d4456886512d64c240af54b186fa0dfc0af93730e6952be04d80cea95b00fc92b54ab874a1a3c41454a988da108aa53c0a90569529623186392947011c21a54a188aa18e436d549f8c8a112aa4ec70f027e14baa4dc95b0e690c36187830d0c22526600d8278a92f1c2439a48c191821582a4ac03924ad524e0bb81c8a923014c146455f8aee157aa47c3f90f4a24ea9f0cc09180214444f7471f8e3e4f82a46c7a50fad522e12185a6a7c703ec9f15489831a071aa43c0af014a1392a42c045005a01e4a41d2d1083d52060f487bb0b4551fe40d87430f2d4e7607e80ff004917362e68825273951f6042807f004951ee0e987a5075951e613385eea4e3209493841858eba06141ac547787ba0a9c9ee455f83061d5c2af5475917a2332a39c8cb129951c651486af14494f261ea93c8a8df4884012830506dd51b63ac83810f0551a673e81a91f894b86a3492e1171551ae1c081810eb20d62a34d2e1188e1acc60e5467a8ce45543bf9206a8cf1dec3c09158a89725dc0e983d50f4a512a993d327150a29a42b98a7ca64f4c949938c3aa8cb2e345b885791471518e0fd81fd1dc14e5e32f9396a8c3076410d414b829e052c12751e3a3c63dbc26091baa8bf1ac43568b9495171ac4545545d8a6615a2a2dc16d004951660bd821aa8af07741f5821a9407280c2858c2ea8ab077412753f582161b449fa545383ba0f1aa28c5d701be13a2a01c2b90daa500aa27c6dd021a1412a26c33725b94fae1f793eaa89723241d746878d0e280aa24c1dd267d1a1e6228517183d1a16342860d0d0d139e30780190962139aa23c16902ea0092a22c03501c1510e299856ca8830114144543f8d3a0aeaa1ec22b075d50ee3d187d690d7232c4355419a8320802a1ccacf0b5e307aa1bc18f06d550d617a88f2a86705141865431832e15baa17c18d0add50b61ab942b91861ff211ac2a7046950a629988070b45509e24a942083ff4e7c0ff542583c6093aa11c879040150863ff8803283f1694a0ec24524b92fae3d287a317d5506e4ca8202a83321e446853c983a61e949e48202a7974f2c10052ed808a18ec976541780760382a0ac2f306dd504e91d8938a82314cc940540f80621084a06c0cb2817215c4745409a4762382a03c0810049216601b92f10049046e42c811aa80b4bc404654038d3e4972a00c5250aa14ffe41693ae90e721cc1014bb9a5b62ee23f6c267105a1fb29fec18b039117c613285f0a7f718c413953f984e209cc00c92a8a7ef09942f753f5887614123d6c7ad05754fce21b847aa7e3175427453ef890a1fa29f6c62f0d054f6e0e993da91431b1c8a688a10de9076e0ec81db00494f6e1ea93da924f093c1b282e691fb249c47e53eb83ba4cca9f4c801100e1f929f3c85712b11f8e3f18547043d4f9624393e38d9213d29f0c71b10250b5e36482d6a7bf1c2449b481f8062033a2f8c81f0be14f760e993db8f4a0eba923c5eb248d4f6615383ae8ba7207c2e953d781be05e410e53d5a47625429e9c7a9090e16329e8d22106e14f3e07d84f6a79b1eec2d353a98d8a4ea29e5c87310fd4f263eb899590f626529e3c5d709d14f1611f8249038d4f0e32393c180a60a429dfc6d30dfd4ef63238290a7771944225425b84b617ba9dcc245025d4ede3d1858ca76b096c2e685eea767236c4c9499f8f4a267c36382a72737257c95f88c927360b5a11ac7a50fae08d44c492bf05ad17ce12d85d10be54ec613287ed8b9217ca37cc4370a0a20342b746f38df21fb437953af84ca49c22e9c5d327394eb63f482f0a75700e413c53a981e613d29d3c0ab01d1) (ReplayFast.packedGroup 6 0x576c46f95e3883a5786ade8ddeabb737dc6bf862905ee36a425f868d082617ac2f69259092213b46ca810900aa33b497382690c6624daaeccdf71afe18a417b8da9097e1a3420985eb0bda00b4234898511be496424884ed1b2a04246768269008a20baae8c2131ab5570e94f88e4ab7b570c2298d94aa8704dc190815e9333130495842778bda17acace85591b2a0424676826905ee36a4209882f008209dc97342f78bd617a42f695c71a0a26646e982f7199e051c2a285471afe15046f58dfb0c3218ac25880ab194200c4ae788e3255a37dca82c2c32a0950ce2f585e90bda12ac254802317df18642a042f79bee35fc5f78ca1005e17ac2f484191332374c96b8d23026e17b420782f70962008c2a087151bf6262c190842daa8623a217bc629081e571c682868f17de3284017809b0bd617a420c89991ba64b5c691813704d6567430a86190a8200844c5929d25ce237c4748d95105e219c216815f05ee24da5f7c5eb0bd210644cc8dd325ae348c09b85ed258202ac6fb84b3096235fc307862900664ac4474886702be0c5c9834999ab3a17a42f68999194202ac2588615135317ac2f68ddf2a7656f24ccd5c701f226a46678df72bb237acae88d05101620142f38241048e05dc4cc8d5b078e1f3c5f783a51a4650cc1ca840c933305c40bb82c30d1e4bd46fd8999129e493441483a307ed57464d48ccf2ba257664d48ccf1bee5674ae38d050d1e105413585eb0bda15246bf8ddf1bf618a44c585590e0e237c6ca89370c6654eaae3c5e90bda56ee05a869f096156d638b8312935337dc4d4802f027210540ad927b11ca262c6bf49a982aa03e4ace824b0bd609042f681f71ab626a46fd8ddf0392071c2ac833f1b2a5754a9d808904ed26a629289a8a95b0c5c13c49a98e4a156e0aa855081f303e46ef4285803e038207ccd7f01f237ec315880f100a1e4cadd87bf2b3a179c2f585e91352571c54283170ae61dfc69e8341199e15449a992d72b6903e66bf80f9295a175c25995bb0b52567462785e70bd6177c2f485ed0e4a15242a18ccf1ba600cc09c85590ab636540848ced1416570c46e88df11d2239491588671242057c1ed8a791502160c3d18284ab8717ac2f6844f08da111c02a8c74850b2054997898f131225ec49d87830d9218f41c2837b050956eeadd80f981f23702adfd5a3097e36a207cc811100a179c37f80f914e2142454140f98bce17b453c40f581ea03e441755bba95a179c2ea8a86a95b52b4adf85e7150d52b6aed95d91bd6179c2f495bf2b8652b412082472bc2356c10f83d9068a56eaaf0c3ff2959577e3189306abbb1f246fb55db8bce28e2aecd5d9199e48d4a5655d99bd6179c2f495bf2b8609041238155043e0fc40aa8dfb2b760c8469195d70aa556fe40588050fbe574466795bf1bd6179c12082470c624c1c650821d03f2282aaebc5eb0bd2562aaeac5eb0bd217b422284470c2a007c25855d3804600840a292e71a461854a9784b10b0e36a2ae8c80b100a4bd43ef55cf89ae4ac2ae6c019096156feadf94acab97057cae4d3730e6d56fe40588050fca0cfc3ef54ada95a202c40287df100a203ca5687951bf6179cadf95c7950e294c3968a84ab7f37ac2f385e92b7e570aae0c3f1043d52b66f585e70bd252b4add95c12b8b1d44ae1ca0b150216b454355c1a95a56ecadfc241048e0fc40bd821eab77179c52954ad9bd656fc18b86312b760c5ca5655bf862e179c5058631260e32840fc92dd199d5636ac68d22ab7b15646ca55bb8482091c983821cab73568c6d455b78496090404581cc85af03ec16b55b5826e348aacdc5eb0bd2179c61a85ed18523064960959aab67202c40295b18ea21f7aad7c039265956b60199235199d56ae981815aab5315f4acfc91f11c15676ace959eab4f12d46e055a38bd217b49608ca128e713646fb54358f5251cca1a559fab46567aad2c08b025d568e6e085e70bd617b46148c390a1a144460289fd0116120aad0c5e70bd617a461a559f8bce17ac53e559d9022201437f559b890e36a2accc573167d565e23d8090ab2b17ac2f487010e0e3264ac9c1470a8156462bb8bb2ab1f0c740b0558d828a4c62a9cc709026e108c46f88e911ca22b44339538ab17106c96b5589867a09caac3cc91021231faac2c5eb0bda113c237845518a23244ac1c055088d528631285eb0bda5284648810918fe18ec334844f08de111c02a8c50ab031eec0f483c6a4bf18ac4b58973115a239c92f8422aa1f18a4a87470d8e1a1e9418053bb80be4eea1f6c3ed267d55fe411879aaafb04dc384832102be4bae9758300aaf75024333557988d618943c082990cd14ee611d93b8aaef188ca5c426584ca49c2abac3a3057555ce323954ea85b1d64a16550385b60a42262c09d098a540aab8c645089155be30c82ba9227244c45a556d90461e4cab5c80d0dfd55a6297800d0869559e962955aaacb1dec2bd5563865207dc94155618ef61992aafc2db05721854148555d8d3e12baaadc4d30dd61ae2aacc4d302320342aabc09d098e032aaaad42b06b1537634686eb29b9551604e868d2a89554e31c8463008e10caa7dc63908c653eaaa8c3292a1207dc4b98865250520a634782c31051553e1ad8292aa9b1ec43f0554b8c765102aa4c63908c619a2aa3c4750dd6199a419c8891065)))) (q (q (ReplayFast.packedGroup 6 0x179c2f48acb0bae51cc60d400781de35fc0a38ca100620044003819b03da069466785470a920d3498c8dd31bd6377c0a285292b7a348c20f93912a5d069607781471942004400385e70bd2055c0fb8d5b06922ed2077c011034a37ac6ef80070a92333c0d58d3d028e328407781f707fe356a077c011034a37ac6ef80070a92333c0d48c750a86374c09c8d7f028e3284018834501de130420f88e910ce0584293c3172929122600d9346834b35fc0a38ca100620d1407784c1083e23a443380110bd617a42c38dd308364b5c2a387151a46333c2a0813703f2006c0b0831724ad03be1a28d7f028e328401880111b52571c682809b01de374c2a385432866333c6f584b303f2107c47488571bee0b0c06740ef828e32846d495c71a0a026c1358d7f0062103c0088007189e177c2448deb0a92333c6ef81a5033e04e46fb84d9084a237c474882f10ae026c01882c3253a033c06581d70f5225c4077878c8913051c65095c71a0a026c1a28d7f006214a420f88e910ae37dc31482c30d1e033c2d69266868b57846bf4147828e377a10bc97b1279054e2f385eb1809051e1a28deb028e175cacd85ed0bd20d146f581470bae4b046d480070022152466781a918ea35fc01985431ba656f420785e70ab236546fb805525ce18a4adf868d0c66108c4da8c1b11be149c49b4147868a37ac6bf8011000e066c2f38df702a61d0c2ea95bf29aa051a0a9c011000e0d146f58549199e06ac69e8d7f2b7a122446f890b02a60cbc6fb86290a86374c20785e70bd617a42f685dd09be36a434682170ab226a46ca8633021233b413489370a4e2b2c0ab8bb4842f179c0088549199e001c2f58ac902ae2eca0a9c011068a37ac2a48ccf0a86374c09c8d2302a6085a244cd7f0022152466780330b16108a0a9c011068a37ac2a18dd31a461c3c1368549048e092c0a98007199e06a463a80351afe00ccade840f0ab236546fb841700aa18a497384230c66237c012893701521a3c68243458022001c0cd85e90bda14a448788df12161224494892d0a8e00ec6e98559068a3654ae9817e925b24a400384890aee14a448788e910ce16a46bf85eb0bd2333c2a680330356106c96b8d3d1a4604dc4968d5b03f6563a496c011000e179c2f4833f125a055c5dc8743176a16b45dd492d8022179c5678747260d24a60038529121e239449885a90022090412381ed0b7224a4667821f035606a469e8c75067e00d492b49298426356c3e78df6891314a448788df125212221a2c011100a09041a58345081924a697a8010921f35fcade841d0b1718a46fb45299afe12cc25e95b8891317a42d4854d0bd6004438a85410046333c20d92d71a4604dc1368d7f006656f4207824b0bce203c2f68c29180a30d423d81092a7633b41b98615179212c46d48489105e09fc59f44c589be4b0217bc04d0c7e10ca10bc70f0a5d00466bf80110966568cad38da8802300446bf41478bce17ac60c40119bbe00440198ccf006232846fd862b100a203cade8793083a23944ad95ad1a7a1dfc0a383252ba20bda0a3c73517721c2419b8d228023051c292855b1bf6001c2f385eb199e004410b8ddf0efe15dc69e83411765085e00881470a4a152c6fd872d000e179c2f58ddf0aee30642ea8c3c8023333c6fd81470e0e004431592b111ca256c46f890b081e001c62788050bce177c40785ed0e5e1cd4aee8deb1bee1f2c6ad82170f26131409881450a5e348c0c1826d185e2b3c07a825103aa4f2a262c317000e066c98c42f7862e001c0cd831b2b19051e0088dfb0c564ac4472895b11be22b44748007189e17ac2ef85e91ba6106c96b8d230e1203e466781470a8a15046ef8deb0c220bdcaee872e85ef37ac6fd8709000e15dc17b831725b90bde2f385eb0e6e2ecc2d6817b159103e638488670c56103c190879d026e1cdc39a825103aa1c3418082ff0b5a162c1ea8181125224b445e88d3110251ac02493dc8023001c40285e7101e17a46ef87931882179c2f585e90aee30d2003c2f71b5237dc3468d7f097e001c6f580111ba6161c13b80f91bf61c1c298800f000a124c947842484ef12fc346890f248223dc47284930006109207cc0f902d34bd466740f99afe001c6f580111ba60bdc6d485871bee12fc34680330272109446f88e924b2242c43384c50a62057c6508707062e03e2008c0071bd637dc17b8da91afe12fc2f585e908364b5c6918011199e00cc09b842511d2219c0ad815f03f20c5c1908ca101f3577c6fd40118bd617a407c817702d2150430892dc800f001c6e985450a52333a003c2f71b52001c00895db11be37dc6bf86290d1a104cace8277199e15246fd8707126e18cc4d44277800e003c00195db11d2219c0ad81ed04ed370630782ba84ef055417b8da90146341404e8ca101f2567412585eb048217b46ef81c70ab200d46ca8055088e022c04a4007abb6237c92c8df705ee36a46bf84bf0d1a124c0038ccf0a5209dc6e945299afe00ccaed88e910ce17ac2f4841b25ae150c69195431bf509deaec8dc0800f0bdc6d48df70d1a35fc25f95db11be49642498629082603e4ace817702ea15146e98ddf0a52149c2ac82771b2a001c016893718ea18ccaf1c05525cd576e6fb8d7f0c520bdc6d484bf2bc557666fb8d7f0c520bdc6d484bf2b3a14a429395d918ea) (ReplayFast.packedGroup 6 0x1f843e589b8937b054c66280070c4633c44e08beb1022201425984df197e32ec66a86ff198636a4209868d0dd634142f585ed04d226f465584ed199d341644188e7083933162f585e90e0e1c24662958b195d24b60038153125a32ea0a9d2f5000e2fac0a98d05125b36a4402880f0f2a270401e80070bd617b4650892d08f64db4a9d4d059022201437f80070bce203c6c18d2d1ade1bac2a487951b0e1df4622415397d6151400388050bce203c2a487931a7a054c6ec8d731b9a1dec2358c0a82a72fac69e800702a634146838d8908ce359a69ec47b1a0f17ac2f68d072a7534164078549100a1e4c00388110bd617b437f8d05088a341e30692de9a0b36246cc8d9d1b1e1bac3bd8c0e82a7001c213847b1902054c2ac8de3000e204440285e70dfe36e43758c089903117c22a8d7693832fac0d28c7d246a001c65286210a8a326420a8c85138231fc134863b05321524654877d2b2a323ca508941126e311c3468c812b8e324a67fc68d126d27066428ca5000e201440792f50f2a2704627c6eb192d270697a8ca92b2a001c3be85ed0bd604246488ca50c4218e42a28c99082a17ac6478c9b2b0a156433289c1128249544858c4f126d32f62ac8c9a988f09ac31094da97d737ec6658cd517d633643e4880b100a1f7c6234cad867a09c2623ccd5000e204440285e70dfe330c3758c4697d7069463e887b807a52d22c5c03f04e906960d2858b1a0a001c43d85552b8e32b43478cf10c4210642f585e919761544207898b25ae237c6ad8cae90f734140d280070b1621ec2a18cc5082a571c656868f0586188465d898b11c64ab4aad8cc290f70694318858b1a0a571c656868f000e33c431084190bd617a443d8cc525ae1c546578541003632ec207898b253a237c1d28cb71a7a09e243dc1a50a4a15320d2c0070b16188468295c7034a151467f887b19f225c46b9826b05861a3c20a95671add21ee0038d050b16069467f8cbd10f6571c2a48d090c4200c4235803f0ef64aac9bf487b800e162c310803109b234140d28cbd08d6108447192ad11d2215c46f924d081e33fc2d488050bbe203c2f4826b01360b0c34785491a0e20a40659267295e1ae449b879307f20e8c5f581d307aa094c37186e90c6e080443d87fc99ff32f42a286212b8e1814380944d00621364235842111be493467f87070e1e15246938d09028a0cdc41483a3062533fe310803109b2108447192ad2b8e33fc161955b1b6932f62a28cbd1b9a1c1c2a48de6a89b15146b987070a92361a65ecd772b8e3404207862104d61a3c4c588df126e1e3631d863912511cbea0486da834b001cae3944d034a340467c80311a06136c310846b084223944ad878d0e5e4bd4684472f8f921cba3c6c701068a33fc97a87070f19069600395c7034a1c041a2950525ea1e324e2d40908411e366f38cbd1be50696a2680070c42202c402880f25ea1f7c3c989c52a861e340d249c58d1e0b0c135862112e235ec6c384db0f9227144185543881e1a3c1359568aa0b1a3c13586212a86103ca8281a51b9e1c1cab4d31d1315550e34782c304d618846b989711af6105426d87c90e0e20c2a26d5c7000e51343bd8d011aee376ca82c40f2a0a4adc4c5544dab8e001ca268d011aee379c161803109b20d34aa1844f08aa57546c755438d1e1dcc31092671a0e1efc380930ea89b001c3c0944d1be634eca56c63125bd513600395c725ea32f2683c68f04d61884207842111be238c49b92ad0caa1ae265ec4db0c42361c684803108d61084161868f11d2499c42b9543295d162e003858b0c4a360a2c5c0071a0a3354a568dd72b8e341c65e858b0bd217b4ab484a90d12183c6c1803129de105413589370e1e51346925569aad200c46c155698966001c6828cbd2ad210846c1556991ca256c66a94ad1bae55a4ac692f51bfe1c1c39a558dab1a37fc967877d06823502ac6c6311bc61e0496f8d40aad3335418b92cea95b00fc65e83451b06151c6f187010c2218940188dff0ef652b49bf458b8bd617b431d86390b1532f622795d51b32117c6f14447888e115465e55438bce17a42d68b88aa6b05140bf54ed827e0c02a6ac4ed05ed0f361e69534a8e7502421154338cb224da9efc46f13094f7631d804505360a1a6e9c6251ba529de276855914ed4d1e402824126330d1c2064d059a0a37ee40282411bef377c91a840c9bd711bca764ddf807e490a6e9c4211b5311ac2338db89b2b130423584209aff502c2104d5b84da24dc3878709198a150c66c4d3d86620d246578cd904da4f7a691c03907e209c2682ccbb19aa32fc00384c10172204440285e70dfe330c27286eb1839111e2f585ed089e11bc223805518a533c62f585ed0c7618e46558ccf821232f2650cca10efa1dec69c4ca19bce1e046a14c758ef6368a627c6050bfe55a24d4c06b019125c62f585ed0c7618e449ecce10212359a496c5e7181524a62f585ed19d204246c7490f80a602423c6c6250c0218ec31c8529006217ac2f695cf11ca256c39787c90b1733c40848d988a5317ac2f68cf3021236721a2c5eb0bd2564a19dc145062506962f585ed0c7618e40b4cceb021236420a3c34904f103be1d2931080231c5c0a2833b0625001e0088169000e03bc0a385e70482091c2f48155034a087456541a5800e03bc6bf81471942)) (q (ReplayFast.packedGroup 6 0x476423195869d5756447558e9908b63a82ac8d59323b25644ac355939d563a52ac8d1d908ea465aac6c393051d561eac391b0a3b311a4ac651d1a3a2115422891f6a3a3476423391d0ab1f18ec143558d88de115c8e6558788ea11748cd4eab9d563ae422a8ea69d57119c2288eaaab0b1c7c18955758bc630eaab4c6d50c39559e404925caab71abc40b86f4aa8702a415d550590361e4aa12c5e92849538e12c840ca9431d2c3cc52d79b62571c6844da38e120bfa667c4552711149e329852702a532069608da298d71564a4e452798d656bc2948ccf18d64b5c64086250a4e04c493f94a08a4f149c9a954a1827204dc68c5325872a072293fc5eb0bd2376e38a8540999f31546358529084e17ac2f486530336333c38a85410036014cacb4ccf98d64b5c2948c810c4a00cc21188e12476333c6ed878d0cca199c1c492e71a71376e6678db90dd6378a667c19b18d64b5c2948c8118aa109c2f38653199e376c2ac8dcf17d6326423d8db5099a49fc5fc85d7156d376e2948c81084e179c2f5865308f63012667c1550b521532635c155264a31ac2d4854d0bd617a438a85410036333c63781a718ca34e2667c5e90e2a17ac2a0801b035606a46328c5898d74c9463585431bb606a46384c6ba64a14a42138653090232042f385eb294206a46678c6aa94331bc0d38ce31a714c960aa82410496071c29484270ca6120464085e714d14b5e2948c81084e092c2f382410ca635dca508155125254146314dcd8e2e1d52673c631069209ca671c631068609ca66dc19b17d700d45f54c658c620d0c13c4beb80a62faa62acce919c2194c0a9865319c618946e6852908be179c2f5842311ca256c62a8ceb18ca339c667c559180931962f585e908364b5c2a18cce98ab14a422f8dcd0bce17ac60285a90ca6338c294845f0c4a108c474886702aa37342f385eb0bd21564673841b25ae336c2aa81370e2a150400d802118ca315493f9353062e577a93fd32502ae1d2c5d34c55826e056c0cd81a901223152632c5a902aa179c120824718c9373629484270ca611ea6adc02300360382671c03302a5333e66d94cd19e5319663f821d03f22ada49ec509166d24a63188d06918300aca7145298a52189449e452999c631943298153005617ac2f6893d081e11bc4c388e910ce550c08488c11ab614a43188543125233ac0d48cce8a5323046ad893d081e338c632898711ca256caad8528918324f42078ce318ca261c472895b0ca6054c93f95671b9a55a429494cd118155a649e8ce318ca11bc329815324fe24a40d49353062e4feaab3d56706724feaab3c5250ca6156c0a948c1881e261c46f890b115a11bc190951726a60674460555b8ca6054c2f585e908364b5c6e694cd1251333e93f935302b60c5c0fc9307199d550e49e8ce318ca11bc329815302aa092c2f38241125254160e38481035229a249ec5eb0bda24f2460c70f05fe14bc0c2875d118149fe09c813724fe356c3908dcca9b70d24a4a537f8dd6366293fc5eb0bd204c409c85411ab5338e6718d8b8c1a341e01c827499c7194caf18ce300a6362c6e695d71a0e356c6788153007256bc29483270efa359c38381390c4a00cc9bf8735089e25cc048886524fd362eaf18ce300a6092c40782f31b160dbc14954b9915a09b449b83010d1255d26c5d5e319c64d0ca5092e70a520c8497385290c46362a973c3432929362e67187092a0a22b44b594b9125125c601a8129011d1e3632986330c7618e43c68c652bc625c40a94d07abc6536a4b8c63b0c721e346328d8b062e18cc9d594950c2214a4193832119e2341c6e6478d9b160c5c31c863b0c66092c120865300c61e3423b8971053a196c678815302aa06a40e3954325ce338c2408293072e29b2aa1c15302aa17ac2f48017004209e4308863124af15042a849719b160c5c31c863b0c6625c46e6954319c64b9c00b94a10642495c29455438f1a11dc32985ed0bd60424031824b0482054c0aa81a9038e120450d49718f1a018c31c863b049620142f38241101e194c4b88cf1039a1e6c0d88781150925c63c680630c7218ec12588050482203c32994a102aa06a40e389710a521e4c3bd8a2692e31c5c31d86392942362c18b863312e2341e671835b06220084aa749718f1a06a401586030c66341c42588e9130e25c26e6c5eb0bda37326c5c6390c76362c494550586a20d6c689813705fd4e06019842311be22b409b82ff28d64d4a6c5c6390c76194c6c5852912e24e040a954db99c6014caa754a18ca6054a9c0c77b0bee18042359380a557182442f4d8b9b160d0c40888050bce194ca508659255552862f38b00a89b05540a952ab8dfe2eda6fdc8e3255a1ad26c5c6531b16054a6e6cd130212336a6c5c24b048205540e486390c7624a467881ab101e194c402879b0f02179c5424d5b8bd617b467381091b1534f619c93aa9a0f17ac2f6844525ce113c020807898cb17ac2f68c6502123152678c5eb0bda34bc0848cdc999f17ac2f69586998b48ac4214cbf81520ae2655c5eb0bda560a5f5c129011927062f385eb137b564452949b980aa11ea496c5e90bda02ac258444787fe32c20a9c9c110f6054c66a8153000e32ec22381530bda27042f48cd9137a4b0465f84bf0d1a104c662892d000e188c678803d101620146828cad196e) (q (ReplayFast.packedGroup 6 0x4594234917cad8b188431491b881d713e407556c3a43e0732968c985005a4b42563c03325752b0e3758bfa957f2b0c289850d157d2b0e5618507158d483e9079122ad83233c45382d6ad7f3d9c8bf82bf21854ebe40193aea413482460456bd8ade4c9a16ac2a705a93d5e22b8f56ad7711a485456b983523ed2b5bc7450f2d59ce24a8500a67f4d9cb39933ead6b08f4124812ead67031c5c356b18cba1bc2b57c1510aa15ab63d281d3040308043eb5695a8861772b33cc45185e143460543ad83c65a521abd6532ccd08ae1ab822b07595aae2e187de8b9f173c27456a981824f22b53c04d0511486690c93da917f229c45f56a58a1630b28a3d1430ef6451ab51d14123de1df48f5568186065a041e252578b82495ab34c80d2cd255a2008d27500221532a63c017298d3fe675b8ff9228153b638494ec932b20244068994ad430bd4a0c569f94d2143453c569da2aa3cbc26c913286ab06041aa569b988a2a0c2bb8c38ad331924226569789823f9ab4ac53b0b4d5a4e0818500ad2303fc030568fad1e11ac23b8e80ad1f45942368e8ea3973aa475b91ad08ae472ab46ceb7235a11bc8f54ff9834e3fe2b45d431264d1b7e30686de91fb23f45385689a88e071a36fc60f0dbd5a1e31495f6a61f1c5c9874561814e029412744f780b21122214c757085213dc2b056858d320ae2b41c0b1049d5a06121836eac4b106cb124721832e1c841b9567f88de385ab3ec0190571486690c948cac9b055c12888150e5a5932b3dc699056d49de93b8786acf3142424391deacef00f404a5639aa7611ea320c6410d01467e8cf9638ac9b06043ac964caa47548c1f0567586de0db40c98290ace7079415c562fac5e21f2b38c5350ad957be40c872d0d5a57bc3c1566f909222d2b36c80910061f82a0cd47b07aa074ca0c566b8c8219f2b34c4372ca155a636c9568accf597c30e53f78b924fdab32c1dd07d9598e8a8913109b23cb2ae9c33d2ba559860bb8bb8acbf106c20b85688e43106c390861c934f269c30e565d841203a2b2dcb8d0ae62e1ab2cc65d0cc62b9ab2bc7210aa159561798722aca714d498b56518a6a15a2b27c2610be94f4e8f591ad08aa472a47ecbf90af2307a0ebc1d711fa4f4a4cac5a7048615c2100c99504014c7e98f943aa3a3232c43f519fa3a2471c22d919eac9b49dc3c254358bc250d25cfcb9b0a162e7ab25c0c1154959260118021021d50b60c0942cac8f430423790a0ac8b065c1b956438382120aa1ac3fb286959061cb8794ac7f3d943be8f68ac7b384c7b2846f1e8d50ae1fd875d28560612b1dcc090af23112b1cd1d1236958060c08356a65325744bc41ff84a207fc0da44f7846213da90ad329242953e6023960129f158de3ac83810f0d44b68968f311e4a12fc79456358b521382b19c4bf084958c60cb8370a3af3b2c8e2845723ad26762bc899cac1f583c5c643b5829a0ed2a0dc1d5283650ea8ead1d51d863ab42298ea2a3ab47548ce84612375475622b846d23a958be45e8356ac5b587c02f86dd2b2158ae36d9409a812107294ac33525295836053960cac5349d41b95627867a49e2b12c5370049588e35786b117fd58860f483c8ac3f017c14852d1a5a201f2599c6af0d622ccab0ec0452bed494631d93dd24a2199a90acec1242a3a721dac3b50625586e4218076ac33199c9288288ac2f0ae4b0ac019003e0242b09c75903024b8a142c017050958461c38ad6ac1f15dc5c3560d840e0382afec03b2bf9582e1c0838915b1582610c8554ac0f2b6457483811425581610c80e6abdf57bc4bf560388c611bc8ce5601a67201daaffc77d240157f6109817f00460382afdc14b0a8103463ac8786819b034400180ccabef00b4afb55f9a63a4a12ab8c47900aa55c2afbc0772beb4b444c255f389be4a4aaf8c2170f0d57be4b286eeabdb02a4072551baa360582af5d1c923d213047bc4cc5805a11bc02293dd198a01da5a6cae7165e1acc5a655e98066579e38492baabcb015422449498c76119c3338941129248ac47392530841578699884e4abbb1c2409b8300abb755ec21055d9a7be21049ee55d3865a0f12ae8c1371b45573e00f82b8ab7f52e446f55bd8c2218341ad954f00420c52a8bc6252a2d226e209889a91330b1444c5309864e4c22933c62924cd541e3119506933300cc4cc4d9580623652039c29700e5551e3109546aa8300c4aa0550986525422aa8c6272aa155660149558933f0f4c4cf52618642498291ec321247956563149594999f189466755798c7655e2ab1c02f2ac554ae01895cea9ff1884a7f54dd8c5254aaa67c62129b952ae1fe94cea7cb0b04a5553d381f64f920ebc1d727a54f5e2eb93d6a29b0ff48a642ad85860ab2aa5c29b2a9551ee1ea947a9317103c4c54987881e261aadcc039246556b608192d4a4b7208492d521d8bd24872676cc5519d94f7e31293de855b026c34782aca95318aca5455a78b1e12baad1c1070a0150c63b79430ab3b19043218812aa07191ca81559b8b8a566a1abc75906ad566e2999596ab2b12fc20e53e1ab2a4f82acbc1df0b453aa6754846908ba4662754cea908a23a72acad5950a1e1464616559593f6143450055938d2e12c2ac8c6490891561e02c824ea417482c4fa850f182947668ec8a010a2627d28ecc5190a2a3072755d5911d56) (ReplayFast.packedGroup 6 0x12d46698d9718ee36ac10a8431015657cc012814101c537560b28df118e616a43078de9099612d46ea4de98c3e37a491fc5e30ef61074acf857a9bd3187c666c5e5083a327e47089030a361bac6f04c798c3e179465184cb0dd648dc28d4c7382ca327c3178df10c3e31cc63c8de90992261447289310b6237d263cc61f1be200b49c88dd10bc61514666842311ca248463c8ddc993f05946f8861f193e48fc31780390996178c20e88e5124237742be819b011a26e40495417859e0bc2218c5e50bc6010402a84311b2d48fe3178df4993f044430f923f099a132426584b5193e505c9c8c423272214aaa0bc60f1bab37b46518dab2986375264fc62f193d48fe2f2851d246f241420e4c9f806204a464f4df18c5e37c46fec46708ca37726f8c62f1bcb35f42388d74824f00e404840e3806a452427d80ab0b2e093c09380e29a8b085410c8cb92a123512295c7070bc2178c29545b18bc216c26cdc0ab004936162f085e30e0e361421245b18f9216c26c2d3910a55335e2658de082cb05946cd8d84923b242c48e416582ca3612653c0a501564972246c5e50bc21a342464c79835215f2217c5e50bc610ba0b2cdf102ca335c2f285e31bca237446f88e511c2495449089030afa14740cd81a918f2329c0888039011937e631986809be35d246c24daf8bc2178c09c852c82cb05946c24d9b899637f2653c5e50bc6010402a84311b350596ba28c792e9637e4ba49747194e37c401f85e50252250c6fe86130dd6146c480890324aa496447092f3246e48fc6d78d9b01560154a0b802502ca0232ba5d74712a6329aba3d7472e9311946f25747ae8a31e401884cd0bca37f497988e11206146c37595b91bf15d1601f97450bca5d1cba48ca7099a147448188e127be48cc6fc5749805a5d1cba285e51be2147448188e125e637f26f8c03f099212d46f88daf042a3d72ba3d7450bca044408c8ca712a65d1c6fc93df11c2240c28d86eb1bf95d1e25984c901ce08546f8574588e63792ba1c63b08ea552c1c08668ae831c3c17f44938d1a124ab9fc02900ed37ae31d804511be37ac9159440ae7b1f2c31386b685b303ec16c573ba75618349e0562f826a04cc09b962eacf700e4029808ea997532c5fc42bdacf60af492e57398eca204ab9bc5792c6d557605a955cae67017cb995735a13a42a42318e4eac97030cb2557338ca21122b98c76b0add50fe1dd943eae5f1854307868294132a5c0358a08897b404c7f384bd1fe91c6638e871910255cb63238292ae57299c4f6806b16395ca62918905920a238ab93c7130e22204a489c25307ba02fc101452f8e1204fc6d189130a5d5a264df806300d65a2453e539581f64e5269ccd39049d1d863b0875f0c395c96413839b2e311bd636285110de95c8e3ab85770f0d5c863b18792ae3f1d8cb8ec43725125c6e1248504ae330fc4a7157178bf24f9c066407d8aca0174225407b80fa000403d57158692577a2dbc92f0b6d5c4e315879d0e1257229f1c3eb28a549c632688129bb715546ed854c85b31b249f1927105b14ca699487d2ae23062c0e2570f80aa023ab86c25307ba02fca0d570b8d3612a24cec66313395c262ec87e6ae0f20243ff86feae0b19c433b87aaac53065ca189281289258a2b38c5cb28f149c647f88a884c3149c003416384c249c20aec163000a05722c6c4870d8a205c35685ab0f461bbc4b488db11fe163427ac22d09e93d6620b8f589b2b18946ca4073805601caaa0c6292a8154263139508aaa300bcaa856538ece59c2987c339261d58061c09600aca31d9cb2853cf8d924f3aa54c02d295158c63b39652ac3f1dbcb1854498ca2587a1f7c3ef289154961369524aa170b04a8548a187fa2282b16c6890575192e325962cae0705dc2aa5599ab322c8ab07d60f14713d66324861c926b3d6425dc4bb099624d2b7fd6ff2e035c0426584d31e495c0679584d9225d5bfe8a29135099a3cc2b7ec6b52df74adc20e56f9803600840484f5d89be4e9a49ac93509a63d1225dcf5d097613348d34f5d9ea212d47ae47218e424a028e6d1cd232e117c8d851cd88d6114c8e656f78ef64df2b7ad18508ce4582b79c1bd049d5bc6229846b08ca4732b77cb47167e15dc51156eb87a22b3a906d20d2dd63072b76c45108ce45b2b75d20d0a0e30b2b74c0532db924be49788e2957f02cc2cd81ea95672afc55956e795322c4c1e88adea6fb18ac019937d0e715b265a2893d927a2cb25efd6c91645256642b89590bf12ad65ec8bd70a122f7a559cab5157214245594b1783aa074c58b489983ee2262b72c62f0d01380e70d82991c0541a60bb81ca9c8f41a476582991c8d41a614e829720d121364ba884d0559383e70784551c35579e3bd95e6a9af028ca6b56e3834e0d4c50b56e184c60fcc99e56df805a579a757ceaf096a132c7595059896a4162b6ec64b05214b2632592c8adb700b495d56d992a6120a662c29b19895b5e0068074adab132cb4356d3801a4d4ab68cb1d164a142458f5209a4122fe2accd599168d4176b68829d052e4172b68d143053640e2b67d14320720a6c73b56cd8a1a2caab65d03b229e0a6c73c56c9944615e45a356bb8cc6198461156479fca11a471b4e55ac8e393c72d84671ca9591eb2384752d755b1eb638e8f1d02119c74356c7ad8e11d4237915ead8f))))) (q (q (q (ReplayFast.packedGroup 6 0xc262f289bb0bc630a491180250ada05b43b18bb10e5a30ba0bfc5e5137635e42f18c292b362b140aa85330452006401184a70c3a2434b18872302fe0bcc184941917c916862f289bb0bc630a411b811b0282038c299854b0aa2170401b8c15088611e46be84cb1be9110e299965128ba15ac403876b0486488c30e84a70b4d08de2f284431802244c2f28443180208dc2f28443180257945d044438236110c29985a0993f55a427f850509420924636d7310c39244e4898d7508a23632489c45908ca3592320c6d10c81168608d85e3180a244c24a8c6d0bc61682489c5e3193e3012221c11b0bc6110c6028913092a327e64f8c6d98da08de322823698db53045d0cba11aea11a46364ba188e6119463049138bc6110c602811b01c6244c2d382451b4e4972489c11b0b3e178c2218c051012497408189fd0a2a365a33ec2430492559c2d344438236156c221880d0adf202427c948b0ad9110e2ad8441082e046c0718d79023615bc124925d094606442ad8443082e05040b2867d1ba214ac92088e50282059411b8d7d0c56108c01380248cfb156c2b785670882177c409882701c620ac33e456f8ab6110420b811b01c615b44038767094a49742b4c4a10c39129612284fb0b4d046e0a080e30bca17842f1811b25b630d461584a50ab631cc2208c07174215a4489856d020620043b189ff0a3215ba5d0d2db0bc2046c2f18c350bca30ac2ad8c7308820504071880d10061b4443b86810f25244e96d85e10236178c61a85e51856156c6398c07088212944e1814101c649742b4856d10021d9c3b1861d092e306c289856f8ade30fa2b4c5e11386178c61a85e5185611043d58c73180e177c0c6856725d22a044098c410af2207433e8ddc8ab715ac2b48249101a1412252c5e125b6179461585e3186a270c08d80e3094a31ccb34971b0ad512960b2811b25b6178462185e3186a4a045e58141180e156c620872d176a12942a848778bc2310460385e51856178c61a880d0da24c5cb358a810af23772252c5e102aa05dc54083810949156e08d855b12264b6c2f08c0708ca11cc08d85e3186a1d8c98b856d032a154443b8c6092274b6c2f0811b0bc630d43b193170ada06546038cc71aea11a46368877806e02422b7c6830dfd12962bc8d0e846f050411b411ba5b6046a11bcddd08ca35f208dc41b01c617942f085df045e08a411b85e3186a30ac5d08c070ade110c2208563094a091411f8103020e13ec4ff85150a32306c61f8cdf19de187444a93d709ca13846218acb017200ec01a85a9171252244898a8110ee01b408d4cdf8bc2178cb128c34894b337c2f085e3186a15bc2f28c2b0882110c5d08c070836038c92e923f183633bc30e84a50a6e009466bd27708ca335a93bcd751b0211cc2698c61006a323291fc5e50bc230ac66f925d0bc630d42b784410836038c24b85350c3933be2f085e30a6a30d266fc5e10bc630d42f28c2b0836038c66f456f8bc22e8460385e51856178c61a841b01c615bc2828cdf8a6a55a22b7c5e10bca30ac2f18c3501c6092408197310ade27fc40687670a2a13fc30e849718352e862f085e51856178c61a841b01c631cca18944f17962e84b3485050492042cb989237052a306c5a0827d19be132c6775237ae624a24406876709fe37b624b861c9bd313fc280880d1bc309242b845a189fe5a4c36889fd0a3230e22cfc59f0b422024a0e4dd583d24f326d3c5e30bca30a42f08c35137e20243689569187214e4289859f1b2f170460c4d939b4e12d46be4995932a13fa6bcc7b30f6e18726b8c6d124b935166bc84cb1bd9343e3fc822904661fbc93b4ccd9b2611446be4ca38206141264fc5e50bc630646148c050a26145461c95ad13f9251e40684f90ae1247602a8126921b190c3b3861c8b030b6ca24452188b611c46c6414182ca24340a085210bc635d46b884710ef624742bd452182ca243437585e5193e11c4290890d0dd6327c23881650ef6050431180e3099e134c6bc8c8d0b021514490891f1972251c4b68665299a1804687803d120e09e41968d2a993f05944868d750283188c233814098f300f4070491d923a14aa486c90d02ca188c6c08c79099a48fc6f04c7981c6250c6514c77923e25b2639c5e50bc2178c61a8437185524362338d80920f0c9ca8349018bfe1ad247ac90311e9148628d890712421602218c8230dfd10be411972081c7038c639816501c610c42178d8109a6323430784b91ad2530c6b884b3015614ac485896b1a8a24344818df10bca1bac290803d29e910be21880e302ca37c42f28d81085e31dc480851b0dd631ca63bc60f24b2242c2468d69298631da217c0e3191a18bc07181651be21794217851d120e24846be85811ae931de2958d708b03178cab2442f81c636040b28df10bca178c088811918c218bc6be86eb0072146c480890724aa24842178d6500aa02340cd8d750ef61602218c0e3086231ce3178d7c8863038c6bc81650862184e2678d80886335e46f88d810bca1bac28d8907126216c2071c1651be2187c63980e30862132491f8ccc8863187c6f68141899648dc2f284cb0dd6146a071cc7302ca37c430f85e501c61334018923f193e1082071cc7302ca37c4309860f0c3e177c63c8dd5272214ac013802d0066243492088ed11ca10bc20e84b30996) (ReplayFast.packedGroup 6 0x8060b2894282ff14ec60a41658c62038a08dc11b1be2038c0bf88010e46597c0a0841706ae1ffc0b284a3092a2fe429d858f0ada4c5c911959b0ea6152421c4165823637c420b817f0e4605041ab942102ca106208dc17f10021c8cb2f8141082e0d5c10088030236106c200861d094249740818441a3b215ba20dc17f06ae1704a134401905605fa1abc17f105a17840bf8401083612946038df10bc630d43b9880109f22a04a17844106ae5cbc18544f98bc20e245a044a58bc2178c0a08c34883705fc2f085e3082e30d420d8141180d106e20b817f0bc2106c4108c428837106c20b817f0bc220ac61f86af1711106e200841b12fe259420b817f0ff617843f7882b2d6230fa20dc0e30e4a1fe43f7878508e21e0a20bc82d02fd10060bf882d02fe100410088030bc2270c62088232e3e30fc6038df10a26146460d89ff020614846f6925c880317842f18c35104a30da100c17f105a100407187150c3605fc40188010bc2178c61a8201086e301c20b856d25024c5c121823d04922f2c540925d0932488c3a0873f0e764f5c5da8c4318822b2c1c385792c99105e20085e102fe200440180e30e2a178c61a8201086e301c60d8513187e1bf4185440181c61c540bf88030ffe105c24a841b2902168cacb823b048617bc071873f0e821c5c40085e32ca630f460c8ac917662f9c2d783db1a3a355417a8bc908020dba20dc17f0ffe200c0718715082e1254251861b0b521f6c2dd85490b8a1d0439d841b2c62594c0a0922308722b045388bad11fa055c66344398b4a335c55b8a6902ae2e9a20dc7f5045e08a42f18c3d18322b245d98c3b07b64cbc4c988792d66080a20bc4ff094a4972100cde10a0905fe07192db0e4605fc38a8711040237a421b84170cfa15b220bc0e30e2a18442f085df180e1cecb93830b0ca621da100c0e302fe1c5439185df2e4e13e42ad417f887205fc39192db01c6105c3168df1040205949f984198b822fe2100c0e3082e18b49488df10c1e183421c817f0e464b6c2ef858f0b2e165424a855b0402129421b853f17f230242b385490b8a1d4c28b824f0b4a2adc5d389ef04ba055c53444178e4610e420b85df09f5105e20d8419082e265227dd5690236327c6bc861d094249742b48812887305fc39192db01c617842ef89c30a86156c21b8441180e0c2c6f895690c3a10e43b1972e887315b4124925d0d36204a0bfc72325b6038c2f085df02fe270c27d8439086e110427c8c072e4e37c430e869b092e306c2898c3f25221e24b9744398e46038c21c87150ab510e696d872302fe178421c84fb138655a42828249020627fc27e8c070a2a306c24b8c6c89fb178496d817f13861c8c21c95690a0a092491b853b183510e607185e10c5a10e423d8c0689f74b6c0bf85e102ca138460d417f8e4605fc299859e82ff1c8c96d849502fe091427e942909f505fe24a84a10e464b6c071852102fe201c40487130a0a10dc29fc41901c61874316853f0ed505fe24a872325b6038c29985a30486251c282843702fe18b429d876b86162fe20bfc17f0e471c8c96d85e30bc230d43b5849509c11dae39192db0bc614ec60c4723a5b6178c2f08c350b86171461e8ac90e460f745c3472381c64b6c2f185e1186a170c2e28ac90b82306461e85a90e4a1fd411782290fde1f544c988790406134c2668d808c270e3c97e45a599a6132c65c45a183d21eec1e24571873e097c206456f97f227bc28b8c088ad3201c2b184a489f7040c12485df102615a420b844109f610dc0718d790c5a059437f91d917f115a62b8859909fd14ee29d8d448a97275c28b8b448a7f177c29d88130b2a351229dc4c90c25148636c84410a0910e62908ccc861737f46f2417f8a0a110492e84190bbe05fa11bc4cb0dd635f20b2c1651b5612d46c04201901a15bc2ad417f9af2204c92e87670ad1059625c84cb1ad1050640188012e39046e30b8441193d038e96d817f046e046c07181650bc6050429d8417086e10ec21c8d790a96154425285a90b8617042e28155187a3064564853f0942128c27c861d04021c8c3b08c3b0e5a2ecc0be945a8403178ca238a7d02aa1fd42ef822f04521fbc1798145283200945f3803702fa00ec185848317662f2439683db06f255d4100878b2e0114fe2f182291baa49745f3880d2ad25954a0c453b828205fc08d853b0946568a29dc11b01c608dc0bf847d0bc6156c4df85510a7e1ecc2a585c1183200dc29d850525aa203461c87230a2e0514a0389fc8a7700dc2f189bf0a7514fe01b956909fe1414251853b8206042ca23808c828305fc11b811b01c6177c20d814108fa14ec29c956909fe1414251859b0b1e08fc42c85548283106c0bf82370236050407185e3086e10ec21c8d790a7255a430e84a124ba091411f82490206041c2d2853f0b8230646c98479167e5a2463384b518c114fe2f189fd086e14fc64f44a783c600920bfc5a10bc6179461482370236038c0b2848308fa191421f817e875b0e740e543098a2e30b20bfc5e5137635e42f18c2904525044299854b0aa2566c5e385a90b8605545628c3102fe37542d383ad17ca079c012941902fa0bd45d8417f8bca170c61889bb1af2178c614959b158a05542e085a928222f1c299822924da165c0bf84ad0c320c2400d817d17620c441e496a117c9)) (q (ReplayFast.packedGroup 6 0x3cca3c2c34306724a623a3c0450e8d1dae00c92328ea718bc96f4747852e53123a0c4d909a643ca39dd64b13b91c8e33a87608e2b02d434f82b88e271654b8547118302539cb00467d85821af491793108c37074c1ea82028bdf16b4a0d4571904e15c215ec2b5020e0af22d3c7430fbd0a0e45682690e1204dc49b882f0506368a2d2d51d0f39168e30b86110d05167e38f83148a071554ad38550844f0b84148411fa75e140a08ec11d044e047a2b7c3fb030222022b4ca8314e2142453c4567913a228a2adc7b125f514fe312846f29e108b613e822c8a770a3c14686152b9d0b4e161908a8463464c161909a84030f3c100422d87a61e9415382d3045a08c41d7947506b114c615a80ad2d050b4e1e982a70f4a0b4c45288a3117a232c28ad43d06b113f613e899c894f129c7bc8f5309963da227dc4d1099e3d4227cc13f2e81129e25384cd09b247e2253d1c909a646d2252c4a5099a13648fa44a5a38a134c8d844a3901a5ba41b844a1a2ca457c22d915a8193133401884212816032211bc4cb046d126e31486250c56481a222d2c309a6132c7a54443a8be2e443598c4a887f1854307867e887350c4a24961e88331d941b743c9860a0daa195c1db04350c2e419828686130cf49d042ff805e07dc067425b8c76199a11bc997099a13247b9422f8d1e1af2115c41d26f6541a0b4c63b06a60a643348941245622b4144800d05fd02f6184800702a602f4638803924f20c5c6f782750c4235ec318832b0066374c6f988e5045e256c39b95070f9634ecb138d56817b0c240a9802b02d208ac0038dbd1af6103c195862527be237c47488e124aa212c91d80bd2a020c2c294809704d220ba05ecd7b017a0c240a9802b02d2001c11b8dbd0536250c294860f04b624b46d2430b8612001c6bd832b27be238491d88e91096237c91592550c4a02f401e8153005605a4a2682371b7a090412395f72a0201e408885292e86038469d83ff043d02f66de8c9d02320904031824d025e091c184944d043a054c01581690456001c11b85eb0bda35ec207832b0c4a4f7cafb88df11d20a6c42b8ceb0616042423f89a5139e02f441743099b7a18bc6bd832b12a6327401895b918e2046418488e910ce215c185923304e600fc18b8ccb04560f2405e8160861335ec4a9830919390cae6de84cd0656327220bc03f246508de11b8d7a880309ac04d882e87930c5c207822b079237cc315822f250a237c47488e5115a219c4ad815f02c21cd40fb8d5706620cf468f8d3b0702368a1e4c22b062e0ce41a48d1f1aae09b40fb816110ba20bc0b495b918e10cae2f485ed096612d49608da48617032ca70809d1a06571c6d24309931637ba17ad40d130905a62f585ed008a011c0b4425b896a13b46e9928b12cd08de2f68dbd1b52114423480071b2255c4638423387ba4a7a115c139026e08aa117c7090e0e08ae68f95d71b9d08a6383853084030dec17a87a50e5a080445c832a840322ec464822a83cf5124086973283670ffc3f0417f8e8e1cec30e41658c8a1112071d2db01c5046e2df825a81c7046c07185e50bc630a40b2817f158a105c185843f087a06ccab886530bca178461589bb1af2178c6148725045e08a43f7853325022f1c0f38a7904021d0439f873b2ca62ec46188c2f0486055c1ed946d175226042d4942283cf14cc4dd818d03ce168c2a4825f038d079e0f39447262508062f289bb0c3a178c61485e1185614cc9408bc70ca635e439287f50fde0804617946d12ee25e445d895d2c020bcc11981e903c62f9417a8bb10ea205f4618854d07aa16a43ea4233937635e42d385a3269e16a42e183c918622f941ea87d4840314cc2ef87632886090c3c486970b4d06ce0b2811b0bca178461589bb0bc630a420b830b087a35e40bf8ac501c606cc3b185330e761d2ca2193170c3a2ec41218a7902ae169c2d1849b0a92169460a41b382ca046c2f285e1185626ec2f18c29082e0c2c21e8d79087e14cc24181b314f24c5c0458089100220344fd81e30b46170460a86ff0611078e0f384a68367178c2f2811b18520c2c2f08c2b0a66105c21f817f158a26ec11487ef090606cc0f381e903c62f940128037010e00d42a689fb0b5217042e18c1518620804b5441b38bc6179408d8c29061617846158c2f0366510c40688012ca614cc9408bc7080205944dd8417087a35e40bf8ac501c6168c2d385c10b864d3c60a8c310eaa1bfc20c833f185a560411b84388367179408d85e318520c2c2f08c2b0a664a045e3840102ca26ec20b843d1af210fc0bf8ac501c61c943fa822904661fbc12181910b46169c2d485c10b86120c60a926d1862018c20c841b04021f444c7886d117a06ccb00815705e62ec41e4833f08732f941ea8d5e883700d46cd44199a56132c69f430b8bca046c18544178bca046c20b830b8616300220bc11b0bca05944dd85e318521784615847d082e0224221441782ca046c2f285e1185626ec23d847d00c6178c6149431178e194c07187250fea08a411987ef14f2100420b8763185e51b44c0897910de25740d985330886055401a854d0b5217042e18c15186208043e844178bca178c61485e128ba30aa200c37d166d0c2e08d8ba1061655c4489420189a6132c646417f823617942f08c2b0b8a046c2f2817f040213a21abc92f0b65) (q (ReplayFast.packedGroup 6 0x7e460e93d7101620143ef8ca52582313c00352c18b52091c120821d25824f5e25b85e70bd2308460d85ad158133562f393d725c233529ebc5a927ab054c40588050fbe4b063a892728fcb16a440588050fca4b029e6c80b0b523602960d2c1279a3352960c5e9096e16a42f382472582575c9ea92e11842306c2d68ac127ae27fc5d653d7862e577c9eb53f3862e4c2a9ebcd25064237fa9eac80b100a1f7c93f8d812a194b062f485ed258216a4405880527aa36b43f293cca7ab4f5425b85e70bd2161c60d53d59bae4f3440588050b521f963f297150fbd4f4625b85e717594f362f392e0a76f197c59653af896e179c2f68c14a6ab0114023852889b71c1c38484d19ae6575c68844b789a212dc26784c31b4112de6d684b71b8d13462f485ed2582136c65284d11b8d136e26784db192d1b662ea874326a916662ca85988dab203440186d90daa4e763a48796a7370e3c1e2968106de1ffc6d553918032007c058808d03865bca9c2c03528091d263a4873d0c394d7e4158718a6975124a18532f8baa536298ec7090c4e1f2c347873712d6493445687faa62f18ac26a87c92b861092316c62d0f1e373297dc4df2c094ba6a908288a5bf1d8c3cb52d58b921552918c22f246252fa964c2a72d8251da961c05d2b0d4ace2d6970ca51f2084ad8485990b2087290ec4af0d361f923f1c2552696086a2e3c25910420fd40ef921d0b8e1f8a944c10b004949de1c893fca4e317543f3525f84aa090c10d80d301b242c292bd4490fd25cca91fc51113ad48de000800d02bd48be76191bb08d247b23d7c7af0fc113d62d586c509e9489e40b86ad2875488e3158735158e25cc289951ea443203440187948cdb0cb4ade82788cd719b42fb866a8e471924938401d803a1c8a0bfc01d02fd106e00e841a9af300746bc490d803a24320f1c01d03c50cae00e832a83b700740ed4761803a1d8290fc01d27a1483600e9704a4170074b615209803a55a28f1c01d28f9476600e939ca3a70074a3751cb803a511a36bc01d0dad216600e8858a34700749af47ab803a1eaa8cdc01d244142c600e921ea07b00749114025803a009230ec01d0c391c7638e85910a813dce26384d920993d7e9ea86649eb71d8c3a587969d4f119c4a44df39be622d26fec629136d37d62cd85529be7242428f4df1826e1c24a924def8cf61d8cabf4c3f8c5230fa0c9c827032537ae14b8dea9bdb1ebcb554de9a416532a3d8c3950f610f260c783c89983038c6604d6d81c635b2634c0e318d136fe0718dbe9b77038c6dd4d3381c634ca67dc0e319f532560718c949b8b038c6e24d9f81c6367a6d9c0e31b6537260718dc89b6f038c6db4105803a041207cc5e101f137961fd96129bc3495c2aa457387aa5ab2214c5730851377690692089bab178ca15489b84d6226a6e8c6290d69373e3a08f108207040c92e4d1581c634526a6c0e31a9923de47b94d69b7b0a9c84c4dab847a10326d4c2cf2565369e12f933c9b4b207437f4d9b8bb613a26cbc5bd0961364e2d484e89b23175c0bd8554892b1254a0f4ba1854e1b1c9cd86f0878b201c40083e517420f126c6c3e72b0136061fa92fa9afb1c2492f87349af70f141e0869d197d35a60198d689aeb00cc09c8d69ab56108a6abd1cb1aab355c6aa846508a63a9a6b2c5dd1bb5355e6aa8e9508b23a626aac46108e611b48cb4d459e7245ec0fc8fce828305049484d3f9a7e3a0423191649a7f115c22a8e8e9a7718ac2114d2b88de42c268fc76506e12f960168be48e571cac39395f89a3b57ac7af91a9098e3d4a66bc5e519ad343e3128ccf0c724c72681c5cb0fcd33be1ff8fd899d70e0c1c48bb899bf20acb8c44f591fe236c284848709ea4eda66bc6c92a59333612a821b1997090c0e44cc78b0632e6acf841e993f11c48cd4c9d87e25162638c399039131b63b2879698cf091c4094c618eca0db2621c39326b531061d28301244e4c4261fc45109da25249479544986f07741e04c31a7a6114423391d2985b478c61691a3098e3d2a616c4bf09b23d6a615c68d097e1ae2603cef3058a4112600c62905861ae495b898497cb57d403c4bcb900e1ffc3cb4bc790365ada5dac63f2d4d2ea640387e0846b0f4c11a4ba1847610325c4c25907ea4cf2581c23f05cd2b2e36884fe942309540b7821e83270e5c3b2836f06da092c0c992c9102510be33d842e93ff0964ae049fd84aa51524f4cad3071228422bccba70af2294a4e3c3d524312416482851e93871d243cc49bf84fa40f2390c0b3096116662cc8552887b10f43b7872093772034401879a934b57fc8fe499d96960e1c58149958a6e15424c7c8212a9925feb8a960892f30ae415a869d0789259e05a84e492cb19343b1844c929313340188420925b1614a9744a5894a3dd4252892d1ec9228e26588a2925f00c4a06492d894a132c7a74913889a185425848fd8c0a0c0245cd6fb0bf1228e25c91a4910317742c7855090f3142c59b487780661082436cb9f13d120ce3128948904b00c4404c6250c76576a3fdc3a52a520aba132d2990211058e132816301191fe636896988b1b14242c647f583161aea0b4c709063605a23f7d38502b91f563ea87ef13a601c44e347ef80de01b450947d595ba27740358a308f671dbcb22472f88de1cbc9ef47b184be5c42169d15905a6) (ReplayFast.packedGroup 6 0x376c2a6886f006604c418c88e910ce05840fd93011aa510a61a4840c828f313c0a985a90bd617a42aa8ddb003604c4318814709ce203c1258c4f04c209ec1b881790966001c696886f11d2219c0198d2903f6058418b831d11e6342a0e2d3271a71056e0e2854f18c6313c0a9944d0a9e139c0bc85a90496203c214826104f60dc446080b903f200bc0ad885d2456161c483891309c5241e6278261000e139c69682990072359c5da8353265a34422c3cc4f0852098400384e70a9e054c46081f91a5a0a64407824b04f60dc4017815b10ba48ac6558d191ace161c68848c1885218c42a78943191d10a66278153289a153c00384e70b52092c4078d2d0aa6361caeb832706de3444384890712d622b4ae883530851153e2a78033189e054a2a7c54f189e001c312817909664ac44748867038a139c2d4824b101e51340a988c118aa09842a98d3d2bae315c1b7936e9183313ca2685a904f623042aa4d3d89ce04dc0af83190642350a460c4e7101e092c1b88c4f02a6001c312817909664ac44748867038a056c0fc81fb1a3234f409b88c102be115418c8c59195634ba69ecd0d2e2a320a68cc4e7101e092c1b8833911e51d76188801b2659056e0ad815d026204dc09c831724fe485c68c454f989e001c312817909664ac4470923b089e51342a7875d118234f4abc854d8b521534aeb8d1a9a7b18c40e284e718b234f468548c1989e054c003862502f212cc95888e910ce139c09b935302b60c6418e81f91a525c54642483586424de22c3c3531769153e627944d0b5209842aa4429a6de31520e2cc4f02a6313c2738805101e10a43cd81c4885305542c384292bae313c00384e7089e153c6968d0b0c4a04dc6b4935303f207ec1908c851a525c546a1454f82f2113c0aa85870852575c0158063189e001c25981b5108e212c93d88e9106a04dc18c815e836b0a740158079118206d20e2c1550b0e10a4aeb82410496018c27381c5189e001c12685e70bd6091c9938d1b1a7204dc18c95171aed10a62738c4f02f212cc2a78d37085235ca2c3c06309ce05546278007100a203c292854f04c20a6c9db8587279a4ebc3cd93d0a75f313c003815509ce14942a78261053605e4259844f275e521469653af989e001c0aa82410496018c27381c50a4a153c130804500560a6c2278079108609a409c8415105e05e49db8587279a571c259842919f2026c9d78c8ea7a30904125806309ce07146278007102220142f385eb2baa4c9c6c784631bc61bfc6dc86eb14d54f3662784e702f212cc69884291ad54ede273824b048205540e285e914414ebe31885a90bce090412385e9007a5c5410f95c504f133666a193af19b14c6694288df115a04dc98c53af834e31ea98cc7092ba218ac94287df11ca0e04a4d5307a60e00cc0168c52a60f32ec0158c62a60305e42d4971509d1324e31583531af923762f585ed192510b6019842d11b931ae4858c6a989f254c6274c938c8a1132478c559192623c4a4e52dd900a090498c92dc8def09341258241048e1bda960c6470d014a3e3a9944c9baf1e34ab04d9385d24f02692cbef096133566b384591add1fbe01987ee922716a42f585e90bda120c6ed80550046244a664c03302c24c0c20f4c938ab21ca2627cd9302f1313608c82f498371c2498b4bad8bd617a4692958b1bad260639b860525dd153e2d4854e92c70c84b89491998be06a46a948f38c621c5ca4c831091a719743308aa090df189401992b0906b315c9ef8d108fcb006c91947dfa50a00cc21644e789ce1d4c3f2862f02f216a43ef827889cf513427387e586861d723efc03d09d11d762d4855489cf05e42d485e90bda09cc138930b09cd1bde69c8c6f034e332225bc1a903563162214c00704c20d166f593de83ff0d1c1a2417983fe179c25b817908522eb20ffc5e7096e05e45d685a9048e07fc9eb4179862e16a437b81790aa60d1696e862f289905e6402880b0b521bdc3ef93d7062e05e412082470eba087496e861106891d76408880526024c1a37bc3170b521bdc18b85e70bd212dc60d85ed27ae2b043a695df04f21d7400c801b095649fc649858719311d762d481f927a91bde120824725ea577c10e45a787f203ec8e893d8885316a4ad941ff82f627fa0dac0450a51060e00f808e82f312dc3f2817903da4ebc9eb818302ee4f442f3880f183a313c60f81b5276e001a0dac5e7183a203c5bc83d70d8a313c60f88190bd630643ab81ed0ca606d40ff80e70ea656dc34241ff8bce17a460d824b0bbe203c6448c4d07d22f8c3d494350ffa2f144698395282a23ca0dac5e7183a206436285eb183202e405f89f5036a1bdc4b1895f117a4afc0ff891911f610a45fc41ff8bce56dc1ca82e9165a2f144888b9a836b09342f382410bda56946ee4183896e179c0bc81ed275e30743628b7927ae1f940aa85a91016201494793d1030620642d341838bce29c466a83d70bd2306c2f58c191016203c0c194d928fe20d41cb83e9178a2f8c3ae9434830709442f585e71832060c2f48c1b03aa202c40281b503fe21bc0d289810ca65c8c2d3c5a7183d33562f38383165905e666a85e7096e2de43f28155279a4b84610817902f62eb41ec8d610426329491981a499ab12dc2f38ac0989f0e7ca3f47e599aa16a412382410fca087425b85e71582)))) (q (q (ReplayFast.packedGroup 6 0x9ec2738d2d06e21e040d58bb914ba1d441a9930f1a21139e97381c489c7051c05e8549038a092c12092e7039113160e28805101e4b9c3cd44b7823213344db4481828e02f42f485ed09890c3e64d85e90bda12cc25a8c80849b11f4322867e83ff0e6c0ad85e7174d0716240830f09c6139c0ff81c5089e350c0a380bd049a092c12082470a8a575c6588d0b1a7234b425b85278c5620d2240c30f03fe316427384e3049a092c40285e70bd60904123880f0f2e34e4b77854d0a4e33c4697829b0902001a293c80f061e201427181ff0f2e056c5dc84e718b2071422785268a9b0c3c27181ff0bd6179c2738247049a092c1208d3918b20714227815b194226f400384811a5e149e123824d0496090469c8d371a8634b42a8802d1a760cdc46f8c6b1a15120646e801724650716126824b100a179c2f58241048e203c3cb81c483ff07fc27384e3061e120431785270a9a4b7437b454d8a4e203c187880503fe139c0ad824b048215341b88ce9052e103450b8a1506620d4c68d454d861e138c27381ff090218bc40788050f2e4d942f585ed0a99149e293830f09c6139c0ff880f100a1e5c2f385eb0bda1dfc99396ef052e33cc2a6c10908f9149e407830f100a138c3cb81ff02b62ee49a385270bce139c407830f100a138c3cb8a848a4f06c437b4481901e20143cb800702a60a7465081a7144d07fe27384e3061e20142f385eb101e07fc003879518de4c9cb7782990902109c29441ff8c5e138c63d84e7061e056c40285e70bd60904407879718de1dfc9938bb9089e250c2938c570e1210341a3930703fd149e628815b09c631ec3bf8bb909ce090412383370662314c10d8c5f035607dc50744e7861e092c12081cc89c70c3c120880519ce1032214c15b100a090421489c086e70cb4985430f87fe0c3c402880f06e6117e671879286e7338c1b94447867a4c2a1b9c24b04824a3c0e3830f000e204440588050bce17ac3f084830dfe4c9c6f38d5318de35dc6f18db908de1f2c3758c10861f254c939833d06864a3c0a380bd101620142f385eb0482091c2f485ed04361f842ee87e51bc2186427295cd246509e60d4935283ff056c63192bb18f5056e0ff83ff02b507fe0ff8147017a111c13c85432bae349a13cc44702b607fc13c8d2725ce315c0da800704c23444407824b04f60dcc14d93550f1a056c94781ff195e00ac18b862508de261c47488e1109648ec03c866903361dcc1d04279862e49cc405824708be0f1c223830f02a600bc271800704f237646848c7b1b0e105409c826b01364d549d2898689c70c5c93c430f862e49e4405824708be0f1c22380070f1a056c18b82791bb232a46848c7b1b0e105401e89870cda37fc46f8cf32456311c14d94410e020d441874279862e18c413c445f88be111c0ad928f062e090412393f3043606d4003815327f64fcc152831725ae32a4271927918f5138e0fb9355005e02746ec8139082a361c31284c1130e11bc46f88e91aea20bc42b89a91355117e223815b251e0c5c0a380bd0496179c2f582411a9e32dc6b1841502724b9c9f98c8908be1e3c3168d471ac2354c0e384d9265d117e22f93f31912571c6a4809d02b64a3c65b84471ac64b9c62f802b0e2e0c5c00382610f1a4d5414d8269107a2234a2083510eb9117e2238d630c620c5c4058247078e09e2223c1b502a60ca422393f31911111e2f485eb02b64a3c223958b036a054c1948d4f0e0e105400386230f1a117c67b826b09c624dc46f8d4713163582271c68f1ac1117e0da81530652351c0da81530652571c6a4809d005e001c31183171332117c93c8c5e88bf06d4003935511be17a42f5815b251e111cac581b502a60ca46a78139082a0c5c417826919da0d6c16d9382888f07fc6868329195d056e0ad8317088e350c22f8d29065232c498a815288bf06d418b8273088e056c6a181ff1a16350430780070f1a17a42f5958b1a6e1c1c20a81531a5a117c259928511be311c67a83b3252e118601182ba88bf188c3c68707082a179c2f485ed095234c434684bf250a237c4da8936888f056c0ff8d0b0e2e0c5c407824b036a098413d83710eb909e6a4c95b483ff0c5c0ff831d24e6054a0ffc15b062e07fc19082791a52358c9738c5f005649cc0038261053601146a9891908ee01e442588e9130e351a13cc1ff06420bcc0ad8317049a092c1208247101e0ffc1b78d430c62111c0038d3908be337413c972c88bf056c18b93a118b2051c05e85431a6e118422f8d2e88c30c5c31888dd04f3005c13c445f88c223c2223c15b028e02f41908d430a8634dc126824b0482091c293845f1a5e111c69c445f82b65c54642802f0c62149c329815b028e02f43ee8155062e093412588050bce17ac1208247101e17b40e48d390f361d5499386171a5a113caf1844d0c4a108c62c84b7008223a414d94ea888f117c47841ff82b6138c0ff844689c7056c6948cb70ea6054a0adc15b036b0c5c9394179802e0a420adc317000e51340a9832702b609842948d8708aa333c474884b24f20dd466c81b518f5056e0a98327000e0c5c0bc8d8724f2056c63d417986ea203c0a98319000e0c5c0a380bd100a09043cd840d0fba49e49878c571a22056e6f58986828f313ca2685a90aaa051c627800702a6056c0d58179096616a42f585e91aee) (q (ReplayFast.packedGroup 6 0x3264a268753274255c464292f5066e3244654836f19064e4c63f8353197a14ba003c33f000d067e3028736800f0c3c0ff8033000e18942138dd311c64ab424884852b8e12041308299033e1c9416c419f83fe18940cf81c5072213442628dff25ce3502268c1c5190a4b9c6544391838a4b5c9738cf484c312442408485033e07fc0198007084e374c47192ad0c4a09841c88dff19524b5c262c6eb25410e46003826109221204ae381ff0066109c6e988e3255a189418782d985b20e4432f877b1bc634049508c9a8723067c0ff8033000e109c6e988e1247618943c6839102b6199491186eb0e122eb2248c19f03fe00cc00384271ba6238491d86250f1a0e442488dad0dd619942688261098913461c8800703fe18943c6819f0066109c6e988e1247612446d686eb0cca0c3c0e282991a624b9c262cc751b6112460cf81ff0066001c2138dd311be496492a878d061e0e440ad84c50dd6197c26894d509da09842198dff0016488c302849089a3201400381c50bce203c2948d990532578c6a0860d25ce250c3c984e5183d131640888050dfe109c2f384c509b6250c26844db800e14a4134839103fe18943c68033084e374c470923b0cca238c956840f038a183431895e31b323674346872b0d6913462728c1c898b2044402819f0dfe07fc0198007084e374c474886711be49543c68391038a056c2f694d509da33b42198c17246e336c272442783fe067c26584b51b5a07fc0cf84cd09961204652430f872207fc0198427061e001c214c62508450c3e213839103fe00cc20f819f0bce17b425996c9085219ec187819f038a179c2f585ed2dde022c215c87913ad10a62f38b22861f07fc0cf84cd061d109e19f842711c248ec1c881ff000e1e343128667000e071401c819f0dd609d43188dfe884f0714adc839111c248ec215842703fe067c003878d0db653fc214442b83fe18ac0cf81c52bc6015446e8633000e199c33486eb08531dec6f1442783fe18ac470923b0722067c19f80070f1a4dfc333439183fe067c0e285eb0bda113c22884652b06363a176c71725290b660aa9400833f36e416c819f0ab236d416c819f03fe114c0ad8147017a150c2a295d71b96345c66187090a4e15dc56342d99b120b640e295e30c1a250c64b42d985b2001c29481ff0c4a11ac0e28031034a108c47288e112b648ecabc82ed2bc6183469a93ab25ce0cb46e594cd1a2d0bb6003852903fe11ac31280310846238491d95791a5e23944ad81a5038a056c402880f25ce1e4c6ce877b299a2ee41968d1285b307142f695711b11067e0ff81c505da067c1c88da105b2571c24093c319fa371c64b82cf055a4a34aa043918bce07fc22985eb180a109c23d433fab72071216cc1ff08a60bb40cf8da119ca12043948dc7192e495446f9540848309f416c419f828e02f42f385eb09e613c41c8842908560904a6c932f0bae092c2f385eb0bbe203c2f48c3b14fa30d461e8ac90f4620540ea82511bca2f240cf838f06dd067e12885eb0bd2179c61a81d5028e177c179830317ce0fe4a0c947b033e4742120c42b0496090419f442b82b6179c2f58bb288530e440ff845302b6179c2f58bb3038a2014407874b0f2e1e4c1c9939303fe372c672862b0e524a2c20e4391890e5682176c5e70bd617b461442479406307a0ffcd7703fe17b42f581c5089e560c66a41ff848e20142f385eb101e10a4176932703fe1e5a176c429048e361c0ad85e708561dfc69682ed07222e9a176c2471b0e10ac3bf8d2d038a1dec0038429038215442f485eb0ee6168c2a0801b0042023c2f395990d0a4e4c67082ed178209f45cc442b848e056c12588050482203c21587972cc20722215c15b07320e7c5dc4429848e361c26d81c502b610ac0cd80830852359c46e80070c461dec39a8c770b0510a626281c50856066c1238d8709b6056c402880f09a2160c48f896d0e6a10a430f8797073a4eaa214c15b0496090421444d1848e361c0e2815b0efe1dec6968007038215446b7852509da13446b595c7090233e46c18c8f05864c741848d46898b10ac0ad824b0bce09042f6833f176110ae123815b100a179c2f5880f0bda10ac5d88c2914f215dc617839b0f2d10ae6b782471b0e136c0e2815b0856359c02a88dd000e188c3bd873512da48ec6eb86eb1b0510ae2768d6b2b8e120467c8d83191e17ac2f3815b048e361c26d826b0c4e1a3c21582c30ee6583a215c4110e6a25ac4b98937124610ac2bd442997720cfe0bb8c7084f718fc49b424789ce091c0a380bd049609042a481c8848f07149738d771a5a051c05e85e70bd609ec2a48cbb0356091c003826105325bba123c247191e12046b58147017a150c6b981c50bd617b4ab88d6714ee35ba13dc74b048e323c2408d6b028e02f42a18d73038a056c40285eb101e17b44e08bb90f3655c46b38559175e13b46b74247828e02f42a18d73038a056c2f585ed0a9235dc65d84e3048e13143a595710f1e359c696855903562942123c4e31aee051c05e85490a8635cc0e2815b0bda09ecab88d670ab210a4123833f13822ee2123ccbb0172179c2f58241048e086c6a381f7159110a66bb8147017a150c6b985ed038a09ecab88d670ab217ac2718549197634b40d5842914fd09ee6bb84e3028e02f42a48cbb02b6092c407800704c2) (ReplayFast.packedGroup 6 0x39826b5d1f508d248b26b4d6c7058239526b3c05d031a11326b1c8012ad5358600b801f255209d26a9c60d0c2a59f413a4d4f8286052c2a84d49866e15426a3c29b203d350e4a484cd2e513506161909692470a6c4914d3f866a3732025c97d009505e613982710c1a05e269ecefb05823c8a69cd4090cc934de258859709d134d605981e30961337666e920a9a63417c82c90549a5f3abc7514d2b896a1a4c6954d2d8c521f24b7e4d2b814613b492594d49a5309f45df4d27a16200940a181c89a371a7415b4d1985823bfa68bcd17058a0b047814d179e720b0c8494d13a26a3c94161907e999f4c9c66786829a2300b4a418074892318743b484912ce923d6276954511ea147a685cd0b2325343616282c11a02381414d8ee89a17459c7eb852721d534268b38e9108de463a680c2c505823c1a67ec60d29d132268248e910536463a626cc4d058a0afc8444c4da2520b0c83e4c3b991230ec1618c4c99f300fc0bb827099ef09cc138860f003212b267ac4a9296212aa582c1a50aa128a65828a29070e2d3a1b7c331067a0dba38ec71d0aa133ce321877099e320743f04ced8ed24dc263ec249047e072263bcc7d18ed33a64ec806d164d339627485bd2b753386350861c8ad702c415d45378a6e15aa29cc5390bb9337601d81ca99b720643c34cd989e614a42a8485990b207fa0eac6af03a9335640688030f2d333e32297308f6b07fc12787b4921b1a84486416d82da0092661d22f19863a8c2328eba998711b423991b29977201c65d43b9877214c265ed12f0efa46d261cc57518710eee34e83ba99771a843b44cb7ac762a0a3ddc7bb2c4132c629780e88333007c0cc4cafa5324eea1ddc3bb056d32ae24c925c99533db43be8f70994b209c2734667904e199a650c5e90895326e02d828c99133224707846f1ead32661f983e904e209cc00c8dc0992f4c2cb3b894307d6315a648cec3237611bc8fe4bb384e209cc00b8bb2991f0c3c1494c899e863d3c2318e0c990b0d8c0ff47b58f6a1872641c03d2bd9316630a8c58990347e43be91f498ff2ebc71c81ab1d852696a3389a498fb4c8470081ab1c2d31563118c5498f71ac46388c6e98ef4c847044c759e5a1dec7974c71ad2e3fd2637cedb1dca12fc76e4a8b8d662a2a635d44f2b75318e2cf84488ed31db43b4861c98bf1a6c0ff4c598c321dc262bc60f2a850666011819898ab1c2411543b987720712629ccbf0c1e250a4dbc9b718a63a0c2288e8098a71174234915a98a31eac53f4be797ce31448c8877f230931463be87812311128625096ed22fa11548b54c4fab920582626d1d72c063a8c22a8eac987b00b431294f898775cd461d8d2b1ca130ee22a84571cb530d606380c3139d27f669f89fd22b530a6b1f8f2a980b3db4b3f8f4a97cf44ac893877b224905a63be862302d12f2693689349783029c0704bb38c1a0a4a5d8c32517712ebe0d881a720192eb674581a71fa12e6673796b922492b2618a834e958b029cb2e4a7f8e8a206e40d87e094fb0a4c0ed919b03892416482898494ef201c3ff879494a3084410481c48bef00b402280772bee210c2fb9518941f24149ef4a03833207124fed16d08de3a0a4e0c255248d26f66f98da2936f45ac743845722bd26d6858855893571894aed49a9838606f42974999838606f40e2496d8c4a55ec4a4492786b65322491c0450c7653f248fc12b0246071248cd0b1254905fe0bf89e08af315e45dc4913816607120bfcb710a1e2e020adc17f02b5241e05980af09c523ce248831091bb143456248c1904e136a44ac69b096119f6347867c90f305dc1a748599af2069224ed1d9004a150406a81e3093a02da41ac82b09b5204e41387969023596c5b8480f83ca0784012480b93ae143c59b4805a39a4f4a3ebd1d9025d1ee60c581c485ab1b1c16a479b82ce05cc08243ad82ee1d2c1d695b90f310c0e18183e527351e3e9a784e483ab075440b83dd0b5a50ec9d9938c8f1b0ecc93a478b831a07222f7c10505cd123e16d871480b7016c02b81c4814304dc38483210c564a143ef88df11d22394456925910ce256cae8830129ae1e74a4b87370302074c9ed8251102a23442f782390142123a025c451099a18ac0188709082204dc942852706421bdc46f88e504a24aec0f788ad12b65744180873703021e9440a87d724322574200804b10fd1e2601684cd18991d7631192248e6b04b40e247238a122e0238fc62b27111c6619095d08def1e749818d3a8cdb02c40e246678eca5902316c25903ba0f9c10d45ed8bd62dcc5b686ad16ed17aeb118bfb0d663042003c00726bd17a600392c28bcf001ca0245df800e4e122cfc0070e45161e00393908ac3001c42c4559800e27f2298c0070a61153e003859e8a9b001cac2452f800e1582294c0070e3113ce003972689e3001c9cc44e7800e5ce2271c007250d136e003959c89a3001c9864491800e1c7a240c00728a9052e003814a884f001c4934391800e4bc219fc00711290c3e003934085b3001c3c54261800e1e22127c0070f71050e00381428497001c93141ff800e204a0e2c007049d069600387192bf5056e3b0879682a75c641394147800e4b0c22440bd801e00140654007838a001c05e95b9034902f605e8953000e054a05ec007038a056c0a380bd0496203c2f68c7d0a8a))) (q (ReplayFast.packedGroup 6 0xed69618377076a079c5ef93fb0d0a15e45138a250cba47fc19392cf201515e6961868527f6079c5ef83770f1a0ed41c388c1243e09c413982e9242a005c306843908950dde9618afd03cf4b0c0f38579177228b41c48a5283cf4fec96181e70c9628b20f3d3fb258620dc99389bf148633ac1c2837703ce4a5452e92810a8a0bac1c2868515125a3c330832506464062521d27319d126fe961932727f620dc1da8dd314da39ec138930b04e649cc00b860d05d64fe452182d30ef610e414989bf14ad39ee53683b50d0a29ac32f930b22ae1cb4b4e92d69ba74b0c1da93fb106e4b7c17789ef1cfe09c49859273007e31dc73d8e271ba61dec0ab8bfd0bae2aea96fd2c3076a1a14b1d8271007e302c32f8e7b03523f0a96ec76327f6204a961d3fb25854b5e53785d514cd293ea32869b14590ed61da8ceb14da0e145274837a7f620da0cac439051a512414781952e614b1e53489ef80d627ba674cce908ee11b48994ce99cf611ac7384afd97be28b6090827293971bac592464b8c9633ac1c2878d14da01bc4e548c1870e33a23c6cec5064e4b3c719469b8d3633ac51e83851459192e67582ef0d0a0e145368a890cc23b0414b82e902f2418a1dacafd164d079e9938bdf0af24a546758377070a2974b459299032e4a04b0f81e72ca61e3432583b50806109a1c1c8c10d010de61bc838306ee28ba1bcca1306f22b62961d2730f314aa641594e2a54b05241894b4d904e538a599cb3316994a5e1318827081920de41b8270983330645fc5295a64e2f7c2bc8439244333ac1c29220809743ac7eb919322ce35740258f3ea51f34dc1c8528b8aa2163c2aa528784a2335a8b7c4cd22cd012e025916ea4274cc43f44f4d9bc20532672c4e909ca165444a4997adea119490944fb99ca139211bc997046e13ea5cfc5172d4913ee27d91c109a63d324f3cb9f13cd49fe6a78de0a4c71724274525da4ba3d340fd8edaa4bb07f40fb8fe29b2b4a346ca5251aaba1fa2165c0c7059541f6121907c8b2715542c98550a4971d2c2aa4207841e081c0e24cbb8e96364257dc80d1975292e5dc8a4b17722bec1c08a1496cf582c1be8b66a47f00cc9c3522da02e48b488d86f7240d48de0a48024a45f159423d522786fa2f52912c4e10a0a1c826e3cdc720d5292e1c48a4a95fb2bf41c38a1a98e32b745ba865f16e531be6378c71098e13647ed4bef8c721c24623414d8aa21554281858f17dd05260a68149038947368e696bb165e197459845938b261502911cc5f095d48861bb8a5ca43f33ac1bc8b0e8d372ba4b088a128d2f1a5c34d82d9087d317e34b8c5ea4335a7c5415217ad9a2cba497c92f1291482e2738c8ea2f70514b5745398a721542525c37f14953dce41392de8a273dcc77745078a26141c59c4f63a2f63d8c0fb8ffa9793513c5e450098b4255727b5cf6b03ee40223b6c76d278148263e781fd2e2d47b630a860f0d01243eb0a890f243d478eb2b8de09833306453849b9807256e44dc808c8fff27d460a851118391e4e40387ff0f2547662d084b09b2f1c542724c5998b207fa566cd9709d1237655b88dd1599234e4698ad10cc62a7a8ebcb45247e2cda8e8d2090a09473658e8bfd0cbe2fea8ccd2ff061d45ae2aa85510b76150289ecb7b15be197c5be507d847a086a4b6c46712d930f622a8c3c8f1311a43c441539056054a262c621098912de23484b6a0b30c8498c4f57863e4c724bfc21312fd300626c8c009a57114469546f780661bda791c5ab244d22de28893a881f322dc07c430b84d20c2a115c62b04550bd601682f499af0ff466b4c018d1e3002388c3fb0e213c1e1fd962e9e0720649cb499d99d6267221ec43d28613bee3b796289dd30a6c9284eaf8fd25122756c019258d3a0ea43810e979312cc5e44445888a46ec7b784cd23d9396e95b92a09ca3132c24f4e0fa4024444293900c9b2f365c2724587815a161a6ffc5510aaa17142a04d379a6e13926f9c4e50962170427441838032060a6f3c82f29dd378e55b85af1819376ea9386b69bb3185400f82909baf4adc35b42b19bae0ac48a84dd7a2623cb48a8913d0c5200c435c93e72aad00763378823003a4e723cac8230f29374e73884d91cf9059e0b381c8860f0c1c1e04783902a1cb43c14c198aea30626e6c6190d3a33cc0ff4ce1a34633826e5c7af03d5371e7c38321206513062608e11097e3872260c4d909823aca38ec71d0aa916462c885509b7300fc19b827099fb0a3c67e828c895702cc25540d980b60a42069c0d301b200925c3cb71170e28e21d6c39d07592e1e2ba8b869b6b5c1c3f047f98ff21bfa6d8d4f7254136b68bf8f3909b2457a6d0cda11d1e0a5c8234da1853a0a6471f490d900e24320b9c17302ce00926cec4cb09a63cd26ccc1e123c5363e41189bb0dfd127e31496fb0d7106460c89651004a127c30e4d8984fa0d6445f93949b0f208c37f86cd0d9e1d249104d8381fa03fc8e54d778dfe4a44ac947b3a6961eca6bac623124534e6740829b2081329e12180b72335327e653844c986318ec29b4a0382f60caa4e2c625138a1992402c3911405116640284591862466422d91b888b35bc422c8c9e9a532c746948b968a6f189469c4191832214da369c6d32dd135ae6b5847508de46ca6b9d165232243a4af48fd49adf3a4c7408e292bd2) (q (ReplayFast.packedGroup 6 0x37cc258893517f10cfe2aa85510df61bf466c867108fa192c30e85630aca134419f8ce52e325a523b3c6190ece1ed415d44f38df61bf466c85510c3a158c34e84d082db105c4a9849503ce0d24279857302da2a143af8a2289e701640f384f30dfa48cc00c89530ce2191426d8d53289e35545e48ce517f113ce37e86fb09e60ce4317861d0d3a134417583c5878a52ca535c0ab112929761c4875f86fe296224ac1e70e96016441187990f2e19ec3af87632466254c20b8019003612547a6893518311aee175828e840f0a4c35d828f05c2081c142416d836206ac0b68e23058238a229dc2db0a75293e0ff859f0ee1290e00f81eb00b51da63b4836c945b0ba4a534a0b8aae32e42bf4925904e4a5c2068b0305e1201e006842c83270d245e5833103264daa3f2c02d00e91d3e312862922a91ce601680331c4d1cce94b82f08db307dc0ae467994e61abc53a4673880a07fa130c6990d3a09822e0d0871c960a6c80e45759e5e382414d8eea852b4d8416d83031ac20a522b9cc4d1a7a3cc22a2d4a103cd075653f8807178d06b653586af14dd01a60a4831480bb02a4074405980b2079c02e857300d206b42a28a83150a197c1bf8a59060629842ba81d5150e519c1e98349231d15d61f996e11712272450580bf07a23cf443d8be68a8b0e240d881ab06fa05b46228bcf0d5e0c0c6248bed07e62e24b758e28835b4bd41a38337007e09d430f8545150a0dfca338a5903aa4a640d687e68a8b0c5c1c481b106fa2f3c181929917da4c9c227817b159e0f447498e811afa3982034c57300ba01640f3806915062a1432f915503aa1ac42a28a710baa1d442aa406983ce01a40b68575069218c45cc89430ce515d6034816d0ae633a402e85c1090615d2339c2c518ed1706034816d0ae633a402e85550baa120cb1d86b117f101a62b98ce900b2079c01f82750c1e0cdc1a392f5062e05ec0be85c1058219cc16286791c123cbc7928f3300d23c3233cccbf05d259da339ce4b210e41fc845906d00d301a4af345c1a24244ac7378be72dbe434a2a2c03f04ea079c19b834725ea15cc674805d062e1f9c3a7854502fa06b42b6823d267905f6a338e7d226a05f48ac4575ac761abc606457380ba1496342862f0499075654186af150d06b6b4d86b1265d01760f3805d294105b663f946880bb05b402e8a8715061abc0d68cc314d106b60f3874b02da01745438a830ee6113c33c8583124a248443388e50aea1544925852503aa3dcc0d641d59976170450581d5150106b60f3874b150e1abc18b8a7104ea250c00c801b004e053463d8d1d02ba34ec0638f5082fb5b6c38490d882db1ccc0f3405d80b2079c3a58bcb19aa05b4399817d06fa19cc3a58bcb19aa05f41be87e5035606c402e417d8e9605f47b986d882fb1dcc3a581ad09660c5c0be94690d5e30340388e7f1ce2389c2fd803326f610920d6d2e1145a39f403881ad035230245fc8c0d1f8a205c0bd8ab71bc60f742b9912907ca2f72399c74b17960fcc53f46d998723022339cca5179905b60f386790ce61b640b645fb8e7217ec39946d987e631420b6c1e70db24b840b68a2d82fa31fa0b6d2e102d91b660f3874b1ee61b623f2cca517a11b660f3874b19aa15d4294c551092a209c294457582fa079a084ceaf021112563f28de086ef4aac0ae41af8c5e4d6a02ec6af00b901660d7805909062f7a0d7ca2300b22d1cb7781e7035e1d441bb877f070206c40d58e3b07e62c3494085450fcd0dde02c8b4514465bbc0f38377165a1ac40b64377835e1d441a5c5d507e61f9a0d7cb45168e2d24357816d0efe0e040d88c7f161a0ddc767416d9cfa06a40be8fc482b75c94502405983ce528451181e700b215d4591405982b62d1402c8b2d0d62288c0d581b103ce01760be8e3880b3056c51181ab0362079c02c89d7168a1d2c6c88a2d1796335454e91d702da2d0402e81a18d5e205c959416d8b82125202cc6730ca6056c51181ab03622d140f380590ec62f1c5a486af104e4a5c3cb834b1c7101660f3805900bb2d2436c8bc680b311f451181a1035e1abc40b816d166e1134362805900ba1bc44b4826305d2071457b81d1295505b60f3847d144605b463f4a2d82fa38ba0adc1e72942056c0f38b23144615d62ba893d167d26fe13192d8927b1d8c3b2c74b1025056e5a287650222056c59686b10a9645120adc765144604443398679127a39dc8eb82f1104e1fa424b815a927b19e40f381a9127a04640be894318ed05f60be9232927b162c7de4765968a1d9459686b112791b5636a8ca2927b2cb45a2867903ce11f449e874b04ea250c00c801b007e0534896493d886e24f48a247658cf2113c3b981e7062e1d947388275007e389c3a58d912496154473f8a9d0b8214949be81d516811d9651181a90966275c33c844f03ce11f413a8943007e5ad463b92e5137e3dfc9b585810eca4c6c1b782bf173126fe02295f70c5649a494b416d8daa040c21d849902fa05b2460cc751e6520de17594488f1b0bac21c464b886e11f20f3c57903cd092e091824a8af349cc241437b8af2289c1bd8a168af30e1c90f43b585be5a121bcc8e72b290dde2a3928083cf079c52781e716ba0ddc0f38a2d27f60de44138c6c86ef079c96e8b8683cf079c58092c303ce2f7c9fd83770f1a0ed417788c11445) (ReplayFast.packedGroup 6 0x79a0adc62f049a025602c81e70dc21bf437d809528ca583c57286770ce2254c9198417004e336430e815b05d610e40b6cb67147a0dfc517415b8d12519423e844f2c1e0c5cb7f8b7909ca1e3c62f85630aa20ce41a4815b28d244d48a58fc521b204fc216415b893e41fc8908fb71e4a226486a40958cf63d6c5c3405982fa01640f38095056e056c3cc82e703ce05f40ea815b83ce025415b817d00b2254c0c98520812b05f43b9809500b2079c0ad87990e8a05b411e83490e6606541678524847b05f40ad81e703ab270c4a1416d835a39e48a79151207644c431d8b3309661cba0adc17d0ee6025402c81e7052a254c0ad9233082e18bc1a48331004e2f2c630816d089e0e0a0b6c7b502da075474e8e331d8a399c19f905883ab07548288fe12dc643d20eac3170c520cfc4c288e9118e0e341c581a71f0a0d4c7d6416d83aa0a5c74e8e331d8a05b473341d5a0a23e14833903102db18a4984415b83aa05b420b823d230e3dbc63f900d03ee056a11ec23d28e10cfe25983f316650a5618b8e7922a244c4314829512a63cb4b3182c5130a449447283490662256c8a9949721ad0a56090844f08ae1a043229138840f031c06189cc832b5b1429084f3180e0a541b684e7059e11bc19f8715185905f60f3805902fa0654103805908951496648852489e713cc14a836d08de139a292d1fd1d8646ec7b790650c4a0cfc0618cc489e75b1414a8c0706da3ba49ee888d11ce139c358898489cf3d2c162916086db385c1628e8a867f37ac4c242959eda0b148c2423d98ee0b145d64207835a0adc279883b053a1d7c11e41ad867e5b2a0cac17d012a01640f389430c1a04840ca81230256112c24183c5067e08f417496e1052a0a3c148836d0bda51241f881ad060600845218347071259ccb338ff8832b081c273817d00b20652103c4e7012a01644a181210c1a00f40be81e7067e0a5411e836d066258341f98403040e4a6465092150a7606b2273c17d0905125640185ee86db0db414e8e5705823a2a1b6d0c70582461219fc36d067e3912225c483032b0f14591417d812a14920b6c16d02fa0b14761829720c905f67458297208905b670b82971de5054e36e8194812b079c04a94a102da0254411805903ce1bec0a982b70a424dac1a48bcb09cd054e04a81e7003a19bc33d816d104601649198417002e054c0be8d5708961d8c3cb826105cf0d24290417d888a19ec0be84f3092a0a5c2e08a1a82fb007430c86750cde19ec3c78a670d4231da0a9ce792262054c173416d92a6151404ac05903ce05b404a817d056e13cc2908349068e0cc441d85c10906209461d8caf2435209641d8a1b14da0a744d2875f9eda0b0c86343c5ad1a0f1476084671d390f1623a846923710db614c82971d810cfe14e829720c505f604a816d0dc201640f3836d078a05f424a84f30a420a5c1a483470b82289c50d89a5180a0b0c852846f218d05f637083c502fa301464882c52d8e0bac1f294b282fb0bbc41582eb2e3252cc181833f02fa286a19fc575067e0df41c48bc2878b39e48a7913108de0f122e0d321175e069c1618f98878b598c73c903b229e3cb4898829b104902560f389430c1a0254177882b05d65c64142829086db05b4241423da3fa0a74761409582da120c0f380591286048404a82ef1ac608f4198836d10565c6437f9291050a564490a8c0b14d20e0452e8b06847b08f46b48cc2847b358c415840d047a302c534837107020e245834095807a0bbc64b92a9012905b6919801702da01644a984450c5e1bf417781e7078a1a0c32284db1aae0bac6a984f30a425cac1f283f309ca13a42ca92fe878b01644a98445082e079c22782e7078a12542798297008a14841a483310b821d7c3dad1bb18fe383a3afc2c3217e429408c96d48b833d2c63b94848a4314842e090c9057e461a2e0c2c505864252290cf051ede0b0479d44f39d86385c1618e56892b409483282c31de50f16338847d2466006420b862f0df61bf40f382eb057252cc181824f1b9a0f1419c84f285cf254c3708e7922823cb48a89131023218a46a14195821a0b9a0becb0707022c9a0a9c4692281016624a805902a6170499382eb0329054e0a9849500b20bbc0f385210b822f7c99385752c3e05f441597190ebe0e241be8bce8ebf1d7c991433f867e4c8a0bec1e702a6148467484950b822f7c0be857500b25bfc350c2ef10560bacb8c871509ca4caa2e0c153090515d62ba8e03053a0a5c77a417d862e15cc2ba85c106920cc4161817c8c9715442aa85632d2914860a9849509064c9c0a9849500b2587c0f389430c2221ec17797070a42320c073951527c625fc0bd8ac88a43079c2418bdf10f60bbc6c89677050a31e4055882b05de1bfc94895911d5629a44f785210a770e2460545218b825b3c7388e731cea34ac71e42b785b614ec18182b71bb20ad219fc37f14ad054e919801700b2054c0b6c2eb2779054e02c86fb0dfa48cc00d8019082e254c317849503ce05b4993867108fa336430e833f02a61c747a686a082a71bec20b86fd2466006c4a9834906721d440a98dab06d5054e317867119b218746798a4f18be1edc0a984e51ac90cfe9938671269e1e3c49a94d882db01649198019082e254c317849503ce587c0b685510a660cfcb978683199e19141248d550a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50600392db073220acb83848308f6050440986ff07fe33c475692cd0d9a37cc173400790561fe429c817b1b220fc412c85550aa21bec2e28007034a37fca8a84708a7320ac3fc86770ce20ffc37d8341105617a496d838f0736155466c8cf30c3a259c62f89530a711fe6241847b00aa1fe236bc6d703d6165c2a94a579a2e5afa525cd9d1495277e4ef82bf058a41e437b90aa93bf125c37b853d9a323d4224bcef905823c7a0e1c9df1e790646945855108fa070c04180890322295c08384970a7a187252bce83034914e62728538949745bc79f45919ece3ffc0fb917e8a7314e42ee859119c1290e855809b1ea128ce4bf8e4e941f3b3c26a8ec89403135425f8ff093f73a8c74b84c71c1927be312841c93bf382c14d8eec93ab3a1c0fb8e12939b076410f41d795be2b5456d8ae103ae2b8a4dfc40f0822465219dd3c106765242409d64310251e6ea1c8c48847f08fc124879b0391269e40c881715a5269605791d0931f18bc6b548238532208a3afd4c70ebd131626984c492ff0b047ab469987d2263a172c69905c903e601980f885070c8414145a78bca169a395c40f0e552436406890c92cf1a646e6496588d2283a49ec0ab2439249e1908df0924b1044687490589aa34b2463c4692da91b0e1ba89a48d831b0436189368dbb1b7421dc78f0876041a39dc24304921cea44cc1db04411e363c68f629083030456f43bf877e07fa41dd25102a520964128b7885cb0b949ba482593c2145c5c548238efa1d72409c47b090601549ab480bad46451c3bf878123ed093612684828e2303c438847b3997a46c221ec43d2862249c3d9410b8fd25124085437783520dda3c6c78d1a891ffe8bd91e28f6b07dc7b247ab8c4a58aa3cbd581095d041e08385048f1f00940838caa8ebf544420d47458e8a1d7c23384691d99082e7ee8ffd08de38ba0b5c20b02d516662cc92fe8f1b07ec0fe8ede86ef0ddc03c478584b20caa3b2c7651f9e460419090e28ecf1dec398410b8a0213fc08596dc8ecb1d947d58329221d1d9618e831f20011d263a487fe8ec32104aa54471848a08fc10d43c5878a11c43b0846b08ee3a623b0c471236211b475c475f9d4a11d48e3474b939229e42888a828e932e7c4fd85091401152e2a58b2c820f041c9444745a3ee46d42378ebc838f5ad412e812f1b06071a39ec6c70d8a2bd2238c47308ca11c4750473b816e40f2399c40f082a46aa397d19905211bce32f86f28daf053c55f46d58232457a350d44f2436054a279c4f30d710cee30686150c2e0cec676446187a20f745f043bf8d3a0efc230854e8ceb20746da466f82e21f8a04ac09513c119b64fa80bf1581192e3bf87811eed17be019802d1c5117a63d587e0815b02b433645458a8a4caa2e0cc050b82386c2358e0c8b8311b423b8f4e82db05b4b034545986a1cea1bdc7c906f5081e1038a99017e275229acaa507aa2da2294d15f22e612fc8bf437b86f61092224cd5308911496347950e8a43202c59144f3a56e1082273c249194d127e54d83dd1679124654882a71529112e946894888573cd484682c322cd05ae0b582050bd200921c5c3d117e50e0e1ee83d315610986130922114950dee95b8dd086db10ac596433f8c5237ec979430f8e7e1d3430e42e78aa2159432542b19cfa40fc14d9154852b3a1c2658e8084c30dec525423d8c52375c21141e78a6a15420cbd21b0516065c64f919a83ab19845c841ad93be2b7c0358a32832b52cc1f293f882ff2c943578b2882fb0c3c06c401da5b600720b2cf8f1db20b0c7eb415b84be20ac206414d90564a4202cc9670049007600e8cf9039500760f3801d29420164572814d02fa007402c81ad02b606540bf81d51d821f54174816483ab198463841959cf2453c898846f18e105fe51d8389172105f60f3801d29420534177801d00b20bac0ad87d51cf22b940d68165a8924854518838916e9056e00e8482829b00740f394a100b200742419464812b0304553401d829a0074342809502b6079c0be81650da905f60a6801d012a056c178944f02cb1914b72401d812a01640a681e705de1f5476182ef0faa3adc3708e9d0c52132c0b2801d0d121ae44ab88e712a6262c70b416585de1f5475b8e9d099618a4370972f0b460bac0b2895711ce254c3178e170c3a25243228d5682cb544c4758e570e2a3ac20adc17d00b2056c1778165082e3fe20b2d1ed0d0a01640f38b711d5219140b287491ee505f602c815b05de284c518921922823adc14b905b2e66355a0adc7d502fe3ada0a6c62f12a6016404a81e708fa1114322814d0cfe056c4df82f116f2209c3f484970ec24e720adc62f08fa19140a6867f2466005c0f3844d12ca056c409414d88fa191404a8953088a18bc20b844f00b21bf437d867b029a05f47fc8ae509d61b84222819516ce0e241758b7d0922125c27241959cf24544898806b0c5224120beca3309ca125c66c89a6829b19ec37d86fd08fa19149198019002e18bc20b8953089e025402c844d0f1a2b94370844500b228e463b8b671cf24544898806b18020ac48428767269d02560f380950c5e053434291ed0ec21d920adc62f0e7a1e143a483492436098439986d7124905360f3815b0e9648cc00d8019082e254c02c817d127a05340c9c93516f105f620b81e702b61d2c66a8529127a) (ReplayFast.packedGroup 6 0x544a2b5d0fd12a6447401e81bd1cda0d047d9802b067a43b488f8399035a0b0483d8c5312ce57b41679035096657620d6c953223a43f44a1861f007a06b4259856b27be1a3c46f907b2456314c4b382cf27ba40d20d6c0e50156441425f81ac8ad712cc55e910e837b447c01c8cad21da15ac16082c504e209d491a907b1e42183c054954326ee04a463c81dd13fe084452881bd0bcd15ae93c911f21fa56e488e8039195a43b418b83410ad604a4437873511d2238c46c92ad135203945698c79223207b45004ad389be443ca67910494031f3c1f149a993523ab2437c4b3097e218c05591048e6b21bc7d9456b86823ecc87e95b9223a188401c8cad21da3c843a081f70ad6255c42a88e7019a21dc088844f08aa5c3c880456b86823ecc01c8cad21da3c840fb95b9223a09d450c860f20fa280431682bb0ad61cd42c34a01a0f613148874829851a0e3cb9d4735824a1cd2067c09b112e21449568829019e0f541174933806a58340c1893309e122e601980311dcd0cae31484670dd622e212bc257010e020419544c390022ea219fc4cb067d12f625e8a011fc6130c7ed4acf9f5212fc7d34acba95e4f9c1174ac99cd639843e58e6c83d70f940f547b784461edc50c4abf80725c3a55ec6eb08ce13ca55dc4751dd1001e1778006955f04a42ef4aa792520072552d5b900392a56015862315171c2409b8c4e94334b6c55347a980c600722d3c7a90b4d28165028a1907a2284a53fc2630fad29d6227807d012229b602a8458855f1a3c1574a679ea61f2c79a4a5d806235fc40f49fb8c4e22c445988ad255a182c4b586b513db195439849e799de3f1a387c0930039041685881048ab31f3c35e410585760ae4082855889f31c3c27c82811105265619095dc92cf0b6c15b93f8921b2fec4f6851117e9234e00d8021011d22061cc8092851f0d8c14744499ac2112242ccd011eea463c15f90cc903b35048c7481388f2425a3ffc07d05de284c5748adb15b22bac5478ad515ce2b8440c87590f4a074c0c092868d2714d48e491a71fce43ec85584130d260e94493424b80fa092a3fcce9322d211bc8c845db8bb61f9a3f2c077267255223dbc7b728c63daa3dbcfd11e7607e48c1478581ba1dbe12b93b9043519260c690f281d71924075476da38a11d48d9435d972214345c2407f86ba01fc0e247238886309c3578c228cf301f41778a8b00fa0bbc33c419983320ed462c82b884032d6c5bb8b5f04022da237cc07d1471181e0fb8f508bfb181c2fe86bc851318ec14441879c0e1d047354167830e059a359c36b0eda4dc2338c0450115130626089fa84bb45f4821829b1d0d02ce059825d18cd124e04e84928c9b234c54b8abb0cbe2ae22f4c68f06750ef690986a08717017c012416982d23d3c162916482d30e2c1628f251ea63bbc0b48f10871741048b490dd02d2448212ec59d095d02c634c8dca810b0b8c642407f81620ef4ab792a480fb0e2c094838b00fe097403e8171010a348c195438b80fa05c4957838b03950726190919080fb01f409481c88ac7126c29ac535238e189c8e245358c42188c8e4449d9d9e0ca471c43ad9fce0ca48e4433b8c4e1af495b92848393072400e42498e4213820e4c07d07324c2a0e3c3c5293e355a0c8cfab031b063473484671cc5063623a846921f1022e3f2802d29e501f62b1807d049203f407f91cb024a4da203ec1c7093a158c12e807d03161ee40e4819102ee022c042825d081a0ba4400833b266d01f60e3808b010a158c24e825d05de49e449495b904ea05dc1d6834f0aa2183430881c922f60c5403e818d21621c743ff916b2a7a1034401850508b224d46ee880b17f9118629a8461157a0f4c55745358a6a2dda24ed2db0bd209740e38125038a0ba4042849d09c649e4a6d819521620fccb818881016d127612e8125038a061c92384e305d2021403f94db032a12742a8461d83aa129224ec2750c221272165cb230596302a127c32729c907560ea824e8bd3090c2b1825d292617a222dc45b08ce3d0c8ce82c3213917a693c93b883ab31c4b2c81d48bbb47dc86091f5221625fc8be4563873249e40e344ab8b2e12aa29cd28b0a8111e66a38e4c88e318acae1443da31e405c1949206829f053c059859b1a490f1e2728ce50e2a0f1a217d0b1239607221c5c3ff24bd0b2e331865f1811093e574965915b9079e35982ca83cb12e4a6b41b396f21c8c5c541a5a92a072a0c8c1e51b31001e00387531025001e0d985510aaa001c175882b25b60ffc2038471049e0e7c1ca81a5132a079c2999351031a52248d1808301121bfc01284790b0e14bca178785121a06442ee41a58ff219c437d8cd919e61874268885918be1edc9e281a508f22b2a127c00708e220ac175838b085e0e8477d876f049e10f2238c67725ed0e2e003882b24e61fe20d9c81d03664834b8341a5834a59242a0422d8c9a11320a0c6fd18bd001e1758399000e05040bd8d910aaa079c2ec85c5071609641f892db071e0e6c1ba89530c5a41f4238821b0a621be4255893516f2295c596824713ce2f146108be30eb208b21c5c3f102f620ac241847b0dfe3ab402a86cd1eb2218c137878482830d040a0438387060e2c5694141828219dc338882b000e0ffc2f492db0aaa15440f385330c3a17744a9855109ca317c2b195b908f9)) (q (ReplayFast.packedGroup 6 0x139e357881703da139c11a93c9018e2e72273c5a928f21e6a1e4c3a3057a0f2496487ed17450f263f68c2e87070e8c5c88ba518962f4c1e89477054e063c467889f114e079c16b8c23057a30ca0b6c2ef02da26745a5837d0acd05b60b6828d99d64ffc5a3416d86ea05b41be8b1b07ca0e0a0b6c3752dc20b5403e82e9010256e43d383c9051a05b45878bbd0d5e0f741f2918f053241221e4c30325b62fb215ec2bd09cd063e01183c9031e50948e988010e5d139e012878f0932139c251456797e20c0c5e942d585aa0dd42b38ceb06fa1ff455683f125fa1bea3fec2d506ea159c67583030e8e2ac23d3cbf306062f5237dcbcf06062fb22b3cb1b15420f9c1c1d2fd168d0b56174837505de0b545a58af915d22a845c48b4f102e08d42d49479168d0b56094812d0102021c67582d50df6286216ac37519d65b841748129025a1bec16a42358d8e1abc11a42d5874601f41778ad115520e0c4f489a7054e1e9435782c797420a64163856705a91d1e0438081025204b437dc1db19391bc63d28819291e257c4c486f10efa1f4a36cca4b1b590d7e400835f11e5111e24388b725363c0a106c15b05e105160a2807d0fae0834a9a434d89ce2bec1b8424b8496394c0948f01216a42ecadc90b90dd61884088909f08ce350a125c4470496408436c834121020cdc8398353052e0d3485e807d216e06c43bf8a1718c2289a36cc3171f261b648408343065a42f48398137216e268493d88e52952427a36ccf93062e092c810804502220a5c0398843245622b436c90bd067241cc1a9813725d11b667c9824b20420444039884b1296211c93d81a7062e1bec3a386d91e011d1e125902112a642e485a847510451b6636c90908df7092c8108111088e0cf41a48331068e420485e90731f260d4c039966f0e31156626c9686888f111c93990b8888f092c810804502220a6c985909f1e02189423795f709b242ea125d09f05de1564848824b2172191c31792c10cfe113c3b984471f2649cc18b8349066242f4af49072888f0d1c98a424b8ab242441258ddf1f25092e84f846f0ab2424412584472e2a4c2c84090bd0662069c29390728497427c2ac909102223c0467390bd04960a741ff908084971894237802d084623a442588df115a14fc125807b008242bc0d3865124364204aa783510e3241ca2acc6fb1e02427c17787a90ab248d485c8f9308de07dc67190bd0dee41cc39ac32d06b62eca37dd09f217618a401e923304e252d485c8317217a261c3e588e512b61cdc2fd87090efa41cc19690808ad707dc50c42918c8e0a4400b862f260a56349ad45598c5e49cc621936a89c70dd400e444b83f6057220cc3270fbd0fe61c7934285f30fe413682f928d61d6449b88c30f4e1ff21c9c4d50ab10dae23687468497011c22b973e8427112c156420f83824dc20dec213049657f20b7c3930831041e37d8106819f05bc067930b1e41033e0b79273041e43f40de90db223a18941b58e6d053a11bc0678fb3034e15ac968436b82de49e2107d0fd09b2447a067c16f259d024621080cf11c5023e047807d012105be0b781bd003905be0b78f21223e06f486d8039041e138c1a390ed058a56e488e836b221e1bac13a8ae70c1a0a646c9903486d756e40b78f21223e138c1a390ed058a00e40de873526920234028836b21b652840b6473589c60d1c0de887889c7138cadc911c89c7138c88f820f007205bc7908741037a436c13a90fd0c1a1cd446f924d12da40d49e08967059e0ab483d496d85322b9c375910e89c7447c0de816f1e42436c161907b21fa0adc81a863b0532443c375896c841f56e4107911f223a18840de834f0dc205bc790874105d6065487e907b1cb61cd2107c2ef0dc2447c0b78f210e8206f486d83471a0e18bc87e911d0062056c9a48093206a113c14c880882df083c0b7807d05de447c0de90db12a604a44b3911d1cda443c83d829d0dd62b9c51282c1034e24ac876420f82de044401e911f037a436c81a923321fa447414c81291cda443c0d6c045118d05be107803d223e06f44a1860f21fa0fc4a71825921da0d3c908816f040a550c2f3907b1cda0b040d6420f807a06f486d80e117820294919911d041e0a7414c8e6d206a4b349b784e304be49da107c20f007a0bc407080ab221e1fa496d91d6841f06f452e8fb3069e2b54107803d01c202ac05281bd21b6250c919860d003a43f4019911d09664b34499819b089e444c23d8d710f02282ca9d420f95aa12cc01e81bd14ba0d3cb068fb3223e0c5c86d81ed041e43f4019842511d2219c0ae819b034e179c7364ad5837a29741a783f101cd29760bd834721da447c0de934d20f60b040ad92cd1cda43f40d6c02d0359201e4038d108ad7046488741bd837a39b42b590fd08da444a2b5d2350ad60ffc876456b94ba15ac9854a5d9f6615ac0de8e6d223e3c843a082c503ee43f43148a5d130a002c04e809b11be441483d922b091e49cc9fc9035223a2b4e167829b2b1d15ae2b590fc90a700ac08c955910a6213c93d86092dae05622b5c3411f660cf4876856b1e4207dc88f8317037a39b43149113140306a423687ee90df18a4265846909e515ae0de8e6d06823ecc015833d21da447c4a98943223a187c87e846f0ad6044488786eb09964bcc49188e3206a4ab44b3907b0582) (q (ReplayFast.packedGroup 6 0x181c7f3404b81c6021c21581650096020420788df11c64ab4075881d098a423c80f909b20de09a4384806881d73cdc7a08f3d1e1e2fbc77e4087810e237c47288ad12b603ac08f82bf1f3e43440fb89de823f125c7848ee51ef20e944ca40eb85820b147698f0b092e277c4ca87090799021e043853d10ee3b941608ed2810f0b144a482bf21550206215887702c9016602c8081071e49e2040c07d00b24b6cadc847b025204b40928081010e49e41cd816301d6583c21b923519c609d42a8860f0aca071469a84e5032503ae02c923524f2058c0b4816d00b20e6c17495b908f651241ff8409025204b4092808705de095c3db8a1926c6047c07582750c22293c2ca8b0482db4b9c02c416980b24b9c094805925b6058c2228b7909ca48d4adc847b025a049404080870aa2353c2b282bc82c701f402c808704ea184491a8ce3025a04940b18d4f0b2620120b1c059010e09d4307923519c656e423d812d024a020421b81631a6a0714917855082c756e423d843700fa01641ff8129246a095c671927907364b6c20482e9025a0494040808705de139449a8c1d0aa2353c17385650a6600943f081c518e602b43cf81d114ae15a45cd8c1f0d8e30545608bc5103203ec0a4c2511bc9047e272893516c22d4c13e8ade81971e3450c4059925256e4094816d051a5bfc02c8f2b1e5e113c79886eb023d032634792c52a2501a63128877124a2394354929e80b304a40b696ff00d20a34adc844f00b203242b98d1324f224a46ef840f0e9e00c418b82d30842237c47288ad12b6032c84490d9207e3f1404d899505560a0a065c40f0586421c80e906d04d218ec38480cb126d032606482e90329032e3548736819305b402c81292dfe01a4146812d024a020404395b9089e09d493c89290c3e0c5c1a78143004a025c06480cb02d244d2065c16d010e09d430f8111089e032c6a1912281970b146a19144819304441b8920f00620b14210914521b2456447280c90e1208ca02cc12902da01a409681250102021cadc844f0292016404b809d010e020403480cb02c6203c17489788197032c0b1c2e90569032ea1f816d051a01a40438081004a50dc03e8129025a0494177880f038a40f417484050e2a500c0cc84e52276058c0d94059adfe0bbc088822d225e0dc402c80cb109e240c2914059adfe00bc7db814300b22dea0a4d6ff02220524116912f226a435483f9133098a253c4ab924d10aa4f940659121005e377c7db41498222026c841908720fe422431281038dd6350a034c28d02da04a409681250102021cadc8111089e01a41c081030292025c91b4149adfe05241b8822d1e5e3cac3758f3086e344bc89a86eb226508b63a7940e82935bfcad7811f029240e48a1912f101630c20a4c149226a41fc8999037226214d489b84c50c761dec7af41498e9e24ba08fcf2f1dd63c944608c3082070b1c2b9406980fa04a416a816d2dfe020404395b909ca01a40a48103023e26eca6c812104e905266c5844c80d3021c0408125025a052401282d502520a34adc961f086e08b439d922f00d20accad78d4927f101a6096812500d21844683422d838a203c1c1961f045a0dc21c1c069296e185c38d856d08990e0605a923685ab56e423d42c7866249e215ec91300490a36043826185d24db49e042358526185c034416dab720dd40b681e7a94249e20b6c37502da063eb70927882db05b403e82e906ea0bbc146818f1512292451e8a8d03ce299411a826107ca4bf4542423580fa0bbc54482e9149228f454681e7046a29920f3c8170d5e0f4c3d282a7058d063e03e816d031e4ffc543418f80fa05b41ba81e725fa28e403e837503ce4bf4146837f02da29640f3828d031e0f741e9823500fa05b409482e9025a020404395b905aa280c503418f851a05b417495b9046a0b543a3818e846b0c0c93c41e7851a0e1403e816d03ce0f949ff8a5283cf0f2c146816d05d256e416a83f1031e4ffc37c418f86fe01f409482e906ea04b40928081010e0bbc11a8a47141a298c52d82a728ee4b240c788cf14f6227c15e81e714e508d603e865f046a4ffc5304235ab7236fc03e82e9046a4ffc52242d5870a01f4177869b14822954526865f1b7e08d2146c16d00fa4ffc51142358d5e206436383d30f4a1bc43bb8ba082db05b41c48381046a49e414683e527fe2c62146c37525fa2c641ba92fd06062c3211ac16d070e0e241ba828d046a5b845c48a92846b0a340b68387071201f409482e9025a020404382ef05aa1e9440a8383046a1a6c4ce8aed0d5e1b1c4cf8ba101c60f2211ac81507121d1c11a8a1887931ddc378438387960f4c34d8a03151d0b561ba807d14522a8c1f892fd169108d61748375025204b4040808705de0b54a3c92fd0b520fc454f823515210b5654e8b4515ee0fc444c85a904690a360b6838906ea0a34b7082d507a20f5457542d585de05b41ba828d2dc24ffc17482d508720e041c48b0c85ab0e245a4838915ca0e245a283890d5e2bdc59f86c70bc61d5c378428da7fe05b41c48387160105b6146816d05aa0944174837505de5b841c18b4b15d22d3c27387ed168d0e0e1ba96e107064ffc624438385de021c0408125025a04a41ba82e905aa05b4b70837d07060f249ff8b8c87930df4128837509ce0f243f68bce8793139c1d1818f0791) (ReplayFast.packedGroup 6 0x5b60d982ef02d90d7e19a95b4866704dc38495ca85eb0bd425c84bf23610c1e19481370e12310217ac8a323b90516122814485cf20341af422799c62a9a02bc057044d0b96029882885a70fa42ad41e183c20c1a15ec413137d0ad6122922482d700ec0b542918c5213ca147c6230ecd0a1e26a837a8493284c03e89d2811718a4b69808a840f081c50c884113a507ae25789a5095107a602c807d05d2585a0d6c5f11bb9065e1f881ea820f04a417780591bba0416131805900fa341c09396150c1e4a3a066ce3708ce38aa048cfc908ce3f52001c4cb157900068078fe92036000c0008e3b08da04147c4809112a6406414d90010906272a048c1051f123fa480780011c7611b40d6901b0c523b9c26c842111d2212c1b58fc701220b146774091820a3e240008e3b201e06b47f4846d203618a477384d9084223a4425836b020e4064939926b020a3e240008e3b201e06b47f4846d203618a477384d9084223a4425836b1f8e041c80c9273065a033c18b9233003202447d0885711be103c06685ff0c0a52e400792a3200103360828f89000238ec80781ad1fd211b480d86291dce136421088e910960dac7e38107203249cc19680cf062e48cc00c862f01223e8447192ad10ae237c45688e704d2103c9338393202a065c27c900703d2555c05e80cd1fee0f5434f87150b1e0c042588701289e19149a741e980d60e6496d8a38832f4b6c57241079fd2403c0008e3b08da06b480d862909b210840828f8905360a1c0888196820b406c4b38fa10d1e00040d68fe90c5200741ba81052032041c048d01b1fd2403c0008e3b08da18a477382c3012233ba0d6cfe9005a06b20cbc46f0c4a065a0d6c0011c75065eafb800b05e9050626c86291b61000e0cb8fa10282000c7734141a0361a3c0008e3b1fd200b437082c310de4002001d01b1fd2000471d802d02821b844a99019000611bc4d588090c723e2441b8fec832f3fa40008e3b032e4064237901b0c5200b40a086e112ce3e247748809059e13646298ee6832f3fa40a0901b000238ec800895312ce3b9c7c48119035905067f481412032400480d80011c76065c7e389531dce134c14b8f890dc218a415a82bd12ce3e820cbc1412032400480d80011c760bbc37089530c5e3b9cac4802902323f6416281971f4248cc93989a31fd2006418b832d0c521e2443782b525e6033c00785ff0c0a56fa0cbc1412032000471d89531dce406c31795891fb20b1401490010dc21a3c4378fe88283000471d829d05363e2480d8621000238ec37089671fd23e84016846f0d1e30047738107a616000c935900105822af2082c10505d60502082d01b05220ffc7ec8647277a008400f801728923fb414786e109a2041c80081e92b7238ec22e82c509a6046490488f5202a3fdc2ca8105096105060cb83a306ea0b6c1718fa10282033c1d289e6832f065c14841e992a63b9a0cbc95305b63e8477395b91c76406c4c6900082830d6cab995bd0042153c3c886fd26b504160a08696800356e480c901b00021bac8004091917213640484001807256e480c8fe90002113c22a808f00aa3fb2000d279000200e480d95b9203204140478b2516e6014c7c482991f8e49ac1628ee702522202082cfe91a0e183c93c80012b72406401c901b0c4201641788003020a3b9c45c82bd08423e8447088e312ce0b7c91d92ad1f12096c31d82990cca3f1c93587730732101c2c382c50912179c15d913d185610ec0f487211fed041601c901b1fd20164001800105e20b3c683860f0c1a49e4adc90192002065c7c481051f8e26a41cc840710c6038424485e70dba08240ef8248832f014c1138beb0fea097c0e281db1781041614c88328003406c7f480010007132c8004001a03656e480c86210dc204142278fe91a0e183c0008fa112ce3e2431d80031f8e0a644d5825b11722504629922b059e494a001c2ef0b0e0bac15c4001a03656e480c86210dc249e4169800300023f1c935832d0582033ca8983a5129e4934157400185a6000480d95b9203218843708105089e3fa415e927905de0dd40cb8fd90582544c4a7924d111e0b3c415820d2e324b320cbd01b2b72406431086e1020a113c93c892b032e0b947c4829906a65862172cd070c1a49e49b78beb0fea0b920cbc0392b7240640cb927885a700e480d95b9203218843708105089e3fa415e868f24f213cc1608fd924d60b4c0cbc6390c763fb47c4805528924b2c90d819705cb358c1b742d39fd2041422795b92032406c310842111c248ec37086650f02403a15ec68f1dce22e416184f2820b3fa401c95b920321b84177970f1fda115493c8105096618e4b3d8f8901262204175820d1f8e24cc14c88b91355041601c82ef2e1e3fb40c188d3012656e480c901b1fd2115468388630c1e3b9c26c854516da04141618fa0856b1194807428791be48ac016863b008a0a6c40486e1282e0a1a155c1192c390a3608c8d7482f705ec985833706820d1c97a8879259a007212bcd07003905ee0bd930a840308045ba425588d23942119c233244e2a32119c38906fe297a116d0eb0f92439a0ccc1fb032700cc0b09303256105b65bc89e10a162e020b4c4ff05ca14020b1c1dd04aa0fac50884df28ad051612183b8824b0ccc0a2411f8c561cda075c2630819020602c848280d3)))) (q (q (ReplayFast.packedGroup 6 0x98c20480a70162034c07d838f19fa0cb418b8ce305de1a142b1923509660ffc27281050e2a04bc02580ff01fa339463140fba61609cc138860f003237ca069c0b1246a338c05384b300c20ffc174826307360e5c985927304e649e4138817927f2158c30686112772006c0a38311030a012a058c3ff05d202c4069839b014e0ba41ff8ce3016203b406982ef065a314c20493b10d0a0b2c2ee40ed9b2e295a069d30b036502c667181cf014e0184174807d05de28c407d838f261609cc1388b710c1e006456640a780c20ba403e82ef014e28c45b98b6f16da142467181cf01f60e3c1cb930b24e61872053c2ef014e17ac1ff840905d2338c3f086991a36055c1ff82ef014e17ac67187e708121f8438982e90d32346c03081292616254c1cd838f19fa02c4069825d0582092c86090a1097e4732069cddd0ba62aca058c2e926160e3c67e83ff05de029c2f58ce30fce254c09484090fc21c4c34c8d1b00c206b412e82c107a2092c85084bf17ad029e03083ff08120ba4131807d05de02c400c801f004658541978a7f01a614bc05380ab01da338c138923306e632241cd8d7b08c21ebc0e881c307a2477c5ec8bdb090e2f5a0e8cab30c9a47d2058c06106ea0ba4131807d05de02c46719235029207441b9930b12a6250c01e891f071e183c81e80e901da12b41c081ed1a6234bc14d922c83a3098c17483ff016201f40a4835505de055e0ab8a5683870f441ee83d7156a4ccc1e0832d175505261c8812681db0d8464d40b187fe0ba4131807d048a02c4076891d029204ba0abd2db1bb903b60768149807a03a2076d23519c601f49dc95b91a0e49e409382e50ac6183c18b832d1ac212b452b8935009502c6122824307fe102417482630902076429880b101da295c9dc93b5020d03b617481292616034c1c78cfd2d2102c60f6807d05de338c91a891d0ede0dcc01e8ac527463774076406184c60bbc058814900c2055c4a1803d0c1a183c0a381c315ba2c7c59281d101d24a4c58e81df0d6259e459041d18162070c9fb8b2283870184058815712a601f448e83c482af01f40588061123a0ba4224814919c648d41ff840904c60bbc3b7812f277203fc27b815718c61834672827305e60e6c1c7832d0782075a030c149016248d41ff82e904c601f417780610386041468381270c1e3584256893515be2cbc5958b1d0a1a295a0e1c2ef06aa1dbc9dc8d5702af2b745788a572da22c8c1e385cf038501860a480b107fe1024174826300fa0bbc091812906e64c2c4a98943007a3aac1cd838f0c1a184436f8add15e22c7c5928b27160e286c67e88190302055c03081c503a2076c0f1880f152e2c84588825107a2169a0abcb27160e1d642f28af10d920ff456e8243207a35ec3b88b1103fe0a9c3cf88ab05ad052605883ff05d2098c03e82ef0032007c011961504e248cc13a8a7f01a60cb430680d5014e02ac0a38d7b1d562b74b688a97163a2c441e8852881630164b6c80b081db3ffc88691b30dee47e2058c0590af2098c02c812f01fa03b49dc923507fe1dbc174835519c610241cd838f065a0f040eb82a102ae02c496d8af7153a2c649648b4881630ba420483ff246a338c0eb80e300fa0bbc3f087af01621e7c44a8ce5126a2c4c5978a1d16622a6458481d30e7a1bb40a441d794ae28643ff878d0fc21ebc2d48ce503ad0d5662993f9025e4ee419680fd12f10cbe03e80190046585405487d685e7141c90b40b185e602c413182ef065e006401187d701aa4b6cb64432f88120ffc3d786990fc20bcc15082e9112a0cbc01e927101d10cbe49a8ce515e62c4cb738dbc81630ffc204826300fa0164b7c961519c6049c058839085e748d41ff82f31d7604a452b859114310bce91a8fff07fe45fc1798a1903f62b942e591f085e7430c91a8fff07fe45fc20482e900fa055c52b83732616254c671910d26ce0e6c8fa87e10f5e47e41d28491140a2c6c3ba879f162e1de45778251033a335a0abc3ff05d20bbc57a815705e62cf42e9836f27d62c5467182a70bb65b2486142f382ae0ba457a83fd05de2ce439e807d143e0ffc1ba86af102e371419783d907a62bfc58a839b071e514c61b8b3b16161e7c179942c865f0bbc59c86af02ae0ba457a923507fe42641538b150c5a0dcc61b415785d22bd41fe82ef16721cf403e8a1f246a0ffc54d832f093e2cf46a686af102e42647eb82a702ae2c5457f958107360e3c59a8b3b161616b43d18759263d0cbe1748af500fa287c91a83ff06aa0dbc84c8fd7054e055c197436f85de2ce41ff86b10d5e2cac59e85d506dd0b4e2ea82d286ab0f441eb832f962a2bfc34c832f26cd0a861778ae715c22b9428493b115bd0a7e5738b8316ae2e445b281810eb23622124c07d147a01f41778111049228ec51a8a2b145e3c0c4af8241a57e22ec48841c396522c4458f92c9152d03ee5b78b7316a22d7c1be80fa830b061412081c31a1a204a120c43d19120a6c24e41858706371a07dc18101f609f4120914d082622944548893117a23fc150829f06b20d540c293cf0cb21fac385826d294a2284476868d12710e0e0e18d0d08f2409a1c0cbfb17ea2e5c5df8d2917ee03ec8a688bf03090dee15f8a1883870b04161857507fe070a1b8d27308bd0dbe41080eb19c61f9a1b5d4650ec62e1a0d9d3f914ad) (ReplayFast.packedGroup 6 0x4c5c7e984df00061a2434791491f1e1684aa140038c4e000c7e7413d92a6003a09dc113001e0d0c1a08001067a03f4346803d0c4e48cc7e48fd50bde12fc55e8fce8227003c01e83430682000419e832d1f4a1c2413680fd0c4e0e3c09d81131f9a104c919936f1faa3e0431d8937129e533c7e74113801e044c02c89a9007a04f40418025067a0d0409e813f03c226a401e8d5b246609d43078146827f1a7caa1967702c6320a09ec9a9007a0d04046840712a6250c028804f038a31e430781dd028d04ee007833d06821a2434781851f1d044e007803d06860d04000833d065a023c00f805500a63f247e58f810c7e103c7e58fa50e1209b43138fcf0996114468286890d1a1a3c7e68f8f18a6550ca2791d8801f0d0c1a08001067a0cb47d2870904da189c76c800f00723f2401884d90276023c020801f009e01540298fcb1f0218fc7e78451187e10847e688df24aa044c21986890d1e13ac7c7926d09f634dc0838999012504ee1a0833d001e3f3c09d95b91fa904ee1a183410002189c19e8fc91db200c426c844f0842238491d80fd157a1bac2ff86650ef63f42007c341067a003c7e44113882209ea007c33d06823b640078f8f1c520d0c00080fd0136189c089400f867a0d0476c8e290686000407e8627001e3f249988fcd013a044e3c48fce81ff37e449b400f867a0d041d18fc9067a0d0476c8e2900520d0c000832d1f4a1c246598cb501fa0c5c26c93171316237c47488ad10ae0c04007813b017a04f440f8113022e4f2a07ec3430682000419e832d062e03f409f8fa512ce3e047e480ff1faa56e44a992330c5e38a42f78ed900320ed40ec82bb05720e8c1678fcf09b21c24207826d0c4e046423492f30bee237c45682fd050224dc354816483b3185434e82d903af1a0c097c0070cfd03fe1a0833d027e0d0c000832d1f4a1c2413680fd062e03fc7148d070c1e04bc0c2c1852a8504be1a0813f067a3f2476c898b068204fc19e83170686000407e832d1f4a09b438489671f0218ec7e4840f0c4e237c472893712b61aa408f40ff92ce3e0431d8fc90c4e00b4237829b025e075c76c80c301fe1abc40441d798a60b3c77481c38dd63f3a09fc0fd06860d040008627065a0c5c16287cb12ce04fc7c18edb1f4e314c4a989430e120b3c7f2860f2a86061471593dd253e222a09fc0fd12ce0b141a183410002189c196813f0e123b547be8c5312a6250c1678faf0c1e550c0c28e2527ba11bc4468ee911ce1ac49ef413f81fa259c1a1834100021f2c1628627065a0c5c09f8ed51efa314c4a9894304d20b3c7d7860f2a860614712846f02ae3ba209fc343068200043e58627062e04fc0e181d18e6e4dec4c341c386860d040008317027e00b498b80fd0f96189c0e1895312864044307954307461cdc4b58973115a239ca7696332006530c7f941c386820b1409f834300021f2c31383170e6e25cc47394a91dc104fe16280fd068204fc0d695b912a638020d6c3411c6e3b8c09489a9128606146e0413f81fa259c1a1834100021f2c1628317027e380476880390c76059400f858700b2023a0b2c26d081e189c39b896b12e624dca5c88e70d560014212413f881e03f44b38343068200043e58627062e250c054860f05760614710863b027e059434686ab1c5a530c7178e3508ce266c9bd89ee82cb09b42078164827f00047188737027e52e44b5418598a60b741a081292cee07744ff89990422177a07fc46f005a055c4d540fd86820cf409383430002189c1968953128603f430680ff04d60b043478fc91f4a103c38481851c52261c46f89370c7618e47c08fcb071e486a0c2cfc9081e04a44d4886307f212cc7c0863b188e237c7e7846713dd03fe1a0833d024e250c307860d12a603f401e83430002189c19683171f1e3e2c7c887cb04da1c2420780ff1c4604a44d483f901c23dec61b863b028e3e4c34681658c16256c08f4147871e218c09484df13fe077c20484b11aee0ef417840ff86860d04000832d1f161c24136833d1f1e1f2c7c88127128618344a980fd007a189c18b802d01fe4c5c1678f9b028e055e20786270d621a949ef88df11ca24dc4ad89ec828f00b42378ee91ef61afc02b8a511eba3e4c7ca868d067d03fe1a08f91005a0cf4093895301fa11bc207834300020cb47c5870904da189c07f829b0c7604bc08882f10dc2202412d86ab282504be022829b005a11bc49186b12bed049e0b282c1058a3b4a091c40706a903fe1a08f7b071e33f207ecfd505823e72069ce810582393a058ce391cd63b3c37b8ea280c30184174826305de029c06980b1024e048c07f80fc824f4c2c1399279025e183427b8eaa8247338c05880d3014e01841ff82e900fa0bbc1cd838f065a075412480711d7217746b0812681ff0dd41cd838f06ba0a7c286881916aa13f45b140fd80fa0bbc51d850d146902c617780b081a7029c1ff82e900fa0bbc05880d30252049c48e8d610942295c07dc45b10b1034e17780b1078a029a058c685073649ca053c0a7081202c49d88b70816348d467180a704c603f4091803d01aa250c30880b1038a40f493f40b181fa250c30780a701ba04a417484090162034c07d838f19fa0bbc342923519c601841ff80ff09c24ec42ea82ef11ba30341ee8c890d5e302207fc0d509be37d425840fd85d2)) (q (ReplayFast.packedGroup 6 0x1dac122862f00960a0430c8d370a0a11f432042818c5e13a42728597048a4744ac98ce505b234dc30a86830d2e0d0c003427b9e8e07dc8af425d8f96189c4c0425581fa181419d424b83ee00bc09b8709074a4bac0b0424992fe0c1c8d340a78c5604dc3849536810f021c52b404b873207a4025803904ea183cadc834306820924440961514ea029c281969284930e64120c1e905a908be2ab859283d300e402a891d01db0164046404b8732012a028d0ad05824722027c709254d012e02581291372024a025c03904ea183c02580ed03d201641cc808d1d5a013c0288407038a08bc9fa8d36845f0e64203803904ea183c02580ed03d201640468051009e07142448ead05e21b7469b41e991020e3c5af8add00c60dd41778b7307360ba40ea8b7516a20a8c120889081db00e4adc844f14da023a025c0ed00b200e413a860f0732101c75684890bce012c1da843b1a6d03ee09b923e8097016401c808d00aa113c25983432b72158c1c7936f067a0cb41a083170096295a076c4b3007209d430783432b72158c1c7936f067a0cb41a08317011e015444082e903d203b402580fb0941082e7278e551cbe1bdc72441e383ee0f747068e131c0e387c233870902c9076e7498e810dee39820b2c4711a7504f650489ce819b118c02387e4801f188c00740bd880e4b64030400f8f9a0742002c20b2c8e082c23a80cc8007003c00183430682000419e832d062e40347d88fd7202e3f9c2b187090ef611aca4b92bb12d6001401888ad06023b9491c83a31f3e013662b8942801f000c1a1834100020cb418b900d1f621c247f3800f0ee604f4adc8e38801f0d0400181651fd618bc05e93651f0e013434282ef0d0618ccb97900d1fce114c1a180010c560cb47d88709062e3ffc007803112924aec46f9255086a10cca6a857709d63fd425b928b1c72060c2584165817a18bc322814f87361a0a09ec46d2db502f61a180070736113c1a08003065a3ec4806862f0686000419e831726b610fc33f8f870c6619147f58fe71ffe18ac4789005017a10744a484b509923b947fa94c3202502f62278fb111e24014026841100021c241368cd319a23f5c46f88e524aa24dc4ad94d5086610d439b8ff509d613bc2ab855d0f8e1e843e6814f127e253480988db0d2a163c2c482a5074a12a41e092d517d1003e4a98ee480070d0c1a08001062e000c3e58165017a003c07ec6270e6e4dec4c5400f817a059400783430682000400187cb01fa189c18b8edf09961cdc19589731dc6239c0ec95b91c0102f61a080bd001e3b6a09dd3310e2a168463540bd868202f409d95b91fc904ee1a08343000600043e585551fc20cb47d38165027a03f418b828f12d625bc926890b255a4f947c8869f016a04ec2fc84b32b4e55744968fde82770d043758fdc817b0d047158165027a0d0c1a0800100061f2c07e8627065a0c5c0ed8fdd0232134c09d80b50e6e134c4b5897312de215495680bd0bfa1af42ff94b883c355742d0933083b70d041968fa682cb003c1a183410002000c3e580fd0c4e0cb430287091daa1d0435e895711ce262c7d3413d801e0d0c1a0800100061f2c07e8627065a31bc09e86050e121af476a8fa91f4e255c01888e72c6504f61a0800f18de0d0c00080030f9603f431383170e6e25cc4b788e7255a1af43468edd13163f6a09dcfa7035a3e42007c953001e00f41a183410002000c3e580fd0c4e0cb418b816502760bd4567826d0e1204f40548c83128603a4177860f03da550c1d183ef07c22bac4d88b9311aa1a8ca19413d8e121f2c3138317027a3f6c7c89245074a058c44d894f12d627b4b9e413d897e25fc7c9413b82ca04ec00783430682000400187cb01fa0cb418b81e103b606b409e41db9f163e4c0ed8f9083c300f41968943158a2dfc30783ed2a8505961a1833d24e205920edc7090f96189c91494dc827b0d0c1a0800100061f2c07e832d027a3eba0d6c7cb0c4e1a3c117894f02c749344568162830b0e9433e41658966003c05c83430682000400187cb01fa189c19e832d062e059435e894f12ae493445688e7030a3ebc7fe8fe502c63e740d681d988d226120c2c0fd06860d0400080030f960cb418b81850e1204f20c2c6270d7a25544ad89b1135e20c4398865b15d50596344868d0d1e3fcc7f78f930dd602a465f954317260bbc9df921118f1058e38487fa827704ec00784e082770cf41a1800f0682000c07e87e700021f2c25e8b7e822700f47ae400f81560d0c1a0800100061f2c07e8627065a0c5c00784b309be04ec09e870912fe1cdc4b5896f255a17e42fe86bd0dd617fc7ca8ffb02263f7209ecfa706563eaa09dc341065a04ec1a183410002000c3e580fd0c4e0c5c384897f0e6e25ac4b792ad0bfa1af42ff895320223e747f28113a62e0014a5c400f80060d0c1a08001067a0cb409f800f022625fc09dc9531f5d044e4a98f9c801f0cb419e813f00060d0c1a08001001e1bac7d5897f1f29003e196833d027e02ac00180fd06860d040008317001e3e2c34788631f563e9c12a8e24801f1f2c313870912fe1cdc0a3896b12de1a2448592ad229217e42c2952f1f2e163c7cd84cf1f29000e07e83430682000419e832d062e003c089813b1f9a04f47ea80031f91051e3138ddb0e6d04fe34f90092a85000e7d287090bde) (q (ReplayFast.packedGroup 6 0xd0419e804b0276019423781e305f60d4491589432436183c835829b27ba2ca458882cf267d078e0f683a3074a4344516967682074f7c47192ad11be22b4237830080cb00cc2b184b309ca0bf4122806508ce21dc46f88e911ca238c456886712b64ab40f1810303ee0af40678f79026e0c0637582f385e60cfc2fc860507a20c02179c3dd07aa23f455e42bd88ce00cc053835505531bac3e5819f833e0cfa081c4b30ac6119c43b88e512b6237c456840f02063cfc7a08f0f0a4e2654384949704a20e8c08f87750ef24cc419d8c471df9040e08c84b308ce201c0d4918708ce046408141e388ce078c6b78e0b1d263a44730877b03e6131438485270e32265408f8181036e21ac9ed41e3806607dc0f18e1d04ba387a032c9d50066103c9ef846f11be23a44568857054e3ce4871918104da04dc293899500ca0e8c9988a5729c2424a153c8e512b623a443388df115a07dc7b480a71e2909169ac82450f6a45f2122c56303b2237c47488e5115a219c42b895b048a07dc78e80a71eed0916234919121d2463c79e8d730e1204dc38c899512ea1d6408f89a127b61f14a9941e58f961c2439b896b054e25ba0c2c13729a1021e0f6813b0966012c001833d065a0d0c2b1836f019207ec0438745238646d48e391c91d4a3d4c26f86eb005646a40c290570216495c99a8c032e0e259c67883c308c1061637581ed124618ec14d81112a8e59dc4a08945215a4934956950a810f000c0f6836f019207ec1a1813b0ac612cc025832d010e192487b8f1121e643e473190fb09be1bac3e590f10d1a1ad44a7895712a2495492c8909247653ec877818509d65ccc816829b04b506160f2851f20e20444b3b4087800607b41b780c903f60d0c09d832d06820aa404391c1238a01a482a84df24ae467431c89670d25021e1b781ed01920aa400181fb068604ec2b184b30f96021c8df8f4f20a6137c8d2818512ce42a2043c1ed06de03243e5800304da1c241a1813b0ac612cc18b80870bfe180c179408783da0dbc06487cb000607ec136870905520aec1a1813b0ac612cc19e832d06820c5c15e827b1dde11d44b3808704890af600181ed06de03240fd83430276158c259833d057a02ac26f87e7235e1bac23a8c1105de31e215ec003026e0c5c1be835d08260af492b904c86fb1a34922896720990d76136835c85770d0c09d85630966012c74f8e991d463a847068e4109be1bac3e592571d2e3a5415e868d0c720aea154c70904da000c0fd83430276158c259804b05523a7c74c8ea31d42383426f86eb0f9618ec74b84130d1a0aee49b894f0d690aa63848003026e07ec1a1813b0ac607b41968341062e00ac02282a9236647048e2806908ea137c31d829b234e1a4c20980a92cee52e4088961a8553000c0fd83430276158c259833d062e1f2c15491bf1e9e137c8d28185215202a44a1860f05760e8c93042a98f961c2409b826d03f612cc31d829b055209ec8d784df2342104c346835daa4a0f4441842a98f961bacaa38941128a0a9e45692ad132a0f442fc40c9868604ec2b1804b00060cf419696c722be3a0486e916722d2459479a802b0dd603248208d39157635d412d8111128259dc456908d15ba0a9c4ca40c982760cf48b2915f22ce1bac1a19169065a43743848003026e012c740802b1e6a5b1c2b184b3062e00548ad973306ba495c24c811118f10056375826d0822011c31c8967211a1a3c06488852a4a0aa400a436f868604ec2b184b30096000c19e832d062e02e401781f704f65b1c74090dd22ce45a48b2811904da04dc38486eb051a41041ae915b0c72259c215908d082203221aed21b2e660d4427589bc86ab43ac0fb8f1e8677074c1018c871e7a21c405dc635291d019605d806500290cbe162825c85730ae418b87c91516437478882c514310a1e136896315161c24004802b0e6e3a8c74b8ea112b625fc3468e4f0c1618ec4b38e4081430d0c09d85630966012c001833d065a0c5c1ba82871d22459c8c791771aba43ac6af8d090056103c43b8527014209b409b8709158e237c0ce80f503a21de43ba922b115a21f43e18cd70e3222f49ee8358850f0cf41a185a90fce04ec259804b00060cb418b87c9065e398486e90e121d200ac346846f050e0cec9be86e10cbe05fa197c7c9067a0d0c2d487e70276158c2598003062e09b4384899b12d625cc4b788e7255a4a148b2915d08261a3493789370d6a1b8432b865902fd0bf60fc81fb05723cd47a08f3f18363c3a179c9fb0e6e26544b783d1255a4bba0a7c06b14d104ee09d862f0c8a053c1a1800705e50bd6384938e857300bc15c42d7a37a47247a98ea5058a0b5a179c13b0c8a18bc1cd867e85cb1f2c160897f0bd243ca09dc62f128604ea16cccc923810b5e0d4885285030a0479d42d59d163b143e58ec2857300ac0198e0c848b06b477f413b86820d0c196833d0006012c317824502760e6c23e972f0b461a0c321883507320ae46ab92db156e0bbc59182d7264e517493887bd05d60b5216bd2c71d1607dc70b42d59aa60f0209dc39b02750ae612c821a82771394274813b0c5e19fc20484db0b2a4fc497f42a38ade260cb1b413b848a0cf4196813a8543381c1628e6a853f033c7499169231204dc0d4842c851f189c315916685033dc43e58f6e82770f0409d84e4848b) (ReplayFast.packedGroup 6 0x3d4c162811913b9034609d970706860cf4004806522d20cb406782091286574c3079543215a0144a6f40c995720bbc1cc813c814311d40048065067a0d0c8b48b771652014414d896720ad021e3bd84770352304c1ce8a6e80130cf4032808701a20024050915f0dd6032407187c90bae458a064c13b067a012cb63806522be012455c80c905de04644e740e3810e019419e80d1065a437400180090056188c024831715150346001800900560284043862300ca012419683170f96034454590f281a3034405087cb00ca00240438623009212cc001832d062e1bac07180f30bf21ad4160868920e232fc4b382cf157640b2079c95710ca019419680030012012404383170142038c0ae81a921e9038e3e58a9481a302843e58003001200ac043862300ca0124196831701a22a2c78840d189ca00ac31183170f9612cc1628acb01a243cc85080e31162235c1f140e3932a0e8c99840d18dd62564aac40098142021c3118065009204ec0258003067a0cb41a183171d023a6473187cb0dd60024068894f115a26541d183a5041657840258065010e188c050833d1d021f2c74c86eb062e0d0c19680030276012400480d1129e16a4731870904da02e426f82bb1d2e18ec2098cfe81a312cc2fc86b5058a1a3470684df1d2d00267318709026e1f2c25984e909c23a7c055899b151625fc4b5896f0012082c95689012971028605087bf010e019402484b30096000c19e832d062e459c8d98ea321f61f3423a802b026e0b642eb816110ba22b44ca83a308c10286043862300ca01240258003065a0c5c75190fb00562a2a043c06502764714032813b00963a84001802b0c4e0194024813b067a0cb418b90f915161f2c8b24065809204ec259804b00060cf41968343062e0dd4019849b00ca4a1447488e510ce256c3ce8d15010e43a4734911b1a42442c50087cb08d21cdc2fd819f0e0a1c0c40c87870dca085a043c32d0006019402484b3250a23a4433879d062e04ec1a1849b0096021c7358a012221021e043800300ca0124259928511d2219c3ce88e3255a23944ad813b0686126c025833d065a0c5c3e5825d0e6e17ec16286051ba21b84375865f0cba3c5473281e30bb605fa043c00300ca0124259928511d2219c3ce831702760d0c24d804b067a0cb47308a0121c9019609d83430936000c024804b065a0c5c067874501f5018616083a501460aba024c13b0966012c001833d065a0d0c1a0831706ea07b42b1808700ca012403087452322481c43b81fb11be238c901924d255a137c8f3950b0142433a030c04906ea0c5c1a08343065a0cf4001804b0276021c03280b90ac607b4259928511ca238c4ad92ad00c243a488d825d058241dc050d67705d2314a030d28511ca256c474886711be22b409b87090e32265405394970fbe047c8c78e8f102a09440d487c901a254c430d404986ea0c5c1a08343065a0cf4001804b0276021c03280b90ac612cc02480611d0e3af47328ebb0f964a14384847080c3119c43b88df11d22394456886712b601847488ecf014e39aa030c46710ee238c95688e512b6237c45680330dd601840678e93026e0bca030c6eb08ce00cc0cf87c91592149c38c8995299a09440c081b7273e186a024c375062e0d041a1832d067a000c025813b010e0194019856309664f7c23788df11d2239492a88ad10ce256c081824501c601240fd81f103ea029c03082a9065a445c26f910329f643fc92b903280c34f7c474884b11be48ac237863b053601149ee954b0f5652143888076809312cc1a1813b0ac6021c1ba831706820cb419e800300960194081824501c64f7c472895b11be22b4474846f017200cc207806121d6357468581370e322654384949704a206741d181d3023e1dd43bc870d2792028407986e70caa4cc497182f900924262079c0e327be2384481846f0066048c28d8523270203cca734061810e12cc1a1813b0ac60dd418b8341065a0cf4001804b00ca040c12286eb029e04444b284eb00c1053e0f68375062e0d041a1832d067a000c025813b010e019423781030966158c12286eb057a4f7c470890318f202ac27084b30b92148c1cc814e857b2c941778c79015602942708d710b921482091c46f0245091600193df11ca256c46f88ad11d211bc05c8033081e07b419e832d062e078c6a6917f21c6352c09b8527132a1c24a4b8251033a0e8c0e993171286080c307887510e2550c45e883f212601249c041e380064f7c472895b11d2219c46f88ad065a0c5c053910d05ca41d4b3b896718a604440f1902e8207021c25993df11c64ab446f924d06ea0c5c1a08343065a0cf4001804b027601942b181ed020646048fc81fb23e6137c8f0950b218a59dc4b38c53022241840f1c2cf1989040e04384b327be2384481846f06ea0c5c1a08343065a0cf4001804b027601940f681030b5207ec270919301561bac63c81110a45040e04384b327be237c92a846f06ea0c5c1a08343065a0cf4001804b027601940198103231a464c26f86eb22f253ec8b892572096048e14d88088207000c1968343019e04dc04384b327be237c92a924d06ea0c5c1a0833d009604ec03280330ac607b4081920509be47a4a7d91db03c609141ee931121a259dc1748122848b0d0c19680cf000604dc18b808709664f7c46f88ad06ea))))) (q (q (q (ReplayFast.packedGroup 6 0x34e7528ec9141e18a40cc40878176000c024813700960d0c18b80d31d4a18a40438e1f03ee03d2043c04b068602ec0048087065a0134641805d12a60bbc1f787450bd9034e05d8049062e1c2431387cb01a603e64b5873681a702ec00480490096000c18b88ad121626541d1804d01a63834aa881031d35034e3e58709023e03f44b1896f07a24ab4a6e8e112aba04ec2c2927d1c2902ee00480490096000c19e83431d9e3a4475180d31cba02ec4b1879d0f9a217493d8ec7115a242c4728995250a0e8c02684c12aba04ec2c2927d1d7d034e1a1804b1d9e000c75180490e120cf47488317074a092c4ca8e1d116a22b401e886512d61e7408f81ed03f60f7476383071eba3aca043c0490096000c19e8343089e021c7678e9101a639741d28995116a239c38f8ea281a70cf402580871d22113c0048003065a0d0c1a080b1017707b40fb805d1c39021e1a1804b067a021c749862700921c2462d8c5d089e09b4001832d06820c5c1ba8e8103b635bc207871f0a4e05fc3b988df11d2239447082510f8a4964485886712b602ec329862f1366527474480f901a6393434789370c6604ba069c04b067a01241a18e930e12000c7408033062e4c5c746800912a604ec70584c109263a12043c44f0092012c0018317010e1c2431387cb02fe034c0798e0c820704ec26080651d2d034e18b8003089e021c02487090f9605fc004804b067a040c0f681fb01a63a7a0bfc03302c9034e02e8e4f01a60c1c0898e968207021c227804900061bdc07dc7cb0c4e0124004804b00060cf4196831712fe393c4a9813f050d021e0018049026e00240258343062e03ec2278ea50c52040c0f681fb1d92017472f814f10ee237c471924d255a542c043414f89963af209ecac51eba0f0475a84bf16d5017601e805c82073a94314844f026e0c5c91f40fb9c3e07dc752862901eb13640c940f3805e07dc545408782263ad2024c04b065a021c1a1833d1cc203d402480cf00060c5c731895301e5021e196808701f611a423990f481f70cb4043910708da43ca043c0fb000600ac07a8049065a0d0c0678009067a43744a9808703ee3c4207dc00300560cb41a180cf01ea189c024862f00960cf418b842311ca248407d8103027a191487281a90afe1dcc0eb413d8056189c21188df24aa437c39494a320561804563877308fa4d92081c003065a0d0c067802b01ea189c21188df01f6238c95688e512b6495402483170f9605943008103294604f44a98f12827b13641974103862e000c1968343019e03d43e5937d0ee600ac313842311ca256c024862f0c8a19fc370819f220e28041968343019e000c07a862708460c5c08182a681f70cb41a180cf000600ac07a8627084623a44338049067a0c5c07d81a91402268448d8131027a053c4a98f0e829f0cb419e8003005603ec18b8343019e03d43138a010352022c48d842311d2219c4d08131027a0464871413d8aae0cb41a180cf000603d40048341062e1f2c0fd81f702ca1c040818f171e3615042dd928b0b8624d461040fb865a000c02480fb027a07dc4a98f18827b0cb419e90e48277163caae410392a6012207dc003005603d40248653065a0d0c067833d062e0dd48728627247e04d43f7842311d2219c94188d90f964df40b287570abe18143828917122a232c4bb8cdb047a0b041d883de81eb0cb4888832d21f60cb41a180cf0c56000c025832d1cd6012419e83171402254c1aa40f38f960a84703818704a9021e3e586271e22373c1628acb00ca41c40f090f080930d0c196833d0006012c00480490fce0c5c067808701e6033c87b864921f2437487987cd0dd6133c5ff8007184903ce313810301ea445407990e881eb00cc313842311ca256c07a90e3045a03ea07ac0330c4e108c472895b0f9603cc07d910881e7135407a4087a23643ac735911722221f343bd81a90bf64dcc2254049865a012487d8049009603cc1e2808681e70cb487a4087865a012419e90dd065a012c0248e63065a0d0c06787cb067a000c025804921e6033c87c84830dd61dec043966d09863694a828c0e80930cb41a180cf0012012c001833d062e0124081813b01e6438c88591070f965bda079c0cf0e3e23944ad813d029e1f2c39380f321d1053e2658bff0b962fe209ec4cb019e4df45fe87cb2ada2b0c874413b82061c7c4728921223639ac888877b0352160a081c18d221611bc0c68e6481f71bac0cf40f58f9621dc472893103f616e2079d57721c902ee384811f0f82525c40a88ad0e321d6429381810dee09444ca81d3014e103c04f8e8f299a03cc0db83af10d202ec623409f8dee149c12888ad132a074c38c8709026e09b4019840f134203cc1d7868f126e010c15186351bc9010e021809f105d03ce3ac83fb030204dc1368033081e233446888cb117a25ec11c894d270258dc07a86350dc61a2c16886ca81c7074ca4693c9138e264c2008043047103460d4802b06650326a918994814322b44ca4065858a1a3404e92ef27ce0bfa004c0090276012602584828013012c1a1806500123a941a1800900ca46d4024813b00ca00241a191c680930d0c19e804900ca002423a92710142012c1a0916923921f3c37591c301921e142e880d113e24f8408c8a6709be4eb2068c341067a012c3c2800900ca0d0c8e4916901a2) (ReplayFast.packedGroup 6 0x241a0831706ea1f2c384802b026e09b454583330e6e074492e819d12d625bc6468c8b115a4ab438c8995074e0f440308f4902763d14209868d2e7a24dc37486c10c6e18ecaaa406192161c241368415045252742c2955d1e8a1a34b9e89370dd21b0431d8dd480a30b041628f0a80870d0c02191bd00c2010c00a8003010e00ac0248009067a0cb41a183170352014423b807b238d0146001808700c2010c00a804900120cf4196834300a206a4015831700f7254c09b8f5303ee0b140ac885d10c2493442893e5215a07848d48d1d29790146021834300c2471c00a804b00060c5c8da84830dd601447a981f705ad01460218003010e06a403080150012012c1968343068201ec028805d19060134b32867880f728c45b9807d073a593c98993c501ce2704408406180860d0c8e440438006021c024813706860c5c0219201035211b49a9842d0ac6254c2534043810e0d0c021846d08d247ba021c343000600240248087002a0c5c314802b026e48fc9a9842303da07ec0fb81a911be47ec7b8924d007a017486580611eba479200ac0870006012409b804b067a0d0c18b8015232645a431480430ff209e48c44043867a0d0c00a919322d2012c001832d062e010c4a98f4109b20a7a021c343067a00548b4808708da462200ac015062e0cf40018049010e010c14780a30176034c8af4015862e0cf40018049010e010c14780a301761c24015813701d200548b29161271e05840d4885f0c121b5403d401581d20c5c19e80030092021c021828f014602ec05c8709005604dc36c915f0dd60a3482080150206456a074c33d062e000c024808700860a3c05180bb017203a413d407b86a201ea074c317067a000c024808700860a3c05180bb01ea4594074802b026e04640af923d10be0d44304807b80f601d413f80412e5a410207ac33d062e000c024808700860a3c05180bb030a4582074c33d062e000c024808700860a3c05180bb0352458205dc709005604dc26c898b01fa1f7c0c988df11ca1f14456895b0e322654a4b80fb081e11bc03397370802512a051c043010e0124001833d062e02e48b3897d22ce103c6ae8d5f051e1c2401581370db245fc94287df032611a446f81a3033a2b1c0b288ad102a038c4ca4043867a028c79f8d5d1abe01243848003010e00ac09b826d0012012c18b9167051e103c05d918f1a1207444c386f70a4e2b1c40a88df03da068c0ce8775115a01744ca870d2132074c07180430b5e4b8c34886350e5502ee19e80a312a63cfa051c33d0006021c05180bb0352254c79d40bb862e0cf40018049026e021c05183430c5e189c015804b017619140af886512e6525c3b993ed000e093205dc9b70a4e03da051c0bb03da189c0248709010e0024001833d062e047c22780fb1e6a459401e80e9274e0cf400480f50d1e3cd401e8003010e00ac024813704da457405190410ca21afc073812b1961047e0248003010e012c19e8317023e3534b63809e823f0c5c19e8003009600240248087017607b408f86270e123cd48b280f5007a4e9c19e868f0006021c0158049026e09b48ae80a324ae410208fc9fd01d103ee293809f0352354207acf3500ba4232074c6270e1200ac09b826d1a9a027c79a916501d20174347908c813f189c384802b02ca1c7c56387c50f82237c47488e110ce027a074cf3522b600f420880470c72220c41e809701d102ee31380490e12000c043802b026e09b4025833d062e02ec152868f01ea03ec8b2915f2d8e1bac0b0810310ba52ec8ad41038006021c0158049026e012c19e8317271e05841a8885f243648ec8208d3904b503ee05d82a50d1e03d419e80f792a63cd2051c41301464bb207ac62700921c24001808704da0cf41968343062e103c3ce86f710ba2194227846f08d224dc4b98633292e1dcc9f685dc817701243848003010e00ac19e831706ea03d49c783fb1a9a02ea07ac003010e00ac0248137062e058442e88ad132a0e8c19e8f35009a4232069c087067a11cc8b040bb8c4e1c24015813704da103c50089630f3a1bdc9c781930f8a1f0442e927b10ca11bc35388ad0c1625cc4ca875b292e57c43c3863d12ee22ec4648514810f000c02481370012012c19e832d06860c5c1ba80bb010e3a4c62e8c5b051e3a0406982a50132382c09f805d1d0a07b407d40998066103c384813709b203f44c587df03261f143e088df11ca09440f788ad12b61c644ca949703024f6c3ac88cd11a2232c45e8239129a0d6404c868b0505034e025833d010e3a0405d83431d26000c019831700921c2498b840f051e316c62e813704da0dd4726868f01a64a143ef819311be23944718251249a22b449b895b255a1c644ca8737292e06041d583a90f8a03d4101840125420ab407b86c11bc903d63ad887510e222f449d863d06b1034e05d833d010e012c14a40878176000c024804b0686021c07a8ea5029e012c1a1833d0006002402480bb010e03d418b8ea5026e0cb40698629032503ee25f819281a703d418b81f71c3e07b472f83a5026e034c75282c1007a04f207ac3170e12189c3e58a3300664c5c4b1897f01e6047c0f68e591c0a25cc01e88e72c663d747294087817600240018049026e012c19e832d06860d0418b808701a6189c3e580f512c603ec74f8223057103d60f6805d1c31)) (q (ReplayFast.packedGroup 6 0x1e436d8fb506a2066c3b98009074101de4a98fd51fae21ec02e80011f6a1df414e81c30cd501a67eb862900d2259c7c7812704d6254c43d805d26163f540008fb5062e1df414e807711c248ec33586690d5e18040ab40779fae00b4036d2f31f9d01a67c0806d00ee3f540078069052e3ed203bc02d1fae01dc09140699f0201147eb89531db201a42ac406d808a3f5c31486e10d62261446f922b01223ed41a282971faa5a1c4a9806c81230114030800f1faa2b4c17840879fae01de2658fce80c301847eb8fcf09963f22030cfcf00c20164714844f02223f5c7e48629130a23a442b80771db225d47c789671f0201142ac829b00f70a5c0438fd480ef018402c96d880c33f5c7e4862900ee01ecadc8e29130a23a442b82ef0222254c76c93b912ea3e3c0308f81008a57dc14b8087801e3ed203dcfc902223f5c7ea86eb00f604a471485ef12ca048c2758f812e663f2c61e829d00ba3ed203dc0771fae1bac7e486290222350c76c40779f9201d623480912b7238a2038d70f1f9501b676c806982323f3a033c2db0776100c202814502f9014602890d1057e3de2030c64705b6036413182f080bb0024985404d8f9217ea024c77d0001010eabc846b28e500ae3128ea6802b00ac00a923500124c2c316401580124c2c7a883ff22ce002400792350092005487d9275008647248db87071fce4714ab1886512e655dc8dd40158092005485583ff22ce00241d2930b16b20afc7a8402ba46a005485583ff22ce002401540438012010a024d2351fce0ffc8b38009063a0eb487d804398ca006cada402ba6163d44034837a804f101c2f34015a376002498583ff22ce003c8e2896724f248d413893fb20aa3a8c7f38069004e0eb4022829b08ee0dda009c00924f1003e9398009862e0d0c19e8003009204dc04380150086003c02e800903ee0f544ca88b510ca26844a982808013013400980430006021c0158049026e0c5c004919d237606a44d0923d2afa217c1a880770c12486c7a89055008a01848d9811900e900260078953010e011c208804d0026000c0158049026e09b4004833d065a0c5ca8d8f51148602740f091a680bb0134009800f0086005400180870056012409b826d00120cf41968341062e254c0348f5100ba07844b391a720aa104c04e80452a350186009804b1985017685583a501920afc4a9853c809b004c007862f00860054001808700560124025833d06860c5c315804f009a0bbc02e833300da01c44ed8d0313ad0176025800f0c5e004c18b80030092021c01580150086013c02682ef089e04dc02e88b510ca1e740af83dd03361f5202ec0150086003c3178013062e000c02480870056013c22b8469089e18ac09b899507aa05844328973292e1dcc3418645239d013e3159538809b113c340864523a9004e007862f0092010c384801504da000c18b86270f960134370804f12d625cc4738013081e05fc942844f0d4603fa027c317009200540218627009d013618b80030092021c0218627002a1f2c068800f0026258c0f289530889004e18b80030092021c0218627002a1f2c068800f12a6189c03d8f4a801f01240218709002a000c043802b00120c5c00780610c4e1f2c04b804d0146004c545873703da25ac02e88ad1216429c4ca83d100ce051c3449245229202acad3858524fa428a033c6eb2141004e3e586270e120b041d2868f132a058c458894f12d6225c35b8731055e19540098926809b019c02640978f96189c0fd8a8a80cf005402180610f96003c02487090012012c001831702fe258c4bf81ed00ba3952026c015008601843e5862700921c240018317009a265445680f8809b003c00a804907460e9402690a880c3003c01e80430092002400183430ac6018403380970142265445a88650b490286007804900861c2400a808700060c5c1d183a5009a433423780a307aa1bda033c04300060054043802b009204dc13683170142029c0228067115a1c644ca8351074a02ec1d1804c817742cc90d902880cf00ac42e88df02be019c38f40a7881e04dc136882f107221744b588b3014d0286207804708ae379a030c003008601240078077132a22b41a18563002a021c004831700c101de00a804907460e9402690aa80c300f4384802b026e21744b581610e6e07b40fd83dd00ba47048558f5d0491003e02480430e1200540018087005604dc136800906860c5c2b18061001e07dc05091c50176092c0b090ab10ba495403b919d0822011c31c95532a3624dc275848b24da469a03bc003002a07dc043802b062e012409b816110be182402182f506a2486c8d990550232011414d80768177018418b80030092021c00a80430686158c3b680a1801e07dc09b923f032611bc252400f8e1200ac09b8f751ea211bc007923f0846028c0fa88df0f8e4f240504061802a010c3e583430ac6021c024804b00060c5c03080f30f961c247a7817f08d258f2030c01500861f2c1a1856300921c240438003062e018403d80a312fe3bfa051c46f02fd01ee3e580f280cb131c03240618686158c03083170006010c00a82c50f9601240fb80c90746258c3848087005604dc1368009067a0cb40f0896729660b3c03d80450c760a6cac789ad11120c2c49c80972c5901ee28980652099018600a80430686158c0248003010e) (q (ReplayFast.packedGroup 6 0x1fcc994878282634be43e94123915a48ac1a982991b46003414440a181ea01f4b3d40358246097c0508131027600d400f8391040a246209dc12312e20282091c0a100fa05ec0e54035803200d2050c0a102b615c403e933b02461a14b8784588247097c0e692bd0312071a050c0a1024504c62b8815b003a048c03e8abf0d0a1162091c13b0262048a09dc25f00fa05dc09d4131827e41a403e813f04be04c40bb80fc827f4bf46d3813f17562aac1ee8b5a827f30341ed8ab68247056c2b8868525fa302c0918be6827b01f409dc1cb01fa04c601c84f082474bd40d241218f322ec2084c761130d03b6076808e81eb00e4130934881e7088c70c81028183030407940b590760b6c35040a98f5239e40908d0680af07fc1db854c80574a846d482ac80173ef47db8fc5003a002c37580b4801700ac76b80571f1a002c4a98fc280af00ac76b813d0246389c7e286290d1e015c35c894f249a3f143478629027a250c4a9860d1f8602a455e93c1059e492202bc1231c4e3f14347802b1dae00f416095b91f6a3f0c094894324f20cc423380a912661834935934926de015c482818b25323f0407a810908f5048e0158ed7027a00f401684690276254c7e181231efe21ec98580011f8a1a3c16089051f6a3f0419882191eba3eec08581311f72099490d413b80563b5c09d813d89963f1209dc9531f8618949ef88e3255a544c7e2402b803a00ac05ad5b91f8500ae01588e3255a00747e284c5027602a47c68fb500a60b14a678fbb016a557a09dc02b11c64ab426684c51f1a04f409d89671efd04f601588e3255a13147c6806701533edc37584670c4a3dfc31d803901523b5c4a488e124761994a5a80010ef63efa046c0391ac20654106808c81533edc7bf863b09961bac23386250016341c7c686310d1e00044828fc101523ed43e582c1065502a6683863100023e3434781291efe09a47db840f058e4bec7d18fbb0e120de4441400b9f8a00f47db84cb08ce1bac31080a912ce3dfc09d81291286218ca2292790c1e18c40f693772a8600040ee89b507d6177c0f48fb50422002c3e58fc109c256ec20e85850b6d04ee71387390245027612c809c826353ec27688f711dd04be3848321158d049e328805f14f900ee01d81430715047e3ec87db03fd036643980d8822705dc07d4103a5b62b0207fc1770e3903f611d8cca81f7097c0c5932481f303e4236846b1d9503e68e284771d4503de0ff8d79244503d65288f5c80230cd43ee83e9002102b60dd81b90039027e056809e81c702b40714099815a0262074c0ad1e0d0366056887e81a727845b885191715016e02d8292819329dc90540ad9b6e032405680d301b206a463440ad81a602b4adc8dbf25ce03640d58d3281b3034c6b680330bc611acad480d081a7036466040c98192254c6df4095812a2de2064c0ad01a633042a48dc51ada36ec06480d319823254056898b11ca24c40748d4d01ea151c6d940f59ada32544c588df121602b42f085e30a5a54bc0988d1506be0bb41d1929d19f5034e05680f51b66150c07b8dbf192a35b401885e1019236ec0fc85b31262239420f80d31b6d03de07a8db31ada32542f0862501ee03246dd81f906ae54aa07bc543015903d664a8d6d1b5e4904472898b1b8903ce0618a1881d317840fe87cf0b69036697a80ac81a311ac21440ad9ada03a40688c951b8a372406c8c69005a189c07980f52562237c92c80ad0226367a07ac03d097e03da079c62703da085410c8cc11a9a0ca45008db681b3034464a803d01d237246e286270bc2036466080f31b6603d40f68211041208641c88d4d0f96258c68a8151004a106c0548d9f19f612fc160923081eb00f407a928511be496405680f79eba367a07ac4b3097e367c094875e81e700cc01e85e10a5636144858277096625ac6cf950901564b4c6a640d981a2036464a40e99b92371431380d1192a36ec6b684d50b6224c447292b1250a00b46608c6901b304a40bd40d19b9237146db86270bc635b401884d9256203444728dbf1242034c06c857b1a9a1dfc162806d1a661d4c66040d98bc6034c2bd857d0efe34cc184875318d206a466040d388da56e463440d18bc61dec235857b2b3e27ba064cc951b76135c6b640bb806218a4a9f40ad897e1232053c3b326b902860b88ccc813b07741f3821e812f16a4a3c4035806a3372048c2e32dd1022e59189d70a322d12043c07b019e0ca40c8407b863a0c7c00040799bba0bbc6f440778352022a03ac0ad1a4d01c628c850d13e501b619484d90f960952034c009069d012e00493aa8017513c38a816880073f247eb804b00d23f547e780031db200ac47192ad098a259c7c7400380063ed40058e2900d23f547eb8fcf0dd6119c2658fd10f0221ec00092790a6e0c5c300822a8007000c98540699f9e01d47eb8fcf001638a402593c3059e014ca818f8f00c2254c76c40618c52084a025c00b1c5256e40058e29007201847ea804b089e1154038404b9f023f5431d8087001638a493c8929009600047da877d05321eaa005c00b08d23f3a005c0691fae18a40368ed909b2261447488571f9e04643c4897500163e3c46389671f0201ec0228fd70c5201b476c84d9130a238491d88e91096237c915802d00f101b60168fd700da238491d807680f30a6c31d8deb2a96) (ReplayFast.packedGroup 6 0xc9c04d82f1059e014c7a3802f02aa46c43d9862301463a640b4829d02ae49941c68667232e231490d81128147013c67391b52362188c03287b3225e014c7a3802f1a0e49e416390f313864c240ab4053809e019404d8953007a014cb06930b04ea0bc430683f1080631e40ba852f0fd200740b185e71ace11ea029d30b02523a644a991b1009e5c548da807d00a63f7419890f329a646b2029c3470379013e032912f009e3d1c4a991b100a63f740bd81291d320a7497a87b3252e055a029c04f1e8e254c8d8803d00ca44bc0aa80a31d3249e449480690f6602e40ab8299209e4dbc02980f506ca0c14012825f0a5d02e65a6857102f9028e03287a8809f46cc8af82c500ca44bc02780a301723f7420b858b1b724bd48d887b30c3e43cc8da87090f961cc44b5924d02464f9482782b7214102e6032915f058a02e40aa81830196031474c95b9125246c48da87cb0bb206848d640c582aa01948978063034e1f8c509829d02e646c2051c065225e49cc93c8ad723620a7474c4065801248d48d98ce3261609c41398fdd236a3d1c00c860f01460ffc8af80cb00ca55440c191a12356175cad340a380124c2c7a380c52365026e0528f47013646cc05180c5858a0312051c09b19c646d40098e99246a3f7400791b10146413c14d800915ae0ca4062c3ff22bd028e04d800905d605e204dcaa7236a44bc05286e12366073c04d91a1126a03c417588eb02be253c66f88ad1432028c13d915f1fba1f2c20b80c481e302948d98f4705de0b0c850801d01c70bac046409b85d6026a062cd630f2a19d43d98b948137073c8d991b5225e02947a386e10e2a057c8508cdf05861a3c50c809b0d72253c45680a322be09ec0c88fdd1b7243ca051cddf06623f74879871906a20d4c67e904e813728640e791b5014a3d1c17784b301820314103809b22be377c1988fdd261243ca04dd1b3236a02947a382ef0796060c3e58fdd13ca105c33a404f864a0c8c8da92f51fb900a601483751b86005486191f51ffe47e44c7826b0136038c82f8735221a0c8402780a281c71c7c470923b11be48ac2078029053601149ee81090eba14fc41780f101c502661908098834b02a43cc880b23d606dc82d41a18ef61e645ca40ed803e00640764175815631e20b4ce99034e3f720b3c0070125059627a89690de9044e91591b1209e4f7474c40cb8446032a077c5d90e860fd43f3405b85c21ee402d4007873209c4009800680a303bc0288f4081ff41e415f8f1e800f029412f81752912006c1cc827319c618448b5839904e6183c0038181003220ac07f92911be601e207fc395073205d4175801b07fe09cc308831119c606cc3b28b5c800f0e6400340ef80a208c2003d3fb000d034696d8b44802318c400840cf846e12ac49a408f899a0aaa021c165292100de01b9242804f00e400995b90f32341c93c860d0c22009c02c82f10482020c12f8167047e0094047804301f603f49238771019e0b7c159831500d2101407f81fe819f01641788d070c1a56e40a996388087097c00980390372010a047c11326dd010e03a84951bed009e93c95b900261e6496d8039004e023c02a804101265b84021919f0595010e3cc91ff22ae51945ef968b03421abc119404184be00d46ef813c804f56e401380a120d6004c0dd4027a39200e413895b9240e00248ac802720d60a640d24027804e05540b49193066e033cadc920700b205ec7bc805301ea259c09b90d100a248048f48d9501dd009e01c80272466481a013c1ad01ea41ac90091c9000200cc0f491db0c7e00e4076804100b2122422780d10086237c8ac92550096009c21a8611045d06ee903818d0f3245640dbc29902ad06b601c9233240e004c8ac81a5053241ac07d936e834b06340d1c79902ad068603e82ef196d0486392877f0241051e2ec8146833f4b6c5c54159888605620cac19525f906761c3815683330ffc0cac25903be48d410f407b80f60c840014193832643a419480ce83270c740e44191863e06b20c6d4670d8602a20c4c467099620220c3c0090039060e162856a814b4c2c0048cdf014905fe0ef82b481c307a423d40a5a61600244a9803d05de039c6ad828501c22f040bf80a51286183400e817d0306097c0c2d2472c710606007801c82470c6c091417f8da21e3a0a0c031028102ce62f80b282fb04a49664011802234fa0b9c00f154905a61a3834900010506161814082cb062c3594163825224ca02bc8f306ce015a0b0c0bd0125057e93c801c818f03044f180c713a105663918b7c82af2ba45a3882d02be2be41758b4b05d227640ab8b4f02c22cc42f98aa128f206840ac4161968e20b40b08887154105860ab815f15f20bac25982e913b22d2c28b8ae901862d3c35781ed01ce3d9a0afcb4702be4ffc4ec415f968e099c95a85f5169505662de8b4282af59c45a34151872203b20a7d2db14e1051e9fd87e6828b208434c87ad0fc1050e0bd800280871894021413fa09e2ed48cb413b8c1a18541458768826f241c0b9412f9946041a08bd3bd2dba1bfa074d487122501c64868071182e143c4fb409f8642027a071c11701d1028e3848031081e0c844be813701461c7c37b812f0a4e237c0f98815033a22b40718994817b002493c930b017904c635688170e5a04ecaf786ef0fe204c209dc72d0fee)))) (q (q (ReplayFast.packedGroup 6 0x41c02c807d24f200e40f48149207a04bcb4989471006166c0cb80ea8067016403e807300662c8c29d8a68806701f4adc80a8805b00cc016805900fa00e40f4890f101a328a019c02d00b204b4adc807d05d252440f489290292328c121880d2d7a0692016d5b900fa02a402c8129025a56e403e82ef029204142f680cf239a47d2012c6eb186100368c79165005a45f40128629099600cc01d8f3d001a1b8404d894911c64ab495080e3212d00368b2917d099600cc01d8f3d0c5200940068abf014245b422c90471292237c92a82f709d601c493193e0801b45948be84cb006600ec79e8039005a113c23d805503d201141678061212e0b74494825f232201d4056800c807700940bd803a808b0094178403b801a24a48c84033a2fa459401691272d8e00cc84b89671d1e132c3148025208e3684022808f17ca3cf40d38142806718a48be84cb1d1e07644748857004a25d479e817b001a21ec8c8402da2fa0094004918f005a3cf40bd916509960034aef9190805b48d40168ce3232100b68c7917d09a64594006c00300665b1c747862b22fa1c940068327032601fc89387351e7a411c08c80470ce10036b638e8f250a23a4433862b22fa00946ac803b224e00b40d3800d026a04cc0ae8807096e07b412981151e7a039c0ba963501b100eeb638e8f22fa00ec8c7811900ee4612019c04d22ca000c8be83750e4a00cc8c28be7132e06ac663404d8026449a01dd18f22ca018c79e96c7013e0dcc874402d834e1062012d17d00fa4594012802d1d1e016409480bd1e7a449c266814f03d2116458e838925fa4a5c60f402da31e00948be9165099601f40a78063005a3cf402e801c805b45f4234802d25e623a442b86290996018c0888975212e259c823804d2c3900968b2917d022212cc012904700763a3cb638045231e231c6fe804d9b42449c91a8003008f06a48c2403b8252463c8b28f3d00620094823917d00fa07a48b6845925e6237c92a82f709d60412012c02500763a3c09484e4807700ec8c74025808e01640128e8e808f463c03e804d01ea3a3a012d165005a45f4234806308fe463c02f92f311d2215c012403b80c600ec0409257008d00ee8b2862922fa132c0ec88e910ae018c026847f00be0096a2481010122035406d84df004a04ac01d814b296a154a048d17d1e7a25d42c09096809b018c0488047a2fa4594747811122da011c463804d1b4202f4893404d9d1e45948be96c7005a4bcc4748857009a3cf42728975091e425a026d17d22ca132cb6381111d1e011c6fe88c7005a4bcc470890311ca256c06d80dd009a462c7ae917509da1472026c05d10f64c2c8939191062e0e240264091ae665b1c8be91651d1e00b497988e11206132c08884eb0a3901fe392832703260dcc893407999be49e2029c67b1b1d0106020805280db00a4948807880a70bbc049404385de059a014c0a505d60bbc370804b02e600a4029806d002200c403f84d9013602ec47192ad25420234841804314ae24a41638ddf218a41d482c8f948087004414885ff0122028cad7804301e9028e860908320460a644d5409b85de113c0514091852217fc34790c1210643143be89c480db00a400e4053805205cc8a291f502be361c41586ff003a24a40488c81036e417a014c17305d6012c004805319c64fe4009923504e600a475d405399c648d4025801109b200c400482eb0dc24fe41ff8a570a4a3e54862806d2125012e0b9804b089e58f422c80b900fa2472025c09b02e6089c61481a3044e3da40628173013630a47958f6500963d1c029829924f23bc47b3936f01ea032c76f852726fa3c543e583311e71032e6dc820f037e20046fb40c581363cac18b8327259e3b7a05cc173089e58f4051cabf08b1026e00481731eca012c7a3923527f6004c13982711dbe3da4709963d0c22006c062852706a20c4478a404b81363d840258f2b0efe028a025c0b91eca18bc7b0875300963b7c0d48e128173026c7b0877b0f0202e47b440c59e8e1c7c08488df1de222b439a87191e29026e04d8f608153113c48e84588137026c7b480a901733cac9738e13035252b476f40a98136028e7b481ab25ea3b7a04dc09b1e5606c470981ab1dbe066c07a8ef11e563d1c0f480371eaa3ce4229832519263c5419b93150241026e0cd809b1c2606a491a8ede8137058400493a101c1014e0298f6480473c9c2768f288043008c010842e80ff18a4312817323e901ce99380a880cb1974330815680a73cac14e8e12809f102420383bf05ba0e3c03f402fa0ba5b3c72182991d71004602780b9002243cc051807d0222013c032912f19ce46d4017904f06a61c6445a88af109222240398e992b7207a48d88299027d00be032912f002243cc18c80531e8e00bc0aa80a300fa026c07a8e992d6a05a406280cb035e05bc9b540cb8146014c03e80f52d6a3a640278ce7236a00440888065225e46c43d9829d0c46055c066816f2436465a062c0a300fa01948979273142a0a748d840118146013c198801105d205e2008c04f066249cc8d8805301460b1c0628fdd00223a6492796b502223d1c032912f209e011403988431a3e0894186873323560ecc09c84012141031601f81248147013c05180b99bbe3f72008c04f06620194897824f002246d2051c17300ca44bc0278ce7236a) (q (ReplayFast.packedGroup 6 0x59c45424037947200dc2e68a3c806f28e4b388a3f004e145c3b98a130cbe00dc1e583f100261a6c0984037804e145c51c9671147e1ab450986f312c2257432f84b300a6205c0668097146e1e8c2c687d1146a1cb4019c0130c2602d2016c03d00c500ae25980c10129009e96d802c804b09640ef85c503320074557807701da1582010c3db0019004e96d8012802b0ffc00f40138002004c227801f00820114580930b16ba4fec007923504e20ffc00c80251772197c00680150d5e00846804015801e158c00a8f751d96405c05f806b0fdd00965ae8271003609cc308801f07fe48d400793fb16020004009844f00820114069839f072e2eec5298bb306221abc0358c8907ba02c2010c1451775004e00f8013174e0104580866116ba0ffc0b9800d00023b2c162930b1c35004e5d380130089007e000801c802701bc580400180020092005c663003d00064948013001656e496d802700a600e413a861124f206340008d9106960084015817d17ce02a416287cb171d00860bb823f01b10006009800b2b72014c01c82750c22183493c818d0f3209040418177047e097c07d80011a9e1e2c38e8dff0ee20184054802103060b7c3398be6801756e4009803904ea49e4306861100160382015c03900ee00dc201802b013d002e029879902ae05dc11f825f24b603f46a7878b00b637846ff808f006601847988f7505323bda000c00b000201243bf900a804331f407e85511a4e1e2c0108539016d013604e933080230fd4b8485c707ea2e2412c80111b024d1403f8d9b01be48d402689cd087501fe1fa93e9268a171c4108259127a02cc110406580122eca023c0310d5e001a018d2db181900ae0468de0803f019404840118baa170c02385d90a921a24aae85cb0fba1efc030802b143201fc02580110b2200c426c801e8057172c3ee8a57005601f2023c74d0fb21f6c39f830f0b3e07aa003c007008d024600380d0811f001c0ac4027800e009a045c007033d022600380a28103001c0ea407f800e026a03ec007013101e6003809280eb001c0454071800e01f2036c00700e9019e003843e80bf001c0384059800e019a02ac0070d09014e003805e8087001c5414041800e2eda015c1730ea25254241401f8c524ae42124007803e05cc05e80a510561bfc3668043000e01040b984830055010e00e801f02e620ac37f86cd017a0294021823b048602ea021c173003e029441586ff0d9a02f4020801f00560294272817310561bfc36782eb017a097c0418059030901060768df28057010400480cf003e029413982710c1e006441592911be500a6787884d20dd008e012801c803f20ac00f80130046120c96d806c8047003c00fc01f014a00a425d8041017a00a496d807f05d620ac00f8023008602041c4837f029e2f1412f80cb00aa00740c580a50112020c25181170dfe19dc1a64023803a02f401492db003e029403c802b2ae2029c0488023182900ae0158041017a20ac37f86cf2c7100ae01492db008202f4175808f00fe20ac0528def02e6020400e86ff0da605b4b0f8bc506fe09f4015938a8087014c020401f817a33d467b80430032007ca5a818701da04dc9454043817a33dc00484ad0c1e095a020c01d0086010202cc0af00b1036612f878b24fd035635685ab09b90256030804a81230304048809481a71d0c40d81730f25008600d8020819f00940c0407b8e4a01ea066c5bf0329032e003815a818f00241b840c58a22111a002c745000a0ca4b63409f81da065c0a84057880a0b8c02b4035806a027a054c8c10c9632a2019c0a902062df405f80328093012400540bd82e6053205dc4e501d234da05cc6ad1e464be4379408d8a661542015c02b011902b60158174815300ac06340a7805627d204ac02b0129028e01580d2814300ac0bd409f80561c3a04dc02b104902660158440812700ac3a5408b8056022a048c02b0cd9023e015886c810300ac123407f80560db203ec02b0e9101de015848880eb00ac2a5407380561f52038c02b27c1019e015868680c700ac07240618056039a02fc02b05e10166015810e808b00ac4f5403b80562782019c02b13f100b64e4802b805a00ec05e800f09050096012802d0125009693c8025001200d2012c039195a0094201813c804b00dc0e08034800705cc7488e871d02132cb63800d0c4201640128e6118b600ac1ba8ce300ba48d47498e0b000617bc37b80990a4a02fc0a0402b9d223a1c74084cb004a3984737802b259e4fec00190591d2500ae7378e911d0e3a0426596c7001a0094730831700564bd462a8e9280573a447438e8109965b1c0068621004a000c2f7806910ee21ec46f88e31c16011492692ad0056393415b8e3f1b4200ca02cce8702e600343758e90804b36e40308173004a1c5c31896c7001a3a1c74886eb1d02120c26580472616358c8d18059023e10c43aa402582e65b1c745800d1d0e3a4437580031d261dec740805f090617bc26589c5004a0c9c02386331c7e39bc1ad86ba80c305cc748831706723a4c0048e6f001a1df402fc00d1d0e1bac0018e812d8e17bc2658ac70c02271202cc4e901e501560c58067014e14c2026c4e114d613a2023d2db1811011601684e280770074016c059017a00b2019c6eb031100b6adc81e725b6063c02c807d005a03b4b7c8033025a) (ReplayFast.packedGroup 5 0x197c3b980550022005c0a9801d00be59c4023802522a9005e01a8001000a1dcc02a80171932011a012c0011c8d002e3b9800a802b1704b6382c501f23242002c001003e0ffc0b98015246a0024671800500250076000802e8033009c3164015a5b60052007c001001d00566058019002a034a00cc001164600c4023801f001f00441ff800f0012004c1ec8c88802f004472382b080234b6c013801109ca259c00a80270022295c08580708023004402982e305c2005c05584df014200f44a180ad0056183c12c812702fd005e000801d00a60b3c000848f07fe338c39a92350012295c028801300f6005c19480ff058a3b5200bc003005243aa008c22702e60004008818704e10046016802500a60b841718001091e005c00c801b007e00cc01b84090816209c0088bb3052601a430a8797046900462b980530f62004401c806906061b5c21340398086004a01bc033007e006c00c8017005a014c17082e3091e00dc008803905160104139860f008a0d8404284af080e16740e240458026014c17185730192010e675819c808300fc00c806904de0d9c07b403997660a4c03486150c9e153c42284ae806f00043d8825f00ca1032019c02d004a10141ff84030036006402982e105c6123c019827300ae183c25787bb1bda0fda019c03f0036006400b83f307ca0cc41378033027603dc1b486d7038900ce1498599191d00b6055802c804b09640128ddf07e209cc138860f003244fc25785c50439009600080330cde123c97e8b4d0ae6295c012806d07120162019c25900a60b8c02e83ff081201941b192350166086a015c0ad13fe4c2a008c011029d009e02e801e804b00440a785d70fda00ac03c8025004e28e45118a790d8a138424288b711f6257caad8f03007100ae008814f28a2175c12c802b01ae014ca27810d0fd2049c0b5804d02a500ae00893c7029d00460088025a5b6010a008c0270a2e00ac9da805300662a1c2e38a81004a00dc35880270186145c51186f3018a25a453c885b023a01bc53480110fd100ce01280370d62009c06185170066046c51186f312c222740208a6107a60b32020cd8d054a0b22019c037004e00cc0228041276a29e2022d3b5150100ce25980250ee600dc35880270186145c01980531442197c3f491f50096019c8a440338966009401b80270a2e014c0198a2301720f4c1ec8a6100260c0c05a4033806e014c01380c30a2e00cc791899311f24fbc06a4033806e014c25983cb07b200ca012c025276a2a12020c8170d620592012c03700721ac401380c325b65c9400983d9059a227c4c88f23004a2a0201cc03925b603bc5434039951a))) (q (ReplayFast.packedGroup 3 0x1cc063836b05a9004e008803107fe001c0028a1901020082006c395073e003410040118002120a007d2db15ca00040028173090500360b8801880134b6c004400b889e001403940098012003422780050112002c02a80011d7100362278005001a01bc01d400d889e00145724009889e00145c640078012004a002c053000a001c01180010ee601541ff805d0029001e00f8007001a4b6c03a400d87fe002402e8ce3246a09c40098a570eca006c16f82e7009d001e002877300aa001c32f801707fe003400791f5058a0174025400f802e003cb38801100be01f40a987e905a64cc2007c047001e00c200bc007000a) (q (ReplayFast.packedGroup 2 0x4b3c308801928c20c4c0434005801a0ffc0088007062e0014004839f001e002c001808b0cc23b2c02e8e1b259e060c71b400d87fe001c18b8013028e004c008800507fe001c18b8031001a4b3c039801900060f3c5b4401380220014009967116e1004e00992db073e0044018800508120ffc003831727f6) (ReplayFast.packedGroup 1 0x3003e06d40004003800e007a000c001000a003420383ff000e0c5c02e8009073e002c00193fb04e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36740 : (runProg 6 (evenMask 217) (s36740,get4 s36740 0) p36740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h48 h82 h84 h86 h88 h96 h98 h104 h106 h108 h118
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3249 127),(R Z7157 u104 104),(R u1 Z3 1)⟩,⟨Z694,(R Z4898 u48 48),(R (R Z7848 u108 108) u118 118),Z694⟩,⟨(R u96 Z1645 96),(R Z5764 u48 48),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2515 49),Z6713,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z174,Z3463,Z7426,Z174⟩,⟨Z926,(R Z5047 u48 48),Z926,Z926⟩,⟨(R (R Z1868 u98 98) u108 108),Z6044,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2696 u84 84),(R Z6829 u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3689,Z7604,(R u79 Z334 79)⟩,⟨Z1260,(R (R Z5231 u48 48) u84 84),Z1260,Z1260⟩,⟨(R Z2025 u104 104),(R Z6332 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6938,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z518 15),Z3863,(R Z7717 u104 104),(R u15 Z518 15)⟩,⟨Z1404,(R (R Z5393 u48 48) u86 86),Z1404,Z1404⟩,⟨(R Z2267 u48 48),(R (R Z6563 u98 98) u118 118),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3091,Z7057,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 (R u96 Z3294 96) 127),Z7299,(R u65 Z25 65)⟩,⟨Z721,(R Z4932 u84 84),Z721,Z721⟩,⟨Z1735,(R Z5813 u48 48),Z1735,Z1735⟩,⟨(R u49 Z2542 49),Z6732,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3536,(R (R Z7446 u98 98) u104 104),(R u1 Z207 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5071 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1911,Z6092,Z1911,Z1911⟩,⟨(R Z2750 u118 118),(R Z6845 u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z380,Z3729,(R Z7633 u98 98),Z380⟩,⟨Z1298,(R Z5272 u84 84),Z1298,Z1298⟩,⟨(R Z2055 u48 48),Z6437,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u113 Z2958 113),Z6970,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z575,Z3886,(R (R Z7741 u98 98) u104 104),Z575⟩,⟨(R Z1444 u84 84),(R Z5499 u48 48),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2343,(R Z6604 u104 104),Z2343,Z2343⟩,⟨(R u63 Z3126 63),Z7081,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨Z88,Z3328,(R Z7343 u98 98),Z88⟩,⟨(R u79 Z746 79),Z4952,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z5864 u48 48),Z1808,Z1808⟩,⟨(R u113 Z2621 113),(R Z6769 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z262,Z3578,(R Z7471 u104 104),Z262⟩,⟨Z1085,(R Z5161 u48 48),Z1085,Z1085⟩,⟨Z1931,(R Z6143 u104 104),Z1931,Z1931⟩,⟨(R u63 Z2808 63),(R Z6875 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R (R Z7668 u104 104) u108 108),(R u65 Z434 65)⟩,⟨(R u82 Z1328 82),(R (R Z5303 u48 48) u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2135,(R Z6488 u118 118),Z2135,Z2135⟩,⟨(R u106 Z3001 106),Z6991,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z605,Z4685,(R (R Z7764 u98 98) u118 118),Z605⟩,⟨(R Z1494 u95 95),(R Z5613 u48 48),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u106 Z2379 106),(R Z6644 u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3182,Z7114,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z139,Z3415,(R Z7382 u104 104),Z139⟩,⟨(R u79 Z791 79),(R Z4998 u48 48),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1827,(R Z5991 u98 98),Z1827,Z1827⟩,⟨Z2666,Z6807,Z2666,Z2666⟩⟩,⟨⟨(R Z294 u86 86),Z3633,Z7580,(R Z294 u86 86)⟩,⟨(R u88 Z1161 88),(R (R Z5200 u84 84) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z6256 u98 98),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨Z2859,(R Z6896 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z484 u42 42),Z3827,(R (R Z7692 u98 98) u108 108),(R Z484 u42 42)⟩,⟨Z1375,(R Z5343 u86 86),Z1375,Z1375⟩,⟨Z2214,(R Z6528 u118 118),Z2214,Z2214⟩,⟨(R u127 Z3049 127),(R (R Z7017 u104 104) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4795 u48 48) u86 86),(R Z7802 u104 104),(R u79 Z656 79)⟩,⟨Z1525,Z5671,Z1525,Z1525⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6683 u108 108) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3225 u118 118),(R (R Z7132 u98 98) u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3254 127),(R Z7163 u108 108),(R u1 Z7 1)⟩,⟨Z706,Z4911,Z706,Z706⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5783 u48 48),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2522 49),Z6719,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨Z182,Z3500,(R Z7432 u118 118),Z182⟩,⟨Z941,Z5054,Z941,Z941⟩,⟨Z1886,Z6060,Z1886,Z1886⟩,⟨Z2700,Z6833,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3694,(R Z7614 u104 104),(R u79 Z343 79)⟩,⟨Z1268,(R Z5238 u84 84),Z1268,Z1268⟩,⟨Z2033,Z6348,Z2033,Z2033⟩,⟨(R u49 Z2921 49),(R Z6944 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3873,(R Z7726 u108 108),(R u79 Z543 79)⟩,⟨Z1414,(R (R Z5408 u48 48) u86 86),Z1414,Z1414⟩,⟨Z2316,(R Z6576 u104 104),Z2316,Z2316⟩,⟨Z3099,Z7067,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3298 127),(R Z7305 u118 118),(R u1 Z36 1)⟩,⟨(R u15 Z730 15),(R Z4936 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1770,(R Z5824 u48 48),Z1770,Z1770⟩,⟨(R u49 Z2547 49),Z6737,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3542,(R Z7450 u98 98),(R u65 Z226 65)⟩,⟨Z1031,Z5100,Z1031,Z1031⟩,⟨Z1918,Z6100,Z1918,Z1918⟩,⟨Z2762,(R Z6851 u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u88 Z391 88),Z3737,(R Z7641 u118 118),(R u88 Z391 88)⟩,⟨Z1307,(R Z5276 u84 84),Z1307,Z1307⟩,⟨Z2096,Z6452,Z2096,Z2096⟩,⟨Z2972,Z6974,Z2972,Z2972⟩⟩,⟨⟨Z580,(R Z4108 u48 48),(R Z7747 u98 98),Z580⟩,⟨Z1464,Z5549,Z1464,Z1464⟩,⟨Z2348,Z6620,Z2348,Z2348⟩,⟨(R u63 Z3140 63),Z7099,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3357,(R Z7351 u118 118),(R u1 Z100 1)⟩,⟨(R u79 Z751 79),Z4964,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1814,(R Z5871 u48 48),Z1814,Z1814⟩,⟨(R u113 Z2632 113),Z6780,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z269,Z3589,(R (R Z7481 u108 108) u118 118),Z269⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5179 u48 48),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z1935,(R Z6152 u108 108),Z1935,Z1935⟩,⟨(R u63 Z2826 63),Z6880,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,(R Z7673 u108 108),(R u65 Z446 65)⟩,⟨(R u82 Z1332 82),(R (R Z5309 u48 48) u84 84),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u106 Z2181 106),Z6504,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3006,(R Z6995 u98 98),Z3006,Z3006⟩⟩,⟨⟨(R Z614 u108 108),(R Z4747 u48 48),(R (R Z7768 u98 98) u118 118),(R Z614 u108 108)⟩,⟨(R Z1499 u95 95),(R Z5639 u48 48),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2385 106),(R Z6651 u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3194,(R Z7118 u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z155,Z3432,(R Z7395 u118 118),Z155⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5017 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1831,(R Z6003 u104 104),Z1831,Z1831⟩,⟨Z2671,Z6815,Z2671,Z2671⟩⟩,⟨⟨(R Z298 u86 86),Z3641,Z7585,(R Z298 u86 86)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5206 u84 84) u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z6276 u108 108),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨Z2870,Z6917,Z2870,Z2870⟩⟩,⟨⟨(R u106 Z489 106),Z3831,(R Z7696 u98 98),(R u106 Z489 106)⟩,⟨Z1387,(R Z5353 u86 86),Z1387,Z1387⟩,⟨(R Z2236 u108 108),(R Z6539 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),(R Z7021 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4809 u48 48),(R Z7817 u118 118),(R u79 Z660 79)⟩,⟨(R u96 Z1530 96),(R Z5698 u48 48),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6691,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3229 u118 118),(R Z7136 u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 Z3260 127),Z7167,(R u1 Z13 1)⟩,⟨Z712,Z4920,Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5787,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z6723,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3508,Z7436,(R Z191 u84 84)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5058 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1894,Z6068,Z1894,Z1894⟩,⟨(R u49 Z2713 49),(R Z6837 u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z353,Z3703,(R (R Z7625 u108 108) u118 118),Z353⟩,⟨(R Z1285 u81 81),(R Z5248 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2040,(R Z6412 u98 98),Z2040,Z2040⟩,⟨(R u113 Z2940 113),(R Z6961 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3877,Z7731,(R u79 Z551 79)⟩,⟨Z1423,(R Z5415 u86 86),Z1423,Z1423⟩,⟨Z2327,Z6588,Z2327,Z2327⟩,⟨Z3115,(R Z7072 u98 98),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,(R Z7327 u108 108),(R u1 Z42 1)⟩,⟨(R u15 Z735 15),(R Z4942 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,(R Z5834 u48 48),Z1787,Z1787⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6742,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3557,Z7458,(R u65 Z237 65)⟩,⟨Z1049,Z5136,Z1049,Z1049⟩,⟨Z1923,Z6124,Z1923,Z1923⟩,⟨Z2769,(R Z6858 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z406,Z3746,(R (R Z7647 u98 98) u108 108),Z406⟩,⟨(R u82 Z1319 82),(R Z5283 u84 84),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R Z2108 u42 42),Z6464,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2987,(R Z6980 u118 118),Z2987,Z2987⟩⟩,⟨⟨Z585,(R Z4311 u86 86),(R (R Z7751 u98 98) u104 104),Z585⟩,⟨Z1473,(R Z5562 u48 48),Z1473,Z1473⟩,⟨(R (R Z2369 u42 42) u48 48),Z6628,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u127 Z3154 127),(R Z7105 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R (R Z7357 u98 98) u108 108),(R u65 Z116 65)⟩,⟨(R u15 Z759 15),Z4973,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1819,Z5956,Z1819,Z1819⟩,⟨(R u113 Z2636 113),Z6784,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z273,Z3595,(R Z7488 u118 118),Z273⟩,⟨Z1148,Z5190,Z1148,Z1148⟩,⟨Z1939,(R Z6161 u118 118),Z1939,Z1939⟩,⟨(R u127 Z2840 127),Z6885,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3811,(R (R Z7680 u108 108) u118 118),(R u65 Z452 65)⟩,⟨Z1341,(R Z5317 u86 86),Z1341,Z1341⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6515 u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u106 Z3010 106),(R (R Z6999 u98 98) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z618,Z4766,(R Z7781 u104 104),Z618⟩,⟨Z1508,(R Z5649 u48 48),Z1508,Z1508⟩,⟨Z2389,Z6663,Z2389,Z2389⟩,⟨Z3198,(R Z7123 u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z161,Z3451,(R Z7413 u98 98),Z161⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5025 u48 48),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1835,Z6016,Z1835,Z1835⟩,⟨Z2679,(R Z6819 u98 98),Z2679,Z2679⟩⟩,⟨⟨(R u15 Z308 15),Z3647,(R Z7589 u98 98),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5212 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1989,(R Z6288 u118 118),Z1989,Z1989⟩,⟨(R Z2881 u24 24),(R Z6925 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 Z498 106),Z3847,Z7704,(R u106 Z498 106)⟩,⟨(R Z1392 u95 95),(R (R Z5378 u48 48) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2241,(R Z6547 u98 98),Z2241,Z2241⟩,⟨Z3068,(R Z7030 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z677,Z4865,(R (R Z7828 u104 104) u118 118),Z677⟩,⟨(R u96 Z1538 96),Z5705,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R Z2503 u108 108),Z6699,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3237 63),Z7148,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3269 63),Z7171,(R u65 Z20 65)⟩,⟨Z717,(R Z4925 u84 84),Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5803 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6727,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3524,(R Z7442 u118 118),(R u1 Z195 1)⟩,⟨Z979,(R Z5064 u84 84),Z979,Z979⟩,⟨Z1901,Z6080,Z1901,Z1901⟩,⟨(R u113 Z2739 113),(R (R Z6841 u98 98) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z3719,Z7629,Z366⟩,⟨Z1291,(R (R Z5254 u48 48) u84 84),Z1291,Z1291⟩,⟨Z2049,Z6428,Z2049,Z2049⟩,⟨(R u113 Z2952 113),(R Z6966 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z562,Z3881,(R (R Z7736 u98 98) u108 108),Z562⟩,⟨(R u96 Z1432 96),(R Z5469 u48 48),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2338,(R Z6596 u118 118),Z2338,Z2338⟩,⟨(R Z3121 u108 108),(R Z7077 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3323,(R Z7336 u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z741 15),(R (R Z4948 u48 48) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1797,(R Z5857 u48 48),Z1797,Z1797⟩,⟨(R u49 Z2597 49),(R Z6746 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z247,Z3563,Z7465,Z247⟩,⟨(R (R Z1072 u81 81) u86 86),Z5154,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1927,(R Z6131 u98 98),Z1927,Z1927⟩,⟨Z2776,(R Z6866 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z415 1),Z3767,(R Z7655 u108 108),(R u1 Z415 1)⟩,⟨(R u82 Z1323 82),(R Z5289 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u106 Z2115 106),(R Z6476 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2991 u42 42),(R Z6985 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z593,Z4617,(R (R Z7760 u98 98) u108 108),Z593⟩,⟨Z1481,(R Z5582 u48 48),Z1481,Z1481⟩,⟨(R (R Z2374 u42 42) u48 48),(R (R Z6636 u104 104) u108 108),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u127 Z3165 127),Z7109,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3395,(R Z7375 u118 118),(R u65 Z127 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4987 u48 48),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1823,Z5984,Z1823,Z1823⟩,⟨Z2654,Z6789,Z2654,Z2654⟩⟩,⟨⟨Z284,Z3604,(R Z7576 u118 118),Z284⟩,⟨(R Z1154 u24 24),(R (R Z5195 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1943,Z6168,Z1943,Z1943⟩,⟨(R u127 Z2849 127),Z6890,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z480,Z3817,(R Z7687 u118 118),Z480⟩,⟨Z1366,(R Z5328 u86 86),Z1366,Z1366⟩,⟨Z2191,Z6521,Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R Z7009 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4782 u84 84),Z7795,(R u79 Z645 79)⟩,⟨Z1518,Z5664,Z1518,Z1518⟩,⟨(R u106 Z2393 106),Z6672,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3209,Z7127,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z165,Z3456,(R Z7421 u118 118),Z165⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5032 u48 48),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1854,Z6027,Z1854,Z1854⟩,⟨Z2687,(R Z6824 u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u15 Z318 15),Z3677,(R Z7594 u98 98),(R u15 Z318 15)⟩,⟨Z1248,(R Z5220 u84 84),Z1248,Z1248⟩,⟨Z2015,(R Z6312 u98 98),Z2015,Z2015⟩,⟨(R Z2885 u24 24),Z6933,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u106 Z503 106),Z3859,Z7711,(R u106 Z503 106)⟩,⟨Z1397,(R (R Z5386 u48 48) u86 86),Z1397,Z1397⟩,⟨Z2262,(R Z6555 u98 98),Z2262,Z2262⟩,⟨Z3082,(R Z7036 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z689,Z4874,(R (R Z7832 u104 104) u118 118),Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5757 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z6707,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),(R (R Z7153 u104 104) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3250 127),Z7160,(R u1 Z4 1)⟩,⟨Z695,(R Z4899 u48 48),Z7850,Z695⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5765,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2516 49),Z6715,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨Z176,Z3465,(R Z7427 u104 104),Z176⟩,⟨Z937,(R Z5051 u48 48),Z937,Z937⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6052,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R Z2697 u84 84),Z6830,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z335 79),Z3690,(R Z7610 u118 118),(R u79 Z335 79)⟩,⟨Z1262,(R Z5232 u84 84),Z1262,Z1262⟩,⟨(R Z2027 u104 104),Z6336,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2914 49),(R Z6939 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3864,(R Z7723 u108 108),(R u15 Z519 15)⟩,⟨Z1408,(R Z5394 u86 86),Z1408,Z1408⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z6564 u98 98) u118 118),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3093,(R Z7058 u98 98),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3295 127),(R Z7300 u104 104),(R u65 Z28 65)⟩,⟨Z722,(R (R Z4933 u48 48) u84 84),Z722,Z722⟩,⟨(R Z1736 u42 42),Z5814,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2543 49),Z6733,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3538,(R Z7447 u98 98),(R u1 Z213 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5072 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1912,(R Z6095 u118 118),Z1912,Z1912⟩,⟨Z2756,(R (R Z6846 u98 98) u118 118),Z2756,Z2756⟩⟩,⟨⟨(R u88 Z382 88),Z3730,(R Z7636 u104 104),(R u88 Z382 88)⟩,⟨Z1300,(R (R Z5273 u48 48) u84 84),Z1300,Z1300⟩,⟨(R Z2056 u48 48),Z6440,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2961,Z6971,Z2961,Z2961⟩⟩,⟨⟨Z576,(R Z3987 u86 86),(R (R Z7743 u98 98) u108 108),Z576⟩,⟨Z1447,(R Z5504 u48 48),Z1447,Z1447⟩,⟨Z2344,(R Z6612 u108 108),Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z7095,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R Z7346 u104 104),(R u1 Z89 1)⟩,⟨(R u79 Z747 79),Z4956,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z5865 u48 48),Z1809,Z1809⟩,⟨(R u113 Z2622 113),(R Z6772 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z263,Z3579,(R (R Z7472 u104 104) u118 118),Z263⟩,⟨Z1086,Z5162,Z1086,Z1086⟩,⟨Z1932,(R Z6144 u104 104),Z1932,Z1932⟩,⟨(R u63 Z2811 63),(R (R Z6876 u108 108) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3794,(R Z7670 u104 104),(R u65 Z437 65)⟩,⟨(R u82 Z1329 82),(R Z5305 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u106 Z2168 106),Z6492,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3003 106),(R Z6992 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z608,(R Z4696 u48 48),(R Z7765 u98 98),Z608⟩,⟨(R Z1495 u95 95),Z5615,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2380 106),(R (R Z6645 u104 104) u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3183,Z7115,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z141,Z3417,(R Z7389 u108 108),Z141⟩,⟨(R u96 (R u79 Z792 79) 96),Z4999,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1828,(R Z5992 u98 98),Z1828,Z1828⟩,⟨Z2667,(R Z6808 u98 98),Z2667,Z2667⟩⟩,⟨⟨Z295,Z3635,(R Z7581 u104 104),Z295⟩,⟨(R u88 Z1162 88),(R (R Z5203 u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z6260,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2860,Z6898,Z2860,Z2860⟩⟩,⟨⟨(R Z485 u42 42),Z3828,(R Z7693 u98 98),(R Z485 u42 42)⟩,⟨Z1376,(R Z5344 u86 86),Z1376,Z1376⟩,⟨Z2229,Z6532,Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R Z7018 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4797 u86 86),(R (R Z7810 u108 108) u118 118),(R u79 Z657 79)⟩,⟨(R Z1526 u32 32),(R Z5676 u48 48),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6684 u108 108) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3226,(R Z7133 u98 98),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3255 127),(R Z7164 u108 108),(R u1 Z8 1)⟩,⟨Z708,(R Z4917 u48 48),Z708,Z708⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5784 u48 48),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2524 49),Z6720,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z185,Z3503,Z7433,Z185⟩,⟨Z961,Z5055,Z961,Z961⟩,⟨Z1887,(R Z6061 u98 98),Z1887,Z1887⟩,⟨(R u49 Z2701 49),(R Z6834 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3697,(R Z7615 u104 104),(R u79 Z344 79)⟩,⟨Z1274,(R Z5239 u84 84),Z1274,Z1274⟩,⟨Z2034,Z6404,Z2034,Z2034⟩,⟨(R u49 Z2927 49),Z6945,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3874,Z7727,(R u79 Z544 79)⟩,⟨(R Z1416 u32 32),(R (R Z5412 u48 48) u86 86),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2318,Z6580,Z2318,Z2318⟩,⟨Z3106,Z7069,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R u96 Z3299 96) 127),Z7321,(R u1 Z37 1)⟩,⟨(R u15 Z731 15),(R Z4937 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,(R Z5828 u48 48),Z1782,Z1782⟩,⟨(R u49 Z2549 49),(R Z6738 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3543,(R (R Z7451 u98 98) u118 118),(R u65 Z227 65)⟩,⟨Z1032,Z5105,Z1032,Z1032⟩,⟨Z1919,Z6108,Z1919,Z1919⟩,⟨Z2763,Z6853,Z2763,Z2763⟩⟩,⟨⟨(R u88 Z393 88),Z3739,Z7642,(R u88 Z393 88)⟩,⟨(R Z1310 u18 18),(R Z5277 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2104 u42 42),(R Z6455 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2976,(R Z6975 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z581,(R Z4121 u84 84),(R (R Z7748 u98 98) u104 104),Z581⟩,⟨Z1465,Z5550,Z1465,Z1465⟩,⟨Z2356,(R Z6623 u118 118),Z2356,Z2356⟩,⟨(R u127 Z3151 127),(R Z7100 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3359,Z7352,(R u1 Z101 1)⟩,⟨(R u79 Z753 79),Z4966,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1815,Z5872,Z1815,Z1815⟩,⟨(R u113 Z2633 113),Z6781,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z270,Z3591,(R Z7482 u108 108),Z270⟩,⟨(R Z1100 u24 24),(R Z5183 u48 48),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1936,Z6156,Z1936,Z1936⟩,⟨Z2829,(R Z6881 u118 118),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z447 65),Z3800,(R Z7676 u118 118),(R u65 Z447 65)⟩,⟨Z1333,(R Z5310 u84 84),Z1333,Z1333⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6505 u104 104),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u106 Z3007 106),(R (R Z6996 u98 98) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z615 u108 108),Z4749,(R (R Z7777 u104 104) u108 108),(R Z615 u108 108)⟩,⟨Z1500,(R Z5643 u48 48),Z1500,Z1500⟩,⟨(R u106 Z2386 106),(R Z6652 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3195,Z7119,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z158,Z3433,(R Z7397 u118 118),Z158⟩,⟨(R u49 (R u1 Z830 1) 49),Z5018,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1832,Z6008,Z1832,Z1832⟩,⟨Z2672,(R Z6816 u118 118),Z2672,Z2672⟩⟩,⟨⟨(R Z299 u86 86),Z3642,(R Z7586 u118 118),(R Z299 u86 86)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5207 u84 84) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z1977,Z6280,Z1977,Z1977⟩,⟨Z2871,Z6920,Z2871,Z2871⟩⟩,⟨⟨(R u106 Z492 106),Z3842,(R Z7698 u104 104),(R u106 Z492 106)⟩,⟨(R Z1388 u95 95),(R Z5354 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2237 u108 108),(R Z6540 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R Z7027 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,(R Z4822 u48 48),(R (R Z7824 u104 104) u108 108),Z669⟩,⟨Z1532,Z5700,Z1532,Z1532⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6692,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7143 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R Z3263 u95 95) 127),(R Z7168 u118 118),(R u1 Z14 1)⟩,⟨Z714,(R (R Z4921 u84 84) u86 86),Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5788,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6724 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3510,(R Z7437 u104 104),(R Z192 u84 84)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5059 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1896,Z6072,Z1896,Z1896⟩,⟨(R u49 Z2719 49),Z6838,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z354,Z3704,(R Z7626 u108 108),Z354⟩,⟨(R Z1286 u81 81),(R Z5249 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2042,Z6416,Z2042,Z2042⟩,⟨(R u113 Z2943 113),Z6962,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3878,(R Z7732 u118 118),(R u79 Z555 79)⟩,⟨Z1424,(R Z5416 u86 86),Z1424,Z1424⟩,⟨Z2328,Z6591,Z2328,Z2328⟩,⟨(R Z3118 u108 108),Z7074,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,(R Z7330 u118 118),(R u1 Z44 1)⟩,⟨(R u15 Z737 15),(R Z4943 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1788,Z5835,Z1788,Z1788⟩,⟨Z2594,(R Z6743 u108 108),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3559,(R Z7459 u118 118),(R u65 Z238 65)⟩,⟨Z1063,Z5148,Z1063,Z1063⟩,⟨Z1924,Z6125,Z1924,Z1924⟩,⟨Z2773,(R Z6861 u118 118),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z408 1),Z3756,(R Z7649 u98 98),(R u1 Z408 1)⟩,⟨Z1320,(R Z5284 u84 84),Z1320,Z1320⟩,⟨(R u106 Z2110 106),(R Z6467 u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2988 u42 42),Z6981,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z586,Z4385,(R (R (R Z7752 u98 98) u104 104) u118 118),Z586⟩,⟨Z1478,(R Z5573 u48 48),Z1478,Z1478⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6631 u104 104),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u127 Z3162 127),Z7106,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3376,(R Z7359 u98 98),(R u65 Z117 65)⟩,⟨(R u15 Z760 15),(R Z4975 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1820,Z5960,Z1820,Z1820⟩,⟨Z2647,Z6785,Z2647,Z2647⟩⟩,⟨⟨Z275,Z3596,Z7567,Z275⟩,⟨(R Z1150 u24 24),Z5192,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1940,(R Z6163 u118 118),Z1940,Z1940⟩,⟨(R u127 Z2841 127),Z6886,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,Z3813,(R Z7681 u108 108),Z455⟩,⟨Z1343,(R Z5318 u86 86),Z1343,Z1343⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6516 u108 108),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u106 Z3011 106),(R Z7000 u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4768 u84 84) u86 86),(R Z7788 u108 108),(R u15 Z621 15)⟩,⟨Z1509,Z5650,Z1509,Z1509⟩,⟨Z2390,Z6664,Z2390,Z2390⟩,⟨Z3199,Z7124,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z162,Z3452,Z7415,Z162⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z5026,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1836,Z6019,Z1836,Z1836⟩,⟨Z2681,Z6820,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z309 15),Z3661,(R (R Z7590 u98 98) u104 104),(R u15 Z309 15)⟩,⟨Z1235,(R Z5213 u84 84),Z1235,Z1235⟩,⟨Z1990,Z6292,Z1990,Z1990⟩,⟨(R Z2882 u24 24),(R Z6927 u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z499,Z3848,(R Z7705 u104 104),Z499⟩,⟨(R Z1393 u95 95),(R Z5379 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2250,(R Z6548 u98 98),Z2250,Z2250⟩,⟨Z3071,(R Z7032 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z682,Z4868,(R Z7829 u104 104),Z682⟩,⟨(R u96 Z1539 96),Z5707,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2504 u104 104),Z6700,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3238 63),Z7149,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3291 127),(R Z7172 u118 118),(R u65 Z21 65)⟩,⟨Z718,(R Z4927 u84 84),Z718,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5807 u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6728,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3525,Z7443,(R u1 Z200 1)⟩,⟨Z980,(R Z5065 u84 84),Z980,Z980⟩,⟨Z1905,(R Z6084 u108 108),Z1905,Z1905⟩,⟨(R u113 Z2743 113),(R Z6842 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3722,(R Z7630 u118 118),(R Z374 u24 24)⟩,⟨Z1292,(R Z5256 u84 84),Z1292,Z1292⟩,⟨(R Z2051 u48 48),(R Z6432 u108 108),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u113 Z2953 113),Z6967,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z565,Z3882,(R Z7738 u98 98),Z565⟩,⟨(R u96 Z1433 96),(R Z5477 u48 48),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2339,Z6599,Z2339,Z2339⟩,⟨(R Z3122 u108 108),Z7078,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3324,(R Z7338 u108 108),(R u65 Z66 65)⟩,⟨(R u79 Z742 79),(R Z4949 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,(R Z5858 u48 48),Z1798,Z1798⟩,⟨(R u49 Z2598 49),Z6747,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z249,Z3572,(R Z7466 u118 118),Z249⟩,⟨(R (R Z1074 u81 81) u86 86),Z5155,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1928,(R Z6132 u98 98),Z1928,Z1928⟩,⟨Z2777,(R (R Z6867 u104 104) u118 118),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z420 1),Z3771,(R Z7660 u104 104),(R u1 Z420 1)⟩,⟨Z1324,(R Z5290 u84 84),Z1324,Z1324⟩,⟨(R u106 Z2116 106),Z6480,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2994 106),(R Z6987 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z594,(R Z4636 u48 48),(R (R (R Z7761 u98 98) u108 108) u118 118),Z594⟩,⟨Z1482,(R Z5583 u48 48),Z1482,Z1482⟩,⟨(R u106 Z2375 106),(R Z6639 u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3166 127),Z7110,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3397,(R (R Z7378 u104 104) u108 108),(R u65 Z128 65)⟩,⟨(R u79 Z788 79),Z4988,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1824,Z5985,Z1824,Z1824⟩,⟨Z2656,Z6790,Z2656,Z2656⟩⟩,⟨⟨Z286,Z3613,Z7577,Z286⟩,⟨(R u88 Z1156 88),(R (R Z5196 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1944,Z6244,Z1944,Z1944⟩,⟨(R u127 Z2850 127),(R Z6891 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3820,(R Z7688 u98 98),(R Z481 u42 42)⟩,⟨Z1369,(R Z5330 u86 86),Z1369,Z1369⟩,⟨Z2192,Z6524,Z2192,Z2192⟩,⟨(R u63 Z3036 63),(R Z7011 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4783 u84 84),(R Z7796 u118 118),(R u79 Z646 79)⟩,⟨Z1519,Z5667,Z1519,Z1519⟩,⟨Z2394,(R Z6676 u108 108),Z2394,Z2394⟩,⟨Z3215,(R Z7129 u98 98),Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z166,Z3458,Z7422,Z166⟩,⟨Z917,Z5033,Z917,Z917⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6028,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2690,Z6826,Z2690,Z2690⟩⟩,⟨⟨(R u15 Z320 15),Z3680,(R (R Z7595 u98 98) u118 118),(R u15 Z320 15)⟩,⟨Z1256,(R Z5222 u84 84),Z1256,Z1256⟩,⟨Z2016,(R Z6323 u104 104),Z2016,Z2016⟩,⟨(R u88 Z2892 88),Z6934,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z504 106),Z3860,(R Z7714 u104 104),(R u106 Z504 106)⟩,⟨Z1398,(R Z5387 u86 86),Z1398,Z1398⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6556 u98 98),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3085,Z7053,Z3085,Z3085⟩⟩,⟨⟨Z690,(R Z4879 u48 48),(R Z7845 u108 108),Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5758,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),Z6708,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),(R Z7154 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3251 127),(R Z7161 u118 118),(R u1 Z5 1)⟩,⟨Z702,(R Z4904 u84 84),(R Z7851 u118 118),Z702⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5775 u48 48),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2518 49),Z6716,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z178,Z3467,(R Z7429 u108 108),Z178⟩,⟨Z939,(R Z5052 u48 48),Z939,Z939⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨(R Z2698 u84 84),Z6831,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3691,Z7611,(R u79 Z340 79)⟩,⟨Z1264,(R Z5234 u84 84),Z1264,Z1264⟩,⟨(R Z2028 u104 104),Z6340,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2917 49),(R Z6941 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3866,(R Z7724 u108 108),(R u15 Z531 15)⟩,⟨Z1409,(R Z5395 u86 86),Z1409,Z1409⟩,⟨Z2295,(R Z6567 u98 98),Z2295,Z2295⟩,⟨Z3094,(R Z7063 u108 108),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3296 127),(R Z7302 u108 108),(R (R u65 Z34 65) u81 81)⟩,⟨Z723,(R Z4934 u84 84),Z723,Z723⟩,⟨(R Z1737 u42 42),Z5815,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2544 49),Z6735,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3539,(R (R Z7448 u98 98) u108 108),(R u65 Z221 65)⟩,⟨Z1023,(R Z5078 u86 86),Z1023,Z1023⟩,⟨Z1913,(R Z6096 u118 118),Z1913,Z1913⟩,⟨Z2757,(R Z6847 u98 98),Z2757,Z2757⟩⟩,⟨⟨(R u88 Z385 88),Z3732,(R Z7638 u108 108),(R u88 Z385 88)⟩,⟨Z1301,(R Z5274 u84 84),Z1301,Z1301⟩,⟨Z2083,(R Z6444 u118 118),Z2083,Z2083⟩,⟨Z2965,(R Z6972 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z578,Z4009,(R Z7745 u98 98),Z578⟩,⟨Z1452,Z5506,Z1452,Z1452⟩,⟨Z2345,Z6616,Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z7096,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,(R Z7348 u108 108),(R u1 Z91 1)⟩,⟨(R u79 Z748 79),(R Z4962 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,(R Z5869 u48 48),Z1812,Z1812⟩,⟨(R u113 Z2623 113),(R Z6774 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z265,Z3581,(R Z7473 u104 104),Z265⟩,⟨Z1096,(R Z5168 u48 48),Z1096,Z1096⟩,⟨Z1933,Z6148,Z1933,Z1933⟩,⟨(R u63 Z2814 63),(R Z6877 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3795,(R (R Z7671 u104 104) u118 118),(R u65 Z440 65)⟩,⟨Z1330,(R (R Z5307 u48 48) u84 84),Z1330,Z1330⟩,⟨(R u106 Z2169 106),(R Z6495 u98 98),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3004,(R Z6993 u98 98),Z3004,Z3004⟩⟩,⟨⟨Z612,Z4731,(R (R Z7766 u98 98) u118 118),Z612⟩,⟨(R Z1496 u95 95),(R Z5621 u48 48),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2381 106),(R (R Z6647 u104 104) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3188,(R Z7116 u118 118),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z146,Z3418,(R (R Z7390 u108 108) u118 118),Z146⟩,⟨(R u79 Z793 79),Z5000,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1829,Z5996,Z1829,Z1829⟩,⟨Z2668,(R Z6811 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R Z296 u86 86),Z3637,(R Z7583 u108 108),(R Z296 u86 86)⟩,⟨Z1171,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1171,Z1171⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z6268 u104 104),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨Z2862,(R Z6899 u118 118),Z2862,Z2862⟩⟩,⟨⟨Z486,Z3829,(R Z7694 u98 98),Z486⟩,⟨Z1381,(R Z5349 u86 86),Z1381,Z1381⟩,⟨Z2230,(R Z6535 u98 98),Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R Z7019 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4798 u86 86),(R Z7811 u108 108),(R u79 Z658 79)⟩,⟨(R u96 Z1527 96),(R Z5683 u48 48),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6687 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3227 u118 118),(R Z7134 u98 98),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3257 127),(R (R Z7165 u108 108) u118 118),(R u1 Z9 1)⟩,⟨Z709,Z4918,Z709,Z709⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5785 u48 48),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2525 113),(R Z6721 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3505,(R Z7434 u98 98),(R Z188 u84 84)⟩,⟨(R (R Z964 u81 81) u84 84),Z5056,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1892,(R Z6063 u98 98),Z1892,Z1892⟩,⟨(R u49 Z2706 49),Z6835,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3699,(R (R Z7616 u104 104) u118 118),(R u79 Z346 79)⟩,⟨(R Z1282 u81 81),(R (R Z5243 u48 48) u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2036,Z6408,Z2036,Z2036⟩,⟨(R u49 Z2930 49),Z6959,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3875,Z7729,(R u79 Z545 79)⟩,⟨(R Z1420 u32 32),(R (R Z5413 u48 48) u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2319,(R Z6583 u108 108),Z2319,Z2319⟩,⟨Z3108,Z7070,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R u96 Z3300 96) 127),(R Z7322 u98 98),(R u1 Z39 1)⟩,⟨(R u15 Z732 15),(R Z4938 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1785,(R Z5832 u48 48),Z1785,Z1785⟩,⟨(R u113 Z2569 113),Z6740,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3553,(R Z7452 u98 98),(R u65 Z232 65)⟩,⟨Z1046,Z5125,Z1046,Z1046⟩,⟨Z1920,Z6112,Z1920,Z1920⟩,⟨Z2767,(R Z6854 u118 118),Z2767,Z2767⟩⟩,⟨⟨(R u88 Z396 88),Z3741,(R Z7644 u98 98),(R u88 Z396 88)⟩,⟨(R u82 Z1316 82),(R (R Z5281 u48 48) u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2105 u42 42),(R Z6456 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2978,(R Z6977 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z583,(R (R Z4191 u84 84) u86 86),(R (R (R Z7749 u98 98) u104 104) u108 108),Z583⟩,⟨Z1470,(R Z5555 u48 48),Z1470,Z1470⟩,⟨Z2358,(R Z6624 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R Z7102 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,(R Z7354 u98 98),(R u1 Z104 1)⟩,⟨(R u79 Z755 79),Z4967,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z5878,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6782,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z271,Z3593,(R Z7486 u118 118),Z271⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5187 u48 48),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z1937,Z6159,Z1937,Z1937⟩,⟨(R u127 Z2834 127),Z6882,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3803,(R Z7678 u108 108),(R u65 Z449 65)⟩,⟨(R u82 Z1334 82),(R Z5311 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6507 u104 104),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u106 Z3008 106),(R Z6997 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4751 u84 84),(R Z7779 u104 104),(R Z616 u108 108)⟩,⟨Z1506,(R Z5647 u48 48),Z1506,Z1506⟩,⟨(R u106 Z2387 106),(R Z6656 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3196,Z7120,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z159,Z3434,Z7411,Z159⟩,⟨(R u49 (R u1 Z831 1) 49),Z5019,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1833,(R Z6011 u108 108),Z1833,Z1833⟩,⟨Z2673,Z6817,Z2673,Z2673⟩⟩,⟨⟨Z300,Z3644,Z7587,Z300⟩,⟨(R u88 Z1218 88),(R Z5208 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1978,Z6284,Z1978,Z1978⟩,⟨Z2873,Z6921,Z2873,Z2873⟩⟩,⟨⟨(R u106 Z495 106),Z3843,Z7702,(R u106 Z495 106)⟩,⟨(R Z1389 u95 95),(R Z5373 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2238 u108 108),(R (R Z6543 u98 98) u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),(R Z7028 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,Z4859,(R (R (R Z7825 u104 104) u108 108) u118 118),Z671⟩,⟨Z1533,(R Z5703 u48 48),Z1533,Z1533⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6695 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),Z7144,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3265 63),Z7169,(R u1 Z18 1)⟩,⟨Z715,(R Z4923 u84 84),Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5792 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6725,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3517,(R Z7439 u108 108),(R Z193 u84 84)⟩,⟨(R Z969 u81 81),(R Z5061 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1899,(R Z6075 u104 104),Z1899,Z1899⟩,⟨Z2724,(R Z6839 u98 98),Z2724,Z2724⟩⟩,⟨⟨Z360,Z3716,Z7627,Z360⟩,⟨(R Z1287 u81 81),(R Z5250 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2043,(R Z6423 u104 104),Z2043,Z2043⟩,⟨(R u113 Z2946 113),(R Z6964 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3879,(R Z7733 u98 98),(R u79 Z556 79)⟩,⟨(R u96 Z1426 96),(R Z5417 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,⟨Z3119,(R Z7075 u104 104),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3320,Z7331,(R u65 Z62 65)⟩,⟨(R u15 Z738 15),(R Z4944 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1789,(R Z5853 u48 48),Z1789,Z1789⟩,⟨(R u49 Z2595 49),Z6744,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3560,(R Z7461 u104 104),(R u65 Z239 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5149,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1925,Z6127,Z1925,Z1925⟩,⟨Z2774,Z6862,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z411 1),Z3763,(R (R Z7650 u98 98) u118 118),(R u1 Z411 1)⟩,⟨Z1321,(R Z5287 u84 84),Z1321,Z1321⟩,⟨(R u106 Z2112 106),(R Z6468 u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2989 u42 42),(R Z6982 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z588,(R Z4605 u48 48),(R (R Z7753 u98 98) u104 104),Z588⟩,⟨Z1479,(R Z5577 u48 48),Z1479,Z1479⟩,⟨(R Z2372 u48 48),(R Z6632 u104 104),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3163 127),Z7107,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3378,(R (R Z7360 u98 98) u118 118),(R u65 Z118 65)⟩,⟨(R u79 Z785 79),Z4976,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1821,Z5968,Z1821,Z1821⟩,⟨Z2652,(R Z6786 u104 104),Z2652,Z2652⟩⟩,⟨⟨Z277,Z3598,(R Z7568 u98 98),Z277⟩,⟨(R Z1151 u24 24),(R (R Z5193 u84 84) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1941,(R Z6164 u118 118),Z1941,Z1941⟩,⟨(R u127 Z2846 127),Z6888,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,Z3814,(R Z7685 u118 118),Z459⟩,⟨Z1362,(R Z5319 u86 86),Z1362,Z1362⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6519,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3013,(R Z7002 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z622 15),(R Z4775 u84 84),(R (R Z7789 u108 108) u118 118),(R u15 Z622 15)⟩,⟨Z1510,Z5652,Z1510,Z1510⟩,⟨(R u106 Z2391 106),(R Z6667 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3200,Z7125,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z163,Z3454,(R Z7416 u104 104),Z163⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z5028,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1837,Z6020,Z1837,Z1837⟩,⟨Z2684,Z6821,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z315 15),Z3663,(R (R Z7592 u98 98) u108 108),(R u15 Z315 15)⟩,⟨Z1236,(R Z5214 u84 84),Z1236,Z1236⟩,⟨Z2001,Z6304,Z2001,Z2001⟩,⟨(R Z2883 u24 24),Z6929,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u106 Z500 106),Z3854,Z7709,(R u106 Z500 106)⟩,⟨Z1394,(R Z5380 u86 86),Z1394,Z1394⟩,⟨Z2251,(R (R Z6551 u98 98) u108 108),Z2251,Z2251⟩,⟨Z3073,(R Z7034 u118 118),Z3073,Z3073⟩⟩,⟨⟨Z683,(R Z4872 u48 48),(R (R Z7830 u104 104) u118 118),Z683⟩,⟨(R u96 Z1542 96),Z5753,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6703 u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3239 63),(R Z7150 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3292 127),Z7295,(R u65 Z23 65)⟩,⟨Z719,(R Z4928 u84 84),Z719,Z719⟩,⟨(R Z1733 u42 42),(R Z5811 u48 48),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6729 u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3528,(R Z7444 u98 98),(R u1 Z201 1)⟩,⟨Z990,(R (R Z5069 u48 48) u84 84),Z990,Z990⟩,⟨Z1906,Z6088,Z1906,Z1906⟩,⟨(R u113 Z2744 113),(R (R Z6843 u98 98) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3725,Z7631,(R Z376 u24 24)⟩,⟨Z1294,(R Z5268 u84 84),Z1294,Z1294⟩,⟨(R Z2052 u48 48),Z6435,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u113 Z2955 113),Z6968,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z567,Z3883,(R (R Z7739 u98 98) u118 118),Z567⟩,⟨Z1436,Z5479,Z1436,Z1436⟩,⟨Z2341,Z6600,Z2341,Z2341⟩,⟨(R Z3123 u108 108),Z7079,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3325,Z7340,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z743 79),(R Z4950 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,(R Z5859 u48 48),Z1799,Z1799⟩,⟨(R u49 Z2607 49),Z6767,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z255,Z3575,Z7467,Z255⟩,⟨(R Z1075 u81 81),Z5156,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1929,Z6136,Z1929,Z1929⟩,⟨Z2778,(R Z6868 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z423 1),Z3773,(R Z7662 u108 108),(R u1 Z423 1)⟩,⟨(R u82 Z1325 82),(R Z5291 u84 84),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u106 Z2119 106),Z6484,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2995,Z6989,Z2995,Z2995⟩⟩,⟨⟨Z599,Z4637,(R (R Z7762 u98 98) u108 108),Z599⟩,⟨Z1490,Z5596,Z1490,Z1490⟩,⟨Z2376,(R Z6640 u104 104),Z2376,Z2376⟩,⟨Z3175,(R Z7111 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,(R Z7380 u104 104),(R u65 Z129 65)⟩,⟨(R u79 Z789 79),Z4989,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1825,Z5987,Z1825,Z1825⟩,⟨Z2664,(R Z6791 u118 118),Z2664,Z2664⟩⟩,⟨⟨Z288,Z3620,(R Z7578 u98 98),Z288⟩,⟨(R u88 Z1158 88),(R (R Z5198 u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1948,Z6248,Z1948,Z1948⟩,⟨(R u127 Z2852 127),Z6893,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z482 u42 42),Z3823,(R Z7689 u98 98),(R Z482 u42 42)⟩,⟨Z1370,(R (R Z5336 u48 48) u86 86),Z1370,Z1370⟩,⟨Z2197,(R Z6525 u118 118),Z2197,Z2197⟩,⟨(R u63 Z3037 63),(R Z7014 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4789 u86 86),(R Z7800 u104 104),(R u79 Z647 79)⟩,⟨Z1520,(R Z5668 u48 48),Z1520,Z1520⟩,⟨Z2398,(R Z6679 u108 108),Z2398,Z2398⟩,⟨Z3222,(R (R Z7130 u98 98) u104 104),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z167,Z3460,Z7423,Z167⟩,⟨Z922,(R Z5043 u48 48),Z922,Z922⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6032,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2694,(R Z6827 u118 118),Z2694,Z2694⟩⟩,⟨⟨(R u79 Z328 79),Z3682,(R Z7596 u98 98),(R u79 Z328 79)⟩,⟨Z1257,(R Z5225 u84 84),Z1257,Z1257⟩,⟨Z2019,(R Z6324 u104 104),Z2019,Z2019⟩,⟨(R u88 Z2903 88),Z6935,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u106 Z505 106),Z3861,(R Z7715 u104 104),(R u106 Z505 106)⟩,⟨Z1402,(R Z5388 u86 86),Z1402,Z1402⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6559 u98 98),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3086,Z7055,Z3086,Z3086⟩⟩,⟨⟨Z691,(R Z4890 u48 48),(R (R Z7846 u108 108) u118 118),Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5759,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2512 49),(R Z6711 u118 118),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3247 63),(R Z7155 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3253 127),Z7162,(R u1 Z6 1)⟩,⟨Z705,Z4909,(R Z7852 u118 118),Z705⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5779 u48 48),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2519 49),Z6718,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨Z180,Z3498,Z7431,Z180⟩,⟨Z940,(R Z5053 u48 48),Z940,Z940⟩,⟨Z1873,Z6059,Z1873,Z1873⟩,⟨(R Z2699 u84 84),(R Z6832 u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3692,(R (R Z7613 u104 104) u108 108),(R u79 Z341 79)⟩,⟨Z1267,(R Z5237 u84 84),Z1267,Z1267⟩,⟨Z2031,(R Z6344 u118 118),Z2031,Z2031⟩,⟨(R u49 Z2920 49),Z6943,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3868,(R (R Z7725 u108 108) u118 118),(R u79 Z539 79)⟩,⟨Z1410,(R (R Z5404 u48 48) u86 86),Z1410,Z1410⟩,⟨Z2300,(R Z6568 u98 98),Z2300,Z2300⟩,⟨Z3096,(R Z7066 u118 118),Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z35,(R u127 (R u96 Z3297 96) 127),Z7304,Z35⟩,⟨(R u15 Z728 15),(R Z4935 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨(R u49 Z2546 49),Z6736,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3540,(R Z7449 u98 98),(R u65 Z225 65)⟩,⟨Z1025,(R (R Z5084 u48 48) u86 86),Z1025,Z1025⟩,⟨Z1917,Z6099,Z1917,Z1917⟩,⟨Z2761,(R Z6849 u104 104),Z2761,Z2761⟩⟩,⟨⟨Z390,Z3735,Z7640,Z390⟩,⟨Z1304,(R Z5275 u84 84),Z1304,Z1304⟩,⟨Z2095,Z6448,Z2095,Z2095⟩,⟨Z2966,Z6973,Z2966,Z2966⟩⟩,⟨⟨Z579,(R Z4060 u86 86),(R (R Z7746 u98 98) u118 118),Z579⟩,⟨Z1454,(R Z5547 u48 48),Z1454,Z1454⟩,⟨Z2347,Z6619,Z2347,Z2347⟩,⟨(R u63 Z3139 63),(R Z7097 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,Z7350,(R u1 Z92 1)⟩,⟨(R u79 Z750 79),Z4963,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1813,(R Z5870 u48 48),Z1813,Z1813⟩,⟨(R u113 Z2624 113),(R Z6777 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z267,Z3587,(R Z7480 u108 108),Z267⟩,⟨(R (R Z1098 u18 18) u24 24),Z5169,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1934,(R Z6151 u108 108),Z1934,Z1934⟩,⟨(R u63 Z2815 63),(R Z6879 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3797,(R Z7672 u104 104),(R u65 Z441 65)⟩,⟨(R u82 Z1331 82),(R (R Z5308 u48 48) u84 84),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u106 Z2172 106),(R Z6496 u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3005 106),(R (R Z6994 u98 98) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4735 u86 86),(R Z7767 u98 98),(R Z613 u108 108)⟩,⟨(R Z1497 u95 95),(R Z5628 u48 48),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2384,(R (R Z6648 u104 104) u118 118),Z2384,Z2384⟩,⟨Z3190,Z7117,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z150,Z3420,(R Z7391 u108 108),Z150⟩,⟨(R u96 (R u79 Z794 79) 96),Z5012,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1830,Z5999,Z1830,Z1830⟩,⟨Z2670,(R Z6813 u108 108),Z2670,Z2670⟩⟩,⟨⟨(R Z297 u86 86),Z3639,Z7584,(R Z297 u86 86)⟩,⟨(R Z1181 u95 95),(R (R Z5205 u84 84) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6272,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2865,Z6900,Z2865,Z2865⟩⟩,⟨⟨Z488,Z3830,(R (R Z7695 u98 98) u118 118),Z488⟩,⟨Z1382,(R Z5350 u86 86),Z1382,Z1382⟩,⟨Z2235,(R Z6536 u98 98),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R (R Z7020 u104 104) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4804,Z7816,(R u79 Z659 79)⟩,⟨(R u96 Z1529 96),(R Z5694 u48 48),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6688 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3228 u118 118),(R (R Z7135 u98 98) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3258 127),(R Z7166 u108 108),(R u1 Z12 1)⟩,⟨Z711,Z4919,Z711,Z711⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5786,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),Z6722,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3506,Z7435,(R Z190 u84 84)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5057 u84 84) u86 86),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1893,(R Z6064 u98 98),Z1893,Z1893⟩,⟨(R u49 Z2707 49),Z6836,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z349,Z3701,(R Z7617 u104 104),Z349⟩,⟨(R Z1283 u81 81),(R Z5245 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2037,(R Z6411 u98 98),Z2037,Z2037⟩,⟨(R u49 Z2932 49),Z6960,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3876,(R Z7730 u118 118),(R u79 Z550 79)⟩,⟨(R u96 Z1421 96),(R (R Z5414 u48 48) u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2326,(R Z6584 u108 108),Z2326,Z2326⟩,⟨Z3112,Z7071,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,(R Z7325 u104 104),(R u1 Z40 1)⟩,⟨(R u15 Z734 15),(R Z4939 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1786,(R Z5833 u48 48),Z1786,Z1786⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6741 u104 104),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3555,Z7453,(R u65 Z233 65)⟩,⟨Z1048,Z5128,Z1048,Z1048⟩,⟨Z1922,Z6120,Z1922,Z1922⟩,⟨Z2768,(R Z6856 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R Z401 u104 104),Z3745,(R (R Z7645 u98 98) u104 104),(R Z401 u104 104)⟩,⟨Z1318,(R Z5282 u84 84),Z1318,Z1318⟩,⟨(R Z2107 u42 42),Z6460,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2986 u42 42),Z6979,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z584,(R Z4309 u86 86),(R (R Z7750 u98 98) u104 104),Z584⟩,⟨Z1471,Z5560,Z1471,Z1471⟩,⟨Z2368,Z6627,Z2368,Z2368⟩,⟨(R u127 Z3153 127),Z7104,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,(R (R Z7355 u98 98) u104 104),(R u65 Z115 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4969,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1818,Z5942,Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R Z6783 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z272,Z3594,Z7487,Z272⟩,⟨Z1129,(R Z5188 u48 48),Z1129,Z1129⟩,⟨Z1938,Z6160,Z1938,Z1938⟩,⟨(R u127 Z2837 127),(R Z6883 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3810,(R Z7679 u108 108),(R u65 Z450 65)⟩,⟨Z1337,(R Z5312 u84 84),Z1337,Z1337⟩,⟨(R (R u106 Z2185 106) u108 108),Z6512,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3009,(R Z6998 u98 98),Z3009,Z3009⟩⟩,⟨⟨(R Z617 u108 108),Z4758,(R (R Z7780 u104 104) u118 118),(R Z617 u108 108)⟩,⟨Z1507,(R Z5648 u48 48),Z1507,Z1507⟩,⟨Z2388,Z6660,Z2388,Z2388⟩,⟨Z3197,(R Z7121 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z160,Z3437,Z7412,Z160⟩,⟨(R u82 Z910 82),Z5020,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1834,(R Z6012 u108 108),Z1834,Z1834⟩,⟨Z2678,Z6818,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z305 15),Z3645,(R Z7588 u98 98),(R u15 Z305 15)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5210 u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z1983,(R Z6287 u118 118),Z1983,Z1983⟩,⟨Z2880,(R Z6922 u98 98),Z2880,Z2880⟩⟩,⟨⟨Z497,Z3845,(R Z7703 u118 118),Z497⟩,⟨(R Z1390 u95 95),(R Z5374 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2240 u108 108),(R (R Z6544 u98 98) u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7029 u108 108) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z676,(R Z4864 u48 48),(R (R Z7826 u104 104) u108 108),Z676⟩,⟨Z1536,(R Z5704 u48 48),Z1536,Z1536⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6696 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3235 63),(R Z7145 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3266 63),(R Z7170 u118 118),(R u65 Z19 65)⟩,⟨Z716,(R Z4924 u84 84),Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5793,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6726 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z194,Z3521,Z7441,Z194⟩,⟨Z978,(R Z5063 u84 84),Z978,Z978⟩,⟨Z1900,(R Z6076 u104 104),Z1900,Z1900⟩,⟨(R u113 Z2738 113),(R Z6840 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z364,Z3718,(R Z7628 u118 118),Z364⟩,⟨Z1288,(R Z5253 u84 84),Z1288,Z1288⟩,⟨Z2046,(R Z6424 u104 104),Z2046,Z2046⟩,⟨(R u113 Z2947 113),Z6965,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3880,(R (R Z7734 u98 98) u104 104),(R u79 Z557 79)⟩,⟨(R u96 Z1427 96),Z5464,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2330,(R Z6595 u118 118),Z2330,Z2330⟩,⟨(R Z3120 u108 108),Z7076,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,(R Z7333 u98 98),(R u65 Z63 65)⟩,⟨(R u15 Z739 15),(R Z4947 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1796,Z5855,Z1796,Z1796⟩,⟨(R u49 Z2596 49),Z6745,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z244,Z3561,(R Z7463 u108 108),Z244⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5153 u48 48),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1926,Z6128,Z1926,Z1926⟩,⟨Z2775,(R (R Z6864 u104 104) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z414 1),Z3765,(R Z7651 u98 98),(R u1 Z414 1)⟩,⟨(R u82 Z1322 82),(R (R Z5288 u48 48) u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u106 Z2113 106),Z6472,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2990 u42 42),Z6983,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z590,Z4613,(R (R Z7757 u98 98) u118 118),Z590⟩,⟨Z1480,(R Z5581 u48 48),Z1480,Z1480⟩,⟨(R Z2373 u42 42),(R (R Z6635 u104 104) u108 108),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3164 127),(R Z7108 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3380,(R Z7361 u98 98),(R u65 Z126 65)⟩,⟨(R u79 Z786 79),Z4981,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,Z5980,Z1822,Z1822⟩,⟨Z2653,(R Z6788 u108 108),Z2653,Z2653⟩⟩,⟨⟨Z282,Z3601,(R Z7573 u108 108),Z282⟩,⟨(R Z1153 u24 24),(R (R Z5194 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1942,Z6167,Z1942,Z1942⟩,⟨(R u127 Z2847 127),Z6889,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z471,Z3816,Z7686,Z471⟩,⟨Z1364,(R Z5324 u86 86),Z1364,Z1364⟩,⟨Z2189,Z6520,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z7006,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4780 u48 48) u84 84),(R Z7794 u118 118),(R u15 Z634 15)⟩,⟨Z1517,Z5663,Z1517,Z1517⟩,⟨(R u106 Z2392 106),(R Z6668 u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3201,(R Z7126 u118 118),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z164,Z3455,Z7420,Z164⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5030,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1838,(R Z6023 u118 118),Z1838,Z1838⟩,⟨Z2685,(R Z6822 u104 104),Z2685,Z2685⟩⟩,⟨⟨(R u15 Z317 15),Z3665,(R Z7593 u98 98),(R u15 Z317 15)⟩,⟨Z1242,(R (R Z5218 u48 48) u84 84),Z1242,Z1242⟩,⟨Z2002,Z6308,Z2002,Z2002⟩,⟨(R Z2884 u24 24),(R Z6930 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u106 Z501 106),Z3858,(R Z7710 u118 118),(R u106 Z501 106)⟩,⟨Z1396,(R Z5381 u86 86),Z1396,Z1396⟩,⟨Z2252,(R (R Z6552 u98 98) u108 108),Z2252,Z2252⟩,⟨Z3080,Z7035,Z3080,Z3080⟩⟩,⟨⟨Z688,Z4873,(R Z7831 u104 104),Z688⟩,⟨(R Z1551 u86 86),Z5755,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2509 49),(R Z6704 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),Z7151,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3293 127),Z7296,(R u65 Z24 65)⟩,⟨Z720,(R Z4929 u84 84),Z720,Z720⟩,⟨(R Z1734 u42 42),(R Z5812 u48 48),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2541,Z6730,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z206 1),Z3531,(R Z7445 u98 98),(R u1 Z206 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5070 u84 84),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1907,Z6091,Z1907,Z1907⟩,⟨(R u113 Z2745 113),(R Z6844 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3726,(R Z7632 u118 118),(R Z379 u24 24)⟩,⟨Z1295,(R Z5269 u84 84),Z1295,Z1295⟩,⟨Z2053,Z6436,Z2053,Z2053⟩,⟨(R u113 Z2956 113),(R Z6969 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z569,Z3885,(R Z7740 u98 98),Z569⟩,⟨(R u96 Z1439 96),(R Z5484 u48 48),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2342,(R Z6603 u104 104),Z2342,Z2342⟩,⟨Z3124,(R Z7080 u118 118),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3327,(R Z7341 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z744 79),(R Z4951 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,(R Z5863 u48 48),Z1800,Z1800⟩,⟨(R u49 Z2610 49),Z6768,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z261,Z3577,(R (R Z7469 u104 104) u108 108),Z261⟩,⟨Z1084,Z5157,Z1084,Z1084⟩,⟨Z1930,Z6140,Z1930,Z1930⟩,⟨Z2779,(R Z6872 u118 118),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z426 1),Z3774,(R Z7665 u118 118),(R u1 Z426 1)⟩,⟨Z1327,(R (R Z5299 u48 48) u84 84),Z1327,Z1327⟩,⟨Z2121,(R Z6487 u118 118),Z2121,Z2121⟩,⟨(R u106 Z2997 106),(R Z6990 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z602,(R Z4680 u48 48),(R Z7763 u98 98),Z602⟩,⟨Z1491,Z5608,Z1491,Z1491⟩,⟨Z2378,(R Z6643 u104 104),Z2378,Z2378⟩,⟨Z3177,(R Z7113 u108 108),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3413,(R (R Z7381 u104 104) u118 118),(R u65 Z130 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4990,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1826,Z5988,Z1826,Z1826⟩,⟨Z2665,Z6792,Z2665,Z2665⟩⟩,⟨⟨Z291,Z3632,Z7579,Z291⟩,⟨(R u88 Z1159 88),(R (R Z5199 u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1959,(R Z6255 u98 98),Z1959,Z1959⟩,⟨Z2855,(R Z6894 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z483 u42 42),Z3826,(R (R Z7690 u98 98) u104 104),(R Z483 u42 42)⟩,⟨Z1371,(R Z5342 u86 86),Z1371,Z1371⟩,⟨Z2212,(R Z6527 u118 118),Z2212,Z2212⟩,⟨(R u127 Z3045 127),Z7015,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4790 u86 86),(R (R Z7801 u104 104) u118 118),(R u79 Z648 79)⟩,⟨(R Z1523 u32 32),Z5669,(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨Z2401,(R Z6680 u108 108),Z2401,Z2401⟩,⟨(R Z3224 u118 118),(R Z7131 u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨Z172,Z3462,(R Z7424 u98 98),Z172⟩,⟨Z925,Z5045,Z925,Z925⟩,⟨(R (R Z1867 u98 98) u104 104),Z6040,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2695 u84 84),Z6828,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z331 79),Z3686,(R Z7603 u118 118),(R u79 Z331 79)⟩,⟨Z1259,(R Z5227 u84 84),Z1259,Z1259⟩,⟨(R Z2024 u104 104),Z6328,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6936 u98 98),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z506,Z3862,(R (R Z7716 u104 104) u118 118),Z506⟩,⟨Z1403,(R Z5389 u86 86),Z1403,Z1403⟩,⟨(R Z2266 u42 42),(R Z6560 u98 98),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3087,Z7056,Z3087,Z3087⟩⟩,⟨⟨Z692,(R Z4894 u48 48),(R Z7847 u108 108),Z692⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5760,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2514 49),(R Z6712 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36740 ok36740)
