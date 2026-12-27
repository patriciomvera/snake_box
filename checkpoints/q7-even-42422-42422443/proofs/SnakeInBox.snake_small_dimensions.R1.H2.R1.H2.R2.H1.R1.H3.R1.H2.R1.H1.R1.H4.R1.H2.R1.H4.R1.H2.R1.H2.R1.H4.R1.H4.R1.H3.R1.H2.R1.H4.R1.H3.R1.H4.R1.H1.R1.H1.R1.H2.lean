import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s35899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034753) (lf 7453313349478921994260) (lf 57349)) (node (lf 121506840682637) (lf 1080971123422527516) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231119008) (lf 131953073193006) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 1098983323579875366) (lf 7047274567) (lf 7047274567))) (node (node (lf 9739988966106397196292) (lf 3326245) (lf 1098986069003108388) (lf 9739988966106397196292)) (node (lf 10773348921001831055364) (lf 15033720928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1062962225558880396) (lf 138553095848026) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177963) (lf 134148203995196) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956871) (lf 3490139) (lf 9002902918560800620594) (lf 9731956871)) (node (lf 1974465) (lf 7084369458605781860368) (lf 1974465) (lf 1974465)) (node (lf 12618104422856248672326) (lf 1004410478170505224) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389566579) (lf 1099008059235991647) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282175639) (lf 105564055560256) (lf 12282175639) (lf 12282175639)) (node (lf 4362543145) (lf 95667980976156) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 1004411578487455764) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250203) (lf 9002893888271801679880) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204363) (lf 3187075) (lf 9002902902068126203924) (lf 1204363)) (node (lf 778255) (lf 131952334995496) (lf 778255) (lf 778255)) (node (lf 13758931077) (lf 9298023806540972556346) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266164902) (lf 860288695843356722) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3522871) (lf 6789203551122010554406) (lf 5033271307)) (node (lf 22542605918217) (lf 136353133387896) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 1135024767532761174) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 1098986069003329604) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035172900632860393480) (lf 3309923) (lf 9002893914660080746552) (lf 10035172900632860393480)) (node (lf 3825623077) (lf 963882480107700240) (lf 3825623077) (lf 3825623077)) (node (lf 2039961) (lf 1062972116733624328) (lf 2039961) (lf 2039961)) (node (lf 7986798647) (lf 7305577260705321746440) (lf 7986798647) (lf 7986798647))) (node (node (lf 84122774184073) (lf 963859940119330832) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116998273120780440) (lf 927853683893977116) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8657838173) (lf 122606686879780) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658288700) (lf 882782497342259212) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 990883183660941348) (lf 4630814725)) (node (lf 1318945) (lf 1080963977066709046) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 123158187999296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355080093924) (lf 1099000916571226162) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 15944059559941) (lf 3260741) (lf 990883183661121574) (lf 15944059559941)) (node (lf 10994736881380117200906) (lf 1117012567442522202) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512451469747699730) (lf 9298240000213807661152) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7584211049) (lf 1004418179181199434) (lf 7584211049) (lf 7584211049))) (node (node (lf 10403094675) (lf 3408241) (lf 1044943972181000252) (lf 10403094675)) (node (lf 7852236837) (lf 102264782405656) (lf 7852236837) (lf 7852236837)) (node (lf 138003407855819) (lf 882782499154460684) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515448) (lf 6272640657369000624136) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 864780748853870616) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 1116992771199516712) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 111063492804644) (lf 1876131) (lf 1876131)) (node (lf 1056887) (lf 990868890009960460) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 882806686598234148) (lf 9597689991)) (node (lf 12953329817) (lf 13087801408) (lf 12953329817) (lf 12953329817)) (node (lf 8043708269824413548682) (lf 16644669560) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 1099000916973879352) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479126669) (lf 3178833) (lf 909820588183748650) (lf 112710479126669)) (node (lf 11142328850567594852390) (lf 7084252365015470014480) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443400341) (lf 1004379691844468744) (lf 16443400341) (lf 16443400341)) (node (lf 7986896979) (lf 1098993765584724050) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537312403) (lf 3187075) (lf 9003074078436385194076) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1080976070956417048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846489067548) (lf 81370236092436) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16712016057) (lf 828737102253850632) (lf 16712016057) (lf 16712016057))) (node (node (lf 8043618171440365453450) (lf 819744752848519196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 14630469672) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 134148203995172) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 6789149498030877360148) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 155655) (lf 17249050873) (lf 8707691946493453205524) (lf 155655)) (node (lf 990879889489084564) (lf 107214061027368) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 680003) (lf 918839889314185270) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 93464864194602) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740061028098951421956) (lf 3424553) (lf 1044956066809085988) (lf 9740061028098951421956)) (node (lf 56628540203047) (lf 16107044931) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 136355548954736) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 1004411581708681284) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892706443) (lf 3293533) (lf 9003074055346641010738) (lf 13892706443)) (node (lf 1466419) (lf 105562780467216) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 909801897895477256) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028083) (lf 6124949611188743929864) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 734172510832263184) (lf 12282159239) (lf 12282159239)) (node (lf 8120639529) (lf 9297996768450533867548) (lf 8120639529) (lf 8120639529)) (node (lf 139103053652125) (lf 1004418175557320724) (lf 139103053652125) (lf 139103053652125)) (node (lf 2072701) (lf 8707908112678497615880) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3285391) (lf 9002956945263654748180) (lf 1597587)) (node (lf 1319055) (lf 11678277678) (lf 1319055) (lf 1319055)) (node (lf 56630687883271) (lf 136351925076026) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129454227497) (lf 882810542271004722) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5033517067) (lf 3506491) (lf 8560090982201348735014) (lf 5033517067)) (node (lf 57727112241161) (lf 1080977171206242382) (lf 57727112241161) (lf 57727112241161)) (node (lf 7584096273) (lf 1080987069562355808) (lf 7584096273) (lf 7584096273)) (node (lf 7449731119) (lf 945864779774967878) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 3178857) (lf 8560199078488010473528) (lf 10805715085)) (node (lf 4094058517) (lf 1135019265948090384) (lf 4094058517) (lf 4094058517)) (node (lf 51133398278219) (lf 860268902083624972) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130775) (lf 8707529810309797806088) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393367) (lf 1008913528579162128) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 1117004868243882012) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 122607492284452) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067245805) (lf 1098955282677268492) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 828755793682972708) (lf 10000375941)) (node (lf 6509830173) (lf 864793393975787578) (lf 6509830173) (lf 6509830173)) (node (lf 12175256455500754599946) (lf 963882483328925760) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449976939) (lf 891817741928415288) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206980094371930122) (lf 3211591) (lf 8560172046994641551398) (lf 1206980094371930122)) (node (lf 102816082649227) (lf 1117015863829921888) (lf 102816082649227) (lf 102816082649227)) (node (lf 16309248211) (lf 12818571324) (lf 16309248211) (lf 16309248211)) (node (lf 132507192107241) (lf 1044946171204460618) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 3539313) (lf 1098999263142838332) (lf 14161207443)) (node (lf 31339772796967) (lf 13691453464) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 945832893937762316) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 7231871349203642138632) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107127819) (lf 112163273506840) (lf 6107127819) (lf 6107127819)) (node (lf 1126004372998013082) (lf 1008908577555300392) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 115455096930340) (lf 1892515) (lf 1892515)) (node (lf 1007711) (lf 9003056020057410568204) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 1062950674377408548) (lf 11208351879)) (node (lf 15101075617) (lf 981890282822516800) (lf 15101075617) (lf 15101075617)) (node (lf 121509793849541) (lf 123159127523406) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772246187) (lf 108858027065404) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472325) (lf 3293521) (lf 8117513241818613563434) (lf 13758472325)) (node (lf 11745452175) (lf 7895909104260166680592) (lf 11745452175) (lf 11745452175)) (node (lf 2007237) (lf 105012487553032) (lf 2007237) (lf 2007237)) (node (lf 16577896691) (lf 1044957723861254236) (lf 16577896691) (lf 16577896691))) (node (node (lf 702645114753925252) (lf 3416479) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 9298140881439586730008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 1004396185324437524) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615723) (lf 8117396129536604045320) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129505521685) (lf 10940022812) (lf 51129505521685) (lf 51129505521685)) (node (lf 1581247) (lf 16912449576) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 801731999512805414) (lf 7852564517) (lf 7852564517)) (node (lf 2023615) (lf 9002758786880050085908) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138821) (lf 17249018097) (lf 909808493555843092) (lf 1138821)) (node (lf 270359) (lf 1335336) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 117659958689846) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1004411579963850794) (lf 16577798375) (lf 16577798375))) (node (node (lf 684626317392527492) (lf 3440943) (lf 1099005860212703268) (lf 684626317392527492)) (node (lf 127005875364007) (lf 16912769148) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 981897982155374670) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177933) (lf 1004418178778546244) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 990893079265771576) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 113259361976336) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 990896930509520904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 8117197971152999383048) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 878301992559493136) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 9298023790048298139676) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 1044957719029415956) (lf 778331) (lf 778331)) (node (lf 70926889558125) (lf 6789068428839538032652) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 9003056024455457079316) (lf 1409359877)) (node (lf 1269903) (lf 837769597188259894) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 1117004870257147962) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196222757368004648) (lf 1004413779524010034) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624254603) (lf 3440961) (lf 7453313359374526644262) (lf 13624254603)) (node (lf 57728185999369) (lf 1008923977362178134) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513271053890732048) (lf 1135039061183922288) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16175194287) (lf 1044943978019749958) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 3342697) (lf 8707908139066776682552) (lf 3422724115)) (node (lf 7852154901) (lf 8043483061248158040088) (lf 7852154901) (lf 7852154901)) (node (lf 51133398212635) (lf 76972189581324) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577781975) (lf 801715503818375176) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094446217) (lf 734172511369134104) (lf 101715094446217) (lf 101715094446217)) (node (lf 32439015923739) (lf 8855364982673246896156) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 6375833636) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 9002758782482003574796) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1105927) (lf 3424531) (lf 1044928579017981988) (lf 1105927)) (node (lf 4362346513) (lf 963872585778118714) (lf 4362346513) (lf 4362346513)) (node (lf 120410416455883) (lf 1117004870659801152) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960523) (lf 1004418177973239864) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731940491) (lf 3342663) (lf 8707908129171172032550) (lf 9731940491)) (node (lf 15906201741) (lf 1135043456478969976) (lf 15906201741) (lf 15906201741)) (node (lf 1810643) (lf 122609640030271) (lf 1810643) (lf 1810643)) (node (lf 16175177961) (lf 1099000918181838922) (lf 16175177961) (lf 16175177961))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 9003002007648207601732) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 123155503644696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1044940126306500620) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 9002758780282980319240) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 981891931351760920) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 927847081589604392) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 122610311200804) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 828743699055018004) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 111055640952868) (lf 13356032135)) (node (lf 319523) (lf 1135012670153392192) (lf 319523) (lf 319523)) (node (lf 121509793849485) (lf 119861129461846) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788193594314408036) (lf 122609640030268) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154255887) (lf 3277139) (lf 8560118010396182773810) (lf 3154255887)) (node (lf 131403384971431) (lf 819734300642836496) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832672917) (lf 860285394489851912) (lf 14832672917) (lf 14832672917)) (node (lf 16577880275) (lf 1099000919389798492) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 3825655833) (lf 9298275989428408090648) (lf 3825655833) (lf 3825655833)) (node (lf 139103053766861) (lf 860288693830090772) (lf 139103053766861) (lf 139103053766861)) (node (lf 8255266907) (lf 882780298319200264) (lf 8255266907) (lf 8255266907))) (node (node (lf 51131384569877) (lf 927831143905607708) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 138552156323880) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 122606687060006) (lf 15638241477) (lf 15638241477)) (node (lf 9445859000902036996286) (lf 6789203541226405904404) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1138823) (lf 17248952513) (lf 1098959680723976212) (lf 1138823)) (node (lf 221199) (lf 117658683621416) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 1008918478931623990) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 1044957720505810986) (lf 16040911015) (lf 16040911015))) (node (node (lf 83572548509828) (lf 3359031) (lf 765703200144965670) (lf 83572548509828)) (node (lf 1035923583015338118) (lf 117661435977814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998051014) (lf 981902380201885782) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484301) (lf 1044942872669577284) (lf 16980484301) (lf 16980484301))) (node (node (lf 1140973577) (lf 3162467) (lf 7453367412465659838520) (lf 1140973577)) (node (lf 1089971177395601554) (lf 131951059927056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711950551) (lf 1044909887320743944) (lf 16711950551) (lf 16711950551)) (node (lf 2023543) (lf 6567707497755597504520) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345598996) (lf 10939924496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136901614297241) (lf 123155772080156) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827035) (lf 1098983322371915796) (lf 1827035) (lf 1827035)) (node (lf 68727329366077) (lf 9002677717688710758412) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 828753594659684388) (lf 2483134469)) (node (lf 1826967) (lf 981884785264377910) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442498) (lf 13691781184) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803301) (lf 1044957721042681906) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3547567) (lf 9002839861568947552294) (lf 13624369291)) (node (lf 32438747488267) (lf 1135024764781297750) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618214931) (lf 9298167932724164952142) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040714415) (lf 1062972120894373958) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570256915) (lf 3260781) (lf 1044942872669356092) (lf 5570256915)) (node (lf 3825508373) (lf 95667712540696) (lf 3825508373) (lf 3825508373)) (node (lf 121510733439179) (lf 1004403881369075724) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039929) (lf 990866690986508296) (lf 2039929) (lf 2039929))) (node (node (lf 10805780617) (lf 878297595049787416) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550600218) (lf 11677319208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 122608700391460) (lf 1892581) (lf 1892581)) (node (lf 1153060609606910172) (lf 7231952416195958210572) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 990889780730806308) (lf 4764803079)) (node (lf 10805813393) (lf 1080966176089964602) (lf 10805813393) (lf 10805813393)) (node (lf 120410282221707) (lf 14362968150) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040960235) (lf 1062972119954849848) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472331) (lf 3260747) (lf 828755793951522858) (lf 13758472331)) (node (lf 25841409253391) (lf 83572547584016) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832787653) (lf 127558314950719) (lf 14832787653) (lf 14832787653)) (node (lf 1990771) (lf 1044950569250971730) (lf 1990771) (lf 1990771))) (node (node (lf 1677893637) (lf 3424633) (lf 9003002008747719229510) (lf 1677893637)) (node (lf 135802102669491) (lf 927853683625541656) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 1098983321835044876) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114361) (lf 801715504489578504) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698111123) (lf 1080971123154092056) (lf 14698111123) (lf 14698111123)) (node (lf 4362575901) (lf 1135012667535654952) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 129755190755364) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 1044916484390027284) (lf 2105567) (lf 2105567)))) (node (node (node (lf 22541129293831) (lf 3178789) (lf 129749620326436) (lf 22541129293831)) (node (lf 1400995) (lf 13825761358) (lf 1400995) (lf 1400995)) (node (lf 130305886822541) (lf 138552827412566) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441399517284) (lf 127550328922172) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3154239495) (lf 3539287) (lf 1044932977064640562) (lf 3154239495)) (node (lf 1974447) (lf 112159850037264) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 74773166522376) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 1099005865245966440) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659591) (lf 3539327) (lf 5838659591) (lf 5838659591)) (node (lf 66524816023607) (lf 112160655343644) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980386013) (lf 122605479100436) (lf 16980386013) (lf 16980386013)) (node (lf 16980599003) (lf 1044909887320457224) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 981874339434151964) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 105564793733166) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1099008067021611204) (lf 1004418176765280294) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067553) (lf 9002812830075578630164) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 90117) (lf 8657969249) (lf 7748461254658811691028) (lf 90117)) (node (lf 121506572181645) (lf 1116982328255512604) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 138550143057966) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1098969576328912934) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740061023700435124228) (lf 3162407) (lf 990900775847247908) (lf 9740061023700435124228)) (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 131956428636256) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 134155384815676) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745239183) (lf 3539291) (lf 9002920932959310135346) (lf 11745239183)) (node (lf 1974417) (lf 100065222246416) (lf 1974417) (lf 1974417)) (node (lf 12617996332616565440534) (lf 891817738707189768) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389599349) (lf 1099008066416705644) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 13691543619) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 7084387479601361141788) (lf 4362543129) (lf 4362543129)) (node (lf 16980353229) (lf 909808494965243924) (lf 16980353229) (lf 16980353229)) (node (lf 16846250171) (lf 8117513223126915891208) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3219847) (lf 8117477200926966628372) (lf 1335435)) (node (lf 86441664369572614215221262) (lf 136350381572136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026932878448541828) (lf 13691732026) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 1004403883919212594) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3359035) (lf 801731997163995174) (lf 2885804043)) (node (lf 57727112241189) (lf 138552156643452) (lf 57727112241189) (lf 57727112241189)) (node (lf 7584096335) (lf 1008926176989413466) (lf 7584096335) (lf 7584096335)) (node (lf 7449960527) (lf 1099000917779185732) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956877) (lf 3342691) (lf 8117459206319666413624) (lf 9731956877)) (node (lf 3825623061) (lf 1008918476381487120) (lf 3825623061) (lf 3825623061)) (node (lf 16711950489) (lf 1098983321566609416) (lf 16711950489) (lf 16711950489)) (node (lf 7986667575) (lf 7453151213295266594824) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 963877532305375248) (lf 101715094462613) (lf 101715094462613)) (node (lf 136351858475160) (lf 981896879422521372) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510321697) (lf 105014769303588) (lf 6510321697) (lf 6510321697)) (node (lf 114852675792889672121417788) (lf 990868890009763852) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 1044926379994693668) (lf 9463472261)) (node (lf 2214830105) (lf 1080971125167358006) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 131954281152576) (lf 1663051) (lf 1663051)) (node (lf 136355549880550) (lf 105015708975160) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9887580933094851559428) (lf 3293509) (lf 1044926379994873894) (lf 9887580933094851559428)) (node (lf 12550791339) (lf 1135026963804553306) (lf 12550791339) (lf 12550791339)) (node (lf 12470512453668770955282) (lf 122604673818632) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7584194665) (lf 990902975072010314) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013707411) (lf 3441009) (lf 1044946171204288572) (lf 12013707411)) (node (lf 7852236821) (lf 105563317338136) (lf 7852236821) (lf 7852236821)) (node (lf 120410684874907) (lf 1004410478438940684) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872496543863466164280) (lf 6567788562548890320904) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959660571) (lf 10939990040) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 864793387331960872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 111057050353700) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 1044912086343712780) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 909828284765110308) (lf 10134560903)) (node (lf 15100813465) (lf 112163072270400) (lf 15100813465) (lf 15100813465)) (node (lf 8634004080183119200394) (lf 16913105020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 107764957872188) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758505101) (lf 3211601) (lf 990885382684377130) (lf 13758505101)) (node (lf 11142328850567594852366) (lf 85771570872336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810629) (lf 860268901815189512) (lf 1810629) (lf 1810629)) (node (lf 7986896947) (lf 1099000918718709842) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537345173) (lf 3219847) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925158) (lf 1135019266484961304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 122605478903828) (lf 15101305051) (lf 15101305051)) (node (lf 9445854497302812360888) (lf 7231952413996934955016) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 878301993364799516) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 15033172008) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 134155384815652) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 747678906030800916) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 155659) (lf 17249050865) (lf 9002839851673342902292) (lf 155659)) (node (lf 990879889489084556) (lf 100066497314856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1614019) (lf 9150449851752004452406) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 122606955495466) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432583) (lf 3162411) (lf 1062970465587003428) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 16107724912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 138554572243056) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 909834883244310596) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222791) (lf 3318163) (lf 882806686598266936) (lf 11745222791)) (node (lf 3959873587) (lf 8265006115321614434320) (lf 3959873587) (lf 3959873587)) (node (lf 16577650899) (lf 1004413776705437704) (lf 16577650899) (lf 16577650899)) (node (lf 16712114419) (lf 6789032397843495747592) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642887) (lf 878287698908119056) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 105563585773596) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811278492) (lf 1004423673115541524) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727732084845) (lf 9003056017858387312648) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 8707854076080038838292) (lf 7158066364012550996100)) (node (lf 1564833) (lf 13087653934) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 138550948364346) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 1004410480989077554) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 80396297311661228071944203) (lf 3350935) (lf 9002812839971183280166) (lf 80396297311661228071944203)) (node (lf 31338833158153) (lf 981902377450422358) (lf 31338833158153) (lf 31338833158153)) (node (lf 184725470445646) (lf 1117015866581385312) (lf 184725470445646) (lf 184725470445646)) (node (lf 16175194347) (lf 1004418178912763974) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715081) (lf 3211625) (lf 8560280143281303289912) (lf 10805715081)) (node (lf 7852236851) (lf 7084252369413516525592) (lf 7852236851) (lf 7852236851)) (node (lf 67626206978131) (lf 666609717040283660) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130743) (lf 9002677715489687502856) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954912905) (lf 1080953530431176720) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064487979) (lf 1135019266753396764) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 105015708942372) (lf 843877) (lf 843877)) (node (lf 139105067180253) (lf 6789149493632830849036) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13221601413) (lf 3408145) (lf 93462515236900) (lf 13221601413)) (node (lf 2214797329) (lf 12483584058) (lf 2214797329) (lf 2214797329)) (node (lf 12175328513094792527882) (lf 981896881838440512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255283307) (lf 1004411580903374904) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206980094170578948) (lf 3227975) (lf 9002893904764476096550) (lf 1206980094170578948)) (node (lf 8633913991695749628042) (lf 1117015865977405536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569875) (lf 122608700391487) (lf 14698569875) (lf 14698569875)) (node (lf 16175194349) (lf 1044957722653294666) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013756563) (lf 3178869) (lf 1062977062656868412) (lf 12013756563)) (node (lf 65424633258023) (lf 113259898847256) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 1004418175020449804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130793) (lf 8117315064743311228936) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107389979) (lf 927848735823216664) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1135009369000722472) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 122609640030244) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 9003074034455920082956) (lf 974959) (lf 974959)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 1098979471933243428) (lf 13355835527)) (node (lf 8265006124671490523280) (lf 1008911880586788928) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 130305886871749) (lf 131955220676686) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 122608834625596) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758603405) (lf 3162451) (lf 9003056036550084984874) (lf 13758603405)) (node (lf 11745419407) (lf 8264843985735028801552) (lf 11745419407) (lf 11745419407)) (node (lf 1613973) (lf 74773166325768) (lf 1613973) (lf 1613973)) (node (lf 16846332147) (lf 1062970465587028060) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8855446045267516456984) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 860285395295158292) (lf 14832853197) (lf 14832853197)) (node (lf 8389615707) (lf 8560117987306438590472) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521677) (lf 13087506460) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564859) (lf 123158993305640) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 1004400584578973734) (lf 6778560549) (lf 6778560549)) (node (lf 1958111) (lf 6789167512429386874900) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204357) (lf 17249018081) (lf 990873288056471572) (lf 1204357)) (node (lf 270351) (lf 1597480) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1004418177033715754) (lf 15638257863) (lf 15638257863))) (node (node (lf 79174032212100) (lf 3457327) (lf 1099008059235991588) (lf 79174032212100)) (node (lf 127005875298439) (lf 16912449603) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644899552838074382) (lf 1008919579919646798) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590605) (lf 990899676537126980) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 3490145) (lf 1044936275599523896) (lf 1187857)) (node (lf 133603213631667) (lf 117657408552976) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843415) (lf 990866691188293640) (lf 1843415) (lf 1843415)) (node (lf 16712114405) (lf 8559919828922833928200) (lf 16712114405) (lf 16712114405))) (node (node (lf 31337759285257) (lf 837759150552727568) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 13691486236) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 1062954525352886292) (lf 778327) (lf 778327)) (node (lf 70926889558109) (lf 666609714691473420) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 9003074038853966594068) (lf 2483101701)) (node (lf 1564827) (lf 864791194952532022) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 8855364999165921312826) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044840) (lf 1004418177570586674) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476787339) (lf 3473729) (lf 8117396146029278461990) (lf 11476787339)) (node (lf 10920940896786378440740) (lf 1080981569252753494) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 184725470445584) (lf 8265105228598277226574) (lf 184725470445584) (lf 184725470445584)) (node (lf 16040943823) (lf 1044957722384859206) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3178861) (lf 9003056044246666379320) (lf 5570207763)) (node (lf 4094107685) (lf 8264843990133075312664) (lf 4094107685) (lf 4094107685)) (node (lf 67626072694811) (lf 122604942032908) (lf 67626072694811) (lf 67626072694811)) (node (lf 16577781943) (lf 828737101985251336) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876937) (lf 878287699444989976) (lf 10268876937) (lf 10268876937)) (node (lf 67623924949035) (lf 8855419025868775440412) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 14965768228) (lf 942187) (lf 942187)) (node (lf 9445872513900345131228) (lf 801717703512834060) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1006706695) (lf 3490067) (lf 828760191729549348) (lf 1006706695)) (node (lf 6509830161) (lf 981886984287633466) (lf 6509830161) (lf 6509830161)) (node (lf 129206509478091) (lf 1135019269169315904) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255266891) (lf 1004423675531460664) (lf 8255266891) (lf 8255266891))) (node (node (lf 112709673787531) (lf 3162443) (lf 9003056034351061729318) (lf 112709673787531)) (node (lf 1941645) (lf 5756068777307456864272) (lf 1941645) (lf 1941645)) (node (lf 1728709) (lf 115461539487826) (lf 1728709) (lf 1728709)) (node (lf 17248952557) (lf 990907373118521426) (lf 17248952557) (lf 17248952557))) (node (node (lf 1220629) (lf 3252619) (lf 8707908145663846449220) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 131951596797976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 1044912086343999500) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018101) (lf 6789167505832317108232) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550643867) (lf 1008895936929988632) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 1008911876090232872) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 127556167467044) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 81367887282196) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 115454224334884) (lf 7305658333200028598407)) (node (lf 352291) (lf 1671203) (lf 352291) (lf 352291)) (node (lf 130305886871693) (lf 123159664394326) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788193594314408036) (lf 120952655151164) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 3293523) (lf 9002839868166017318962) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 837748699420753936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482261) (lf 860288693024784392) (lf 16443482261) (lf 16443482261)) (node (lf 16577880243) (lf 1062977068226936936) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175955) (lf 3408255) (lf 3691175955) (lf 3691175955)) (node (lf 8120639543) (lf 837755296490520604) (lf 8120639543) (lf 8120639543)) (node (lf 121510733389981) (lf 1004403881905946644) (lf 121510733389981) (lf 121510733389981)) (node (lf 8255135803) (lf 891787497708158984) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 927848736091652124) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 1008926169741606952) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 1004410480183771174) (lf 16443613413) (lf 16443613413)) (node (lf 2105473) (lf 801722101559345172) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204359) (lf 17248821441) (lf 8560172037099036901396) (lf 1204359)) (node (lf 778267) (lf 119857706909736) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 1117004869988712502) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 1062942977796333610) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3424567) (lf 7453250308979743342630) (lf 1138699)) (node (lf 1035927981061849222) (lf 119860458971226) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 999912930287337614) (lf 1008923977966157910) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298240007368016167116) (lf 1044957722250641476) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 18143082815497) (lf 3195235) (lf 8117450199120411656248) (lf 18143082815497)) (node (lf 1089973376418857106) (lf 136349106503696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101255833) (lf 1044957718224109576) (lf 15101255833) (lf 15101255833)) (node (lf 8121147479) (lf 6789068426640514777096) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428896601853558792) (lf 13087408144) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136902151184537) (lf 131951865233436) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827031) (lf 1098959680724262932) (lf 1827031) (lf 1827031)) (node (lf 68727329235005) (lf 747674506507878412) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 91263491948580) (lf 4630618117)) (node (lf 1564815) (lf 981891933365026870) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 113262583201856) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 1062954527366152242) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624500363) (lf 3178821) (lf 882796790993616934) (lf 13624500363)) (node (lf 58827831894059) (lf 1008926174237950042) (lf 58827831894059) (lf 58827831894059)) (node (lf 63227757748243) (lf 8265123247394833252438) (lf 63227757748243) (lf 63227757748243)) (node (lf 8855513644349823500462) (lf 1098987168514957382) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3309933) (lf 1062957271447273532) (lf 5570453523)) (node (lf 7852204069) (lf 7084369463003828371480) (lf 7852204069) (lf 7852204069)) (node (lf 138003542139091) (lf 105012756185100) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440393833) (lf 1044909887320260616) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416458905) (lf 878301993096364056) (lf 12416458905) (lf 12416458905)) (node (lf 102816351084699) (lf 864791188308672552) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 108864469516324) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703836) (lf 8117396131735627300876) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4764852231) (lf 3326229) (lf 1044932977064558628) (lf 4764852231)) (node (lf 12953329821) (lf 1116994973108994106) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 14631403610) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 1098979471933300792) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720901) (lf 3293515) (lf 7231952432688632627242) (lf 86321394720901)) (node (lf 61026049810471) (lf 8264825971336519286800) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832787605) (lf 129755190755423) (lf 14832787605) (lf 14832787605)) (node (lf 8255348851) (lf 1044957723190165586) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946329093) (lf 3449251) (lf 8117513259410799607882) (lf 1946329093)) (node (lf 101717107859607) (lf 963882480644571160) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846489067610) (lf 1098955282677751820) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17249018089) (lf 7231925392399170682888) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550627467) (lf 1116999920173121560) (lf 12550627467) (lf 12550627467)) (node (lf 8389140541) (lf 1671208) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 129749620613156) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 1062930883167944724) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13745036271621) (lf 3195173) (lf 134148203708452) (lf 13745036271621)) (node (lf 1466531) (lf 13826023502) (lf 1466531) (lf 1466531)) (node (lf 130306960629901) (lf 123159932829786) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639378441600868452) (lf 127558314950716) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5301723143) (lf 3359067) (lf 1062947375842558002) (lf 5301723143)) (node (lf 12953444497) (lf 1008885487810969616) (lf 12953444497) (lf 12953444497)) (node (lf 65426781003847) (lf 122604673794056) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 1099005860212703327) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 89619861889040) (lf 5838921751) (lf 5838921751)) (node (lf 31339772715033) (lf 1008892084880736284) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101304989) (lf 882810540257738772) (lf 15101304989) (lf 15101304989)) (node (lf 16980598971) (lf 1062924286098374664) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 1008895937198424092) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 13691633710) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 1004423674323501094) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 828743699323617300) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 548869) (lf 8657969217) (lf 8117396136133673811988) (lf 548869)) (node (lf 720662262378037388) (lf 1116999920441557020) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 581699) (lf 1008918478394753070) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 1099000915765919782) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740061028098481635332) (lf 3309863) (lf 990902974870536228) (lf 9740061028098481635332)) (node (lf 30239724216359) (lf 16107044899) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854107422429315212) (lf 136354475212896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484331) (lf 891820491177246788) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892722831) (lf 3244381) (lf 9003001997752602951730) (lf 13892722831)) (node (lf 16174817425) (lf 9150404794865009737744) (lf 16174817425) (lf 16174817425)) (node (lf 12618104422856248672278) (lf 1004411577682149384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566565) (lf 5460866824533992112136) (lf 8389566565) (lf 8389566565))) (node (node (lf 12282159251) (lf 734170311808974864) (lf 12282159251) (lf 12282159251)) (node (lf 8120705081) (lf 102265050841116) (lf 8120705081) (lf 8120705081)) (node (lf 14832738461) (lf 1004413777510744084) (lf 14832738461) (lf 14832738461)) (node (lf 16846119099) (lf 8560280116893024223240) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597579) (lf 3227907) (lf 9002920916466635718676) (lf 1597579)) (node (lf 1319067) (lf 136352529055784) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 105015306321970) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2885902347) (lf 3391803) (lf 7231925408891845099558) (lf 2885902347)) (node (lf 31338833174537) (lf 1008919577168183374) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510206993) (lf 1080983771027472474) (lf 6510206993) (lf 6510206993)) (node (lf 7449960495) (lf 909835982755938374) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956873) (lf 3424615) (lf 8560181064089500958776) (lf 9731956873)) (node (lf 7852204083) (lf 1080976070419546128) (lf 7852204083) (lf 7852204083)) (node (lf 136354475983000) (lf 1098953083654496264) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130803) (lf 8117233999950018412552) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893333) (lf 981874338628845584) (lf 10268893333) (lf 10268893333)) (node (lf 1116998273120780440) (lf 1008918477186793500) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12987084341976450695200) (lf 122606955348004) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852565098911132447113276) (lf 1044912086343516172) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000343173) (lf 3260685) (lf 1062940778772611108) (lf 10000343173)) (node (lf 2214830097) (lf 1116992774085738550) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 136352327729216) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880548) (lf 122607895019576) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 9887580933094851559428) (lf 3342661) (lf 1062940778772791334) (lf 9887580933094851559428)) (node (lf 11745452171) (lf 1080987066810892384) (lf 11745452171) (lf 11745452171)) (node (lf 14698602707) (lf 122605479125012) (lf 14698602707) (lf 14698602707)) (node (lf 8657969261) (lf 1004423676739420234) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161191059) (lf 3457393) (lf 1044950569250865212) (lf 14161191059)) (node (lf 7852040213) (lf 8265006119719660945432) (lf 7852040213) (lf 7852040213)) (node (lf 138003407790235) (lf 891789698409218060) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528070710259417144) (lf 6789149491433807593480) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107144219) (lf 13087473688) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078634) (lf 12482723880) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 122609103093796) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 1062926485121630220) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11208302727) (lf 3244315) (lf 990893079265738788) (lf 11208302727)) (node (lf 12953329809) (lf 927847087293972544) (lf 12953329809) (lf 12953329809)) (node (lf 8634058123378647646346) (lf 117661569302606) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250187) (lf 107758515421244) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537246853) (lf 3244369) (lf 1044928579018129450) (lf 10537246853)) (node (lf 11142328850567594819598) (lf 918820095554453520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2007261) (lf 666607518017028104) (lf 2007261) (lf 2007261)) (node (lf 8255332435) (lf 1044956072647655516) (lf 8255332435) (lf 8255332435))) (node (node (lf 10268876933) (lf 3375485) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 9298086838244058185752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977997) (lf 860278798225293332) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056315) (lf 7305739390291907379208) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 837759151358033948) (lf 51129237069845) (lf 51129237069845)) (node (lf 516151) (lf 16107044904) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1004396186532397094) (lf 7315693605) (lf 7315693605)) (node (lf 2023663) (lf 7231871355800711905300) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050849) (lf 882786895388966932) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 102265520603176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630403) (lf 13691699254) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118569510) (lf 1004410480452206634) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 84122371432581) (lf 3309867) (lf 1098999263142838308) (lf 84122371432581)) (node (lf 88859811120682653817520134) (lf 16644595832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 138555109113976) (lf 7449731147) (lf 7449731147)) (node (lf 139104396091597) (lf 1004413780731969604) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706439) (lf 3375457) (lf 891813885987225656) (lf 13892706439)) (node (lf 3959840787) (lf 9150449830861283524624) (lf 3959840787) (lf 3959840787)) (node (lf 16577650887) (lf 945830694914506760) (lf 16577650887) (lf 16577650887)) (node (lf 16980549875) (lf 630578718649188360) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 89619861667856) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 918839887569354780) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 1044940126843371540) (lf 1826911) (lf 1826911)) (node (lf 68727732084829) (lf 9003074032256896827400) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1089541) (lf 3318163) (lf 9003001981259928535060) (lf 1089541)) (node (lf 1826977) (lf 1008913530592428078) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 1008918479200059450) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 891817741525762098) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9597722763) (lf 3375425) (lf 828753594928267302) (lf 9597722763)) (node (lf 57728185999397) (lf 981902379597906006) (lf 57728185999397) (lf 57728185999397)) (node (lf 184724396556304) (lf 1135030265090900064) (lf 184724396556304) (lf 184724396556304)) (node (lf 16175194343) (lf 990900776048754758) (lf 16175194343) (lf 16175194343))) (node (node (lf 720655664502898824) (lf 3228009) (lf 8707854095871248138296) (lf 720655664502898824)) (node (lf 3422855189) (lf 85772107743256) (lf 3422855189) (lf 3422855189)) (node (lf 51133398278171) (lf 1004384090159480844) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577880279) (lf 747672307484622856) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715631349909) (lf 1116982327450206224) (lf 101715631349909) (lf 101715631349909)) (node (lf 33539064422427) (lf 7896134290838605381660) (lf 33539064422427) (lf 33539064422427)) (node (lf 876645) (lf 122607894986788) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 747674507984289804) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 909820588183601188) (lf 13221666949)) (node (lf 4362346521) (lf 112162669617210) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519691862294538) (lf 1008918479602712640) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742795) (lf 909832140437930040) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206980094371930116) (lf 3260743) (lf 8560280133385698639910) (lf 1206980094371930116)) (node (lf 1400973) (lf 1135030262339436640) (lf 1400973) (lf 1400973)) (node (lf 16309182611) (lf 107764958093380) (lf 16309182611) (lf 16309182611)) (node (lf 16175194345) (lf 1062960569982378058) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161240211) (lf 3195253) (lf 1099005860212703292) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 117657945423896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 990868890211549196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456441) (lf 8560036922513145774088) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590957988797898440714) (lf 963859940656201752) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362575931) (lf 12885426216) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 120959097602084) (lf 1925315) (lf 1925315)) (node (lf 974943) (lf 747678904554389524) (lf 974943) (lf 974943)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 107756703416356) (lf 11208417415)) (node (lf 1335331) (lf 1080969474624847936) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 136353267253326) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 111057050353724) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 3195219) (lf 828760191998033970) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 8855139796094808195088) (lf 16040452263) (lf 16040452263)) (node (lf 2007189) (lf 122604673597448) (lf 2007189) (lf 2007189)) (node (lf 16443662547) (lf 1062972122370768988) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910023) (lf 3539325) (lf 1677910023) (lf 1677910023)) (node (lf 4362543159) (lf 9298167903037351002136) (lf 4362543159) (lf 4362543159)) (node (lf 16980353243) (lf 1004400583371014164) (lf 16980353243) (lf 16980353243)) (node (lf 8389615675) (lf 8707691939896383438856) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 112161126055964) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 131955086458920) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 1004403883113906214) (lf 15906709733) (lf 15906709733)) (node (lf 1958079) (lf 765693304540315668) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1335429) (lf 17249018049) (lf 1044916484390223892) (lf 1335429)) (node (lf 778273) (lf 13691543592) (lf 778273) (lf 778273)) (node (lf 178127595151426) (lf 131953610063926) (lf 178127595151426) (lf 178127595151426)) (node (lf 15638257831) (lf 1004423674591936554) (lf 15638257831) (lf 15638257831))) (node (node (lf 83572078723204) (lf 3506479) (lf 6567806593440074252326) (lf 83572078723204)) (node (lf 819750800901554310) (lf 16913031292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532717255) (lf 1080977173957705806) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 1004423676336767044) (lf 16980484325) (lf 16980484325))) (node (node (lf 9346855575561) (lf 3514795) (lf 1062950674377441336) (lf 9346855575561)) (node (lf 837769598262853778) (lf 119856431841296) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2040023) (lf 1004423672310235144) (lf 2040023) (lf 2040023)) (node (lf 16980549861) (lf 666607514057605128) (lf 16980549861) (lf 16980549861))) (node (node (lf 84626873552489231146975240) (lf 864780748316999696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115288719513) (lf 113260167282716) (lf 106115288719513) (lf 106115288719513)) (node (lf 778319) (lf 1062930883168428052) (lf 778319) (lf 778319)) (node (lf 70926889492573) (lf 7231790286609372577804) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 765703198936973348) (lf 4630585349)) (node (lf 1826971) (lf 13087719478) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 9298140900131284402234) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860028456) (lf 1004423675128807474) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624270987) (lf 3506497) (lf 8560118003799113007142) (lf 13624270987)) (node (lf 10920940896786378440712) (lf 1080981571400237142) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1728595) (lf 8265123242996786741326) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1062958376529264710) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422740499) (lf 3195245) (lf 9003074058645175894072) (lf 3422740499)) (node (lf 4094107669) (lf 9297861658262689251352) (lf 4094107669) (lf 4094107669)) (node (lf 104576584825608357357961242) (lf 1004393985764278284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577650871) (lf 74770817515528) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 89620398538776) (lf 12416393365) (lf 12416393365)) (node (lf 67623924883483) (lf 8855446047466539712540) (lf 67623924883483) (lf 67623924883483)) (node (lf 876579) (lf 107764957872164) (lf 876579) (lf 876579)) (node (lf 1153060609606975724) (lf 9002812825677532119052) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1543577607) (lf 3227925) (lf 97860561813540) (lf 1543577607)) (node (lf 6510092321) (lf 1008908582051905594) (lf 6510092321) (lf 6510092321)) (node (lf 113813212455051) (lf 8855365002464456196160) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255266859) (lf 1044940129259290680) (lf 8255266859) (lf 8255266859))) (node (node (lf 10537246859) (lf 3195211) (lf 801734196187250730) (lf 10537246859)) (node (lf 15839084684) (lf 684626310882066448) (lf 15839084684) (lf 15839084684)) (node (lf 2007251) (lf 122610311200831) (lf 2007251) (lf 2007251)) (node (lf 17248952553) (lf 1004423677276291154) (lf 17248952553) (lf 17248952553))) (node (node (lf 1677893651) (lf 3375481) (lf 9003056050843736145988) (lf 1677893651)) (node (lf 101717107957927) (lf 136349643374616) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 1044957718492545036) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114409) (lf 765686707470549000) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698127515) (lf 1008913529116033048) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 1080969471201902632) (lf 8389107771) (lf 8389107771)) (node (lf 8929278100447367282850) (lf 127550328922148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105591) (lf 882786895388770324) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1122313) (lf 3490079) (lf 120952453562404) (lf 1122313)) (node (lf 417827) (lf 1671331) (lf 417827) (lf 417827)) (node (lf 130306960629957) (lf 131955757547606) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639371844329750628) (lf 122610311200828) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 3154239499) (lf 3424599) (lf 882803388063383602) (lf 3154239499)) (node (lf 1581231) (lf 864770297587630096) (lf 1581231) (lf 1581231)) (node (lf 16443285653) (lf 1004403881100640264) (lf 16443285653) (lf 16443285653)) (node (lf 16846315731) (lf 1062977062656868447) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838659603) (lf 3441023) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558569) (lf 864776894657396764) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 105013293056020) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599027) (lf 909801896486076424) (lf 16980599027) (lf 16980599027))) (node (node (lf 85835946946058649289785356) (lf 963859940924637212) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601592) (lf 1135030259721961512) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 1004411579695415334) (lf 15906676933) (lf 15906676933)) (node (lf 8658067577) (lf 7231925398996240449556) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1335431) (lf 9482761497348356702400) (lf 9002893894868871446548) (lf 1335431)) (node (lf 188431) (lf 123156241842216) (lf 188431) (lf 188431)) (node (lf 1459221259480481796) (lf 105565599039546) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 1098983323848310826) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3473719) (lf 8560054953404329705510) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 123158993854560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 1080981572004216918) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1957999) (lf 1062957271447494724) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 3228003) (lf 8560172056890246201400) (lf 1140957193)) (node (lf 8929061901273685835922) (lf 138548129792016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2040033) (lf 1062954524547579912) (lf 2040033) (lf 2040033)) (node (lf 8121147447) (lf 666607515668217864) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598984) (lf 112161125957648) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105565532897432) (lf 136349911810076) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827023) (lf 1099000914557960212) (lf 1827023) (lf 1827023)) (node (lf 68726792364093) (lf 828739301008506892) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 882796790993436708) (lf 2483200005)) (node (lf 1826959) (lf 1008906383028650038) (lf 1826959) (lf 1826959)) (node (lf 1035941177349128326) (lf 117660629778496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 1062972119552196658) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 3195205) (lf 909818389160493094) (lf 1155085)) (node (lf 10994736881380318601250) (lf 1008926176385433690) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12470512453668972421186) (lf 8855446081551400173658) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1974385) (lf 1099000917913403462) (lf 1974385) (lf 1974385))) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 1098986069003108412) (lf 82814444134824463330082835)) (node (lf 7852204053) (lf 100065759117336) (lf 7852204053) (lf 7852204053)) (node (lf 138003542139083) (lf 76972189777932) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621122665) (lf 1062924286098178056) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416393353) (lf 837759151089598488) (lf 12416393353) (lf 12416393353)) (node (lf 138001260109995) (lf 12214255656) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 108858027065380) (lf 1990885) (lf 1990885)) (node (lf 1153060609204256988) (lf 8560117989505461846028) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4764917767) (lf 3375385) (lf 1098976173398310948) (lf 4764917767)) (node (lf 15100813469) (lf 1135009371618508858) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439435) (lf 15034056800) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 1098983324787834936) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940485) (lf 3342667) (lf 8560118005998136262698) (lf 9731940485)) (node (lf 61026049810447) (lf 702640709391581200) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443400389) (lf 134153237332063) (lf 16443400389) (lf 16443400389)) (node (lf 7852679251) (lf 1062964968028889170) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 3506553) (lf 8707908158857985982556) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 981896879154085912) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567305453124927516) (lf 1099000914021089292) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141303956185273) (lf 8560090965708674318344) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111115) (lf 89620666974236) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 13825065000) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 129757338239012) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 1098959680723779604) (lf 2056439) (lf 2056439)))) (node (node (node (lf 22541129293829) (lf 3227941) (lf 1044942872669356068) (lf 22541129293829)) (node (lf 2751766533) (lf 14362894422) (lf 2751766533) (lf 2751766533)) (node (lf 1062970472097464516) (lf 131956025983066) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091627) (lf 129755190755388) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301985295) (lf 3391835) (lf 1098976173398392882) (lf 5301985295)) (node (lf 16174669969) (lf 1134986279256391696) (lf 16174669969) (lf 16174669969)) (node (lf 47834326425623) (lf 882810539452432392) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 1099005867393450088) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 89620667195420) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136297) (lf 1080949679992406044) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218701) (lf 882786897200971796) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846315739) (lf 1098953083654209544) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 1008913529384468508) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 113261375242286) (lf 12953526433) (lf 12953526433)) (node (lf 7449944167) (lf 1044957720237375526) (lf 7449944167) (lf 7449944167)) (node (lf 8658034801) (lf 7231952420594004721684) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 90119) (lf 8657838145) (lf 8560117993903508357140) (lf 90119)) (node (lf 8117288054694580748428) (lf 1134996726765027356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 105565330604086) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1004400584847409194) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740061028098951421958) (lf 3326247) (lf 990907372917112868) (lf 9740061028098951421958)) (node (lf 25841275035655) (lf 16107462768) (lf 25841275035655) (lf 25841275035655)) (node (lf 1062970472097415308) (lf 138553498501216) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726093) (lf 891820484734795844) (lf 15906726093) (lf 15906726093))) (node (node (lf 11745222795) (lf 3277149) (lf 9003056040948131495986) (lf 11745222795)) (node (lf 131954281660560) (lf 102264245534736) (lf 131954281660560) (lf 131954281660560)) (node (lf 12618104422856248573974) (lf 909832137216704520) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936103172250681444) (lf 630578717038575624) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642899) (lf 878285499884830736) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 8264979100320919928860) (lf 3825541145) (lf 3825541145)) (node (lf 16980353181) (lf 945837291984273428) (lf 16980353181) (lf 16980353181)) (node (lf 9298289549712696230074) (lf 9003001974662858768392) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335443) (lf 3252619) (lf 8117513229723985657876) (lf 1335443)) (node (lf 1319063) (lf 138549404860456) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 131953878499386) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 122607492366386) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033385995) (lf 3440955) (lf 7453286337776762372134) (lf 5033385995)) (node (lf 57728185999399) (lf 1008919579315667022) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583948817) (lf 1135026966556016730) (lf 7583948817) (lf 7583948817)) (node (lf 7449927727) (lf 1004413780866187334) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 3506535) (lf 8707755016679445807160) (lf 9731940489)) (node (lf 4094058533) (lf 1117004867438575632) (lf 4094058533) (lf 4094058533)) (node (lf 1794139) (lf 1099000913752653832) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 8559955857719852957704) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893321) (lf 1008895936393117712) (lf 10268893321) (lf 10268893321)) (node (lf 136352328261784) (lf 1080976071224852508) (lf 136352328261784) (lf 136352328261784)) (node (lf 17248821469) (lf 105015306240036) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792886373586534460) (lf 1062926485121433612) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221568645) (lf 3293453) (lf 1098969576328445988) (lf 13221568645)) (node (lf 4362346525) (lf 1135007172595253302) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694914) (lf 138551351017536) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 1004410481391730744) (lf 1925227) (lf 1925227))) (node (node (lf 1206973497100812292) (lf 3162439) (lf 1098969576328626214) (lf 1206973497100812292)) (node (lf 15772016811) (lf 1080987068958376032) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 105013293342740) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323242088) (lf 1044946177043005514) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 3482023) (lf 1044956066809086012) (lf 12013723795)) (node (lf 1499191) (lf 9150449835259330035736) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1004411577950584844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710125199416) (lf 747672308961034248) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959644179) (lf 112161126023192) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998078618) (lf 112162668757032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 115461539381284) (lf 1892547) (lf 1892547)) (node (lf 1007735) (lf 1098955282677465100) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 1044936275599491108) (lf 13355786375)) (node (lf 15100813457) (lf 927848738507571264) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 119860592590926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 122608700391484) (lf 16846250155) (lf 16846250155))) (node (node (lf 112710479093893) (lf 3260753) (lf 1098971775351881770) (lf 112710479093893)) (node (lf 11745452199) (lf 7600761199080276983824) (lf 11745452199) (lf 11745452199)) (node (lf 1810581) (lf 1004384089891045384) (lf 1810581) (lf 1810581)) (node (lf 7718199347) (lf 1044956066809110620) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 3391869) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 8265123213309972791320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 1004393986301149204) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615731) (lf 7453313342881852227592) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237069837) (lf 864780749122306076) (lf 51129237069837) (lf 51129237069837)) (node (lf 516143) (lf 16643981352) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 860285396503117862) (lf 7852564549) (lf 7852564549)) (node (lf 2023647) (lf 8560036929110215540756) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1106053) (lf 17249050817) (lf 891794094777925652) (lf 1106053)) (node (lf 990879889489035404) (lf 105564055535656) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663171) (lf 113261912113206) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 891817740988891178) (lf 16040927463) (lf 16040927463))) (node (node (lf 684626317392527492) (lf 3359023) (lf 1062977062656868388) (lf 684626317392527492)) (node (lf 100617059360903) (lf 16912449571) (lf 100617059360903) (lf 100617059360903)) (node (lf 7449731143) (lf 963883583645859918) (lf 7449731143) (lf 7449731143)) (node (lf 16980517101) (lf 945863680263340100) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892968591) (lf 3408225) (lf 909828284765143096) (lf 13892968591)) (node (lf 7718002739) (lf 13691387920) (lf 7718002739) (lf 7718002739)) (node (lf 14430036119) (lf 1004418174752014344) (lf 14430036119) (lf 14430036119)) (node (lf 139104933028069) (lf 7231754255613330292744) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7896026202252887867526) (lf 819744752043212816) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524816023593) (lf 8265006121918684200988) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 1044916484390510612) (lf 794719) (lf 794719)) (node (lf 68727732019293) (lf 666609713080860684) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 872488965) (lf 3326211) (lf 8707908119275567382548) (lf 872488965)) (node (lf 1269911) (lf 1116999921649516590) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 1080976073238118458) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 1004411580500721714) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10403029131) (lf 3408193) (lf 7231952430489609371686) (lf 10403029131)) (node (lf 57727112224777) (lf 1008923975214694486) (lf 57727112224777) (lf 57727112224777)) (node (lf 184725470298128) (lf 1117024662674407536) (lf 184725470298128) (lf 184725470298128)) (node (lf 16175194319) (lf 1004423676470984774) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 3309929) (lf 9003002001051137835064) (lf 1204243)) (node (lf 7852154917) (lf 918820096091324440) (lf 7852154917) (lf 7852154917)) (node (lf 67626206978123) (lf 105012755988492) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880247) (lf 765686706262540296) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780629) (lf 1134996725959720976) (lf 10805780629) (lf 10805780629)) (node (lf 67624059232299) (lf 8043708243428550230044) (lf 67624059232299) (lf 67624059232299)) (node (lf 876647) (lf 12818284580) (lf 876647) (lf 876647)) (node (lf 141304224653533) (lf 8560036924712169029644) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 882786900221427845) (lf 3490065) (lf 990885382684229668) (lf 882786900221427845)) (node (lf 6509830169) (lf 927843788759089210) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385788735498) (lf 1080976073640771648) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 1004413779926663224) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 3293511) (lf 9003001991155533185062) (lf 86321394720907)) (node (lf 1941675) (lf 1135039058432458864) (lf 1941675) (lf 1941675)) (node (lf 8929206034056095482002) (lf 122609103093823) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419347177) (lf 1098989367538212938) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161436819) (lf 3277173) (lf 1099008059235991612) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 119856968712216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 1004423672578670604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130745) (lf 8707610875103090622472) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361555) (lf 963877532842246168) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 112163071459368) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 120952655151140) (lf 1925283) (lf 1925283)) (node (lf 909407) (lf 801722100888141844) (lf 909407) (lf 909407)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 108856349261860) (lf 13355901063)) (node (lf 303139) (lf 1080971125838446656) (lf 303139) (lf 303139)) (node (lf 130306960629963) (lf 138552290541646) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930667) (lf 115455096930364) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3227987) (lf 7231952437086679138354) (lf 1171471)) (node (lf 96218744414351) (lf 9297861653864642740240) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482309) (lf 1004393985495842824) (lf 16443482309) (lf 16443482309)) (node (lf 16443662515) (lf 1098999263142862940) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 3359103) (lf 3691192343) (lf 3691192343)) (node (lf 3825655849) (lf 9298239960631389061144) (lf 3825655849) (lf 3825655849)) (node (lf 14832853149) (lf 828743699524943892) (lf 14832853149) (lf 14832853149)) (node (lf 8255332411) (lf 9002839845076273135624) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237020685) (lf 112163273539612) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 136353133035560) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 105014501015590) (lf 16443580645) (lf 16443580645)) (node (lf 1827007) (lf 9002776801278559600660) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 1597573) (lf 17248952545) (lf 1062930883168141332) (lf 1597573)) (node (lf 221207) (lf 113260637044776) (lf 221207) (lf 221207)) (node (lf 178125514752004) (lf 138550679928886) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040911047) (lf 1044940128319766570) (lf 16040911047) (lf 16040911047))) (node (node (lf 83572548509830) (lf 3522863) (lf 6789167522324991524902) (lf 83572548509830)) (node (lf 1035927981531652258) (lf 117661435715670) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 1135020369486250062) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676941) (lf 1044942878508122180) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973581) (lf 3539297) (lf 1098979471933276216) (lf 1140973581)) (node (lf 1089973376620322978) (lf 123154966773776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1761433) (lf 1044940126038065160) (lf 1761433) (lf 1761433)) (node (lf 1135043461982863588) (lf 6124985639985762959368) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330320810210796666888) (lf 878307490117713936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136902151184567) (lf 119857237147676) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843423) (lf 1062972117538930708) (lf 1843423) (lf 1843423)) (node (lf 68727329366109) (lf 8707529812508821061644) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 801731996492808228) (lf 1409392645)) (node (lf 1237135) (lf 112162401181750) (lf 1237135) (lf 1237135)) (node (lf 127007486173319) (lf 9298167921729048674362) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803303) (lf 1044940128856637490) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3522881) (lf 8707691956389057855526) (lf 11476885643)) (node (lf 1400875) (lf 1117010368419266646) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 8855419053356566134862) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911023) (lf 1062958370959122502) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570224147) (lf 3244397) (lf 990899676335603772) (lf 5570224147)) (node (lf 7852236857) (lf 10200875032) (lf 7852236857) (lf 7852236857)) (node (lf 104576584825608357357895706) (lf 860285394758287372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9150697582724241866934) (lf 882780298319003656) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715631349897) (lf 107212584583192) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124558541550665754) (lf 9298239962830412316700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 107758515421220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606975708) (lf 828739301277106188) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 882803388063301668) (lf 2617319431)) (node (lf 10805813401) (lf 1008913531397734458) (lf 10805813401) (lf 10805813401)) (node (lf 129207314784459) (lf 13826097230) (lf 129207314784459) (lf 129207314784459)) (node (lf 7181262891) (lf 1062954527768805432) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479093899) (lf 3244363) (lf 9002812842170206535722) (lf 112710479093899)) (node (lf 1433647) (lf 7084234350616960499728) (lf 1433647) (lf 1433647)) (node (lf 1728661) (lf 120959097626716) (lf 1728661) (lf 1728661)) (node (lf 1153054011731837160) (lf 1044950575089516626) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1946361877) (lf 3408249) (lf 9003074065242245660740) (lf 1946361877)) (node (lf 101717107957911) (lf 138548666662936) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 1062926485121916940) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238713) (lf 8560054936911655288840) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627475) (lf 1080953530968047640) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 1116998268757737512) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 127558314950692) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 990873288056274964) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13745036271623) (lf 3522847) (lf 127550328635428) (lf 13745036271623)) (node (lf 1368227) (lf 1671363) (lf 1368227) (lf 1368227)) (node (lf 121509793800333) (lf 136353804124246) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441600868458) (lf 127556167467068) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5301723147) (lf 3490135) (lf 990889780730888242) (lf 5301723147)) (node (lf 1433745) (lf 9664004112) (lf 1433745) (lf 1433745)) (node (lf 1098999269451923604) (lf 105012487749640) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16846315699) (lf 1062977070374420584) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175943) (lf 3506559) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558553) (lf 10469310492) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305037) (lf 81370236289044) (lf 15101305037) (lf 15101305037)) (node (lf 16980599019) (lf 990866690986704904) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 963877533110681628) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 1135039055815114792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 1004413778718703654) (lf 16443547845) (lf 16443547845)) (node (lf 8658067569) (lf 8560090972305744085012) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 8117459186528457113620) (lf 1597575)) (node (lf 778263) (lf 123158389325864) (lf 778263) (lf 778263)) (node (lf 15369609413) (lf 8265006138411358617658) (lf 15369609413) (lf 15369609413)) (node (lf 15503777959) (lf 1099000916034355242) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3506487) (lf 9002776811174164250662) (lf 2885787659)) (node (lf 31338833174565) (lf 123158994116704) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998018190) (lf 1117010369023246422) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211023) (lf 1098986074036666436) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 3260771) (lf 8707746009480191049784) (lf 2214731789)) (node (lf 4094107699) (lf 927853683088670736) (lf 4094107699) (lf 4094107699)) (node (lf 1843353) (lf 1062924286098661384) (lf 1843353) (lf 1843353)) (node (lf 7986896951) (lf 7231790284410349322248) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330428900450345582600) (lf 927831143100301328) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136352328261814) (lf 138548935098396) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 105014500835364) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 76969840771084) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630683653) (lf 3440907) (lf 891803990382395428) (lf 4630683653)) (node (lf 8191210140627507527822) (lf 1008913531129298998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575395639430) (lf 119859653066816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582820) (lf 1098983324385181746) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 15944059559947) (lf 3227973) (lf 945847186716327974) (lf 15944059559947)) (node (lf 10994736874783047434250) (lf 1080983768276009050) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470404365078690807826) (lf 9298239996915272777818) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7584211053) (lf 945866978798223434) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659219) (lf 3285391) (lf 990900775847247932) (lf 10134659219)) (node (lf 4093943829) (lf 9150404799263056248856) (lf 4093943829) (lf 4093943829)) (node (lf 121510733373595) (lf 122604942229516) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528306077753) (lf 1098953083654012936) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6789122479188201341064) (lf 878304192119652376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109979) (lf 112162400288808) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 122608834625572) (lf 1876163) (lf 1876163)) (node (lf 1056891) (lf 891789696731414540) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 101159096746020) (lf 4765048839)) (node (lf 10805780625) (lf 12886237248) (lf 10805780625) (lf 10805780625)) (node (lf 8634058124478226456770) (lf 16107798640) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726059) (lf 1098979471933562936) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537279629) (lf 3490127) (lf 891806189405831210) (lf 10537279629)) (node (lf 11142112669538808283150) (lf 6862891436130552741904) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14161584277) (lf 860264503768612872) (lf 14161584277) (lf 14161584277)) (node (lf 7852679219) (lf 1062972121699680338) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876947) (lf 3539321) (lf 9003056064037875679324) (lf 10268876947)) (node (lf 135801968418983) (lf 1008918476918358040) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846287716380) (lf 105013292859412) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249018041) (lf 9002812823478508863496) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698373275) (lf 107212853018652) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 14362001448) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 134153237332004) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 6567788569145960087572) (lf 2056431) (lf 2056431)))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 1062957271447273508) (lf 22541666230281)) (node (lf 6778331173) (lf 15033172003) (lf 6778331173) (lf 6778331173)) (node (lf 990904631520952460) (lf 136354072559706) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057873101) (lf 129749620613180) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956875) (lf 3440987) (lf 9002893911361545863218) (lf 9731956875)) (node (lf 1581201) (lf 95667175669776) (lf 1581201) (lf 1581201)) (node (lf 65426780905495) (lf 882780300131205128) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867123) (lf 1099008064269221996) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893319) (lf 10939293736) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 1134992876326158364) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890863261) (lf 1004410478975811604) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846315707) (lf 8560172030501967134728) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 1080953531236483100) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248559289) (lf 123156980039726) (lf 17248559289) (lf 17248559289)) (node (lf 7986815079) (lf 1062972118746890278) (lf 7986815079) (lf 7986815079)) (node (lf 8658034785) (lf 7305739396888977145876) (lf 8658034785) (lf 8658034785)))))))
set_option maxRecDepth 524288 in
private def p35899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16642a545498b3215222a6c5990a9945de20791768b53165c2d4410b881a042a107c27b041d46761f6919c86b709dc1ad52798bde1c5a93bc19924eb244442fc95b10bd0a6630f8298a4e717bc31e92718b8a1c5a444c95b111123de48a88f69137256c44d526f83a60812220c8c312a1042e038861f0881041e0858107005549b62e3801f23cd49ae2c788070b4948e69359239166e0ddc5de5239871a48e2935cb43180e0dec5e652698bda1902437c8b910dd493612a924ca4cf097c0df52658ef60f12931c6150c81498635686ab0ba9497e1f6818106c14976488895992b6256292cc0df04193c4692c8f059e2207c40f98f049e233c940f68f10a4b7185431e52599e3a3c340f78f76a4af0194022808ea4ab1f543ee87b2a4a7074406a8204a4a3202c34787b4a49f2d5403f8b1aa49b163c40385a523a60fe2925c40f0cd217521e3c3eb078d4926112822f037d491e91e8257045e0822922c017003e023a921c01b011d4906032829aa47f187430c87f0a47b095c0df4c318ef60f1a5d4cc5117520f3c618523b8c9e09cc8d451c990164722200c80f080148e659e8375168548de497883b921620ea91ac04503660252919c3670302062404a483184ee185414b46e387d20984200460981e20b921a5c6090dc60d2c2db828d1062248a1e4c3eb079148c61f5877b079148be0e9820aa45b1fd438187a0a4534894914522b8bba18c2914c273013e0b0220dc5dd0835489e3278273013e482c1609225a30e2102911cca51962154c654517f880e195c8bf921e883300ec20c522187d61bac37783c4a43f09cc05482c09043178c327840304e6027c01d88209187242c46148599216216290ec6d50d9a1fc290dc8c510b722ac42d52198b8617143c34c0b8c3e302a90bc3e9103609a42005215903616a2909c80f0f71484635083e701e20b8a4a0c96712d22502907c7fb07ed1ef607580df01aa1ef4034802aa41b100c20cc5e30831482e04f91aea4131dd440487f0a40f10342ce859b08811d763a6875d0fe1481605482bea407097c900c105025947fe8ff82ab054a40f28ffd0af054241828abd1ff0bd217948ab51ffa0fe178484051fd8baa1c2434d51fb829e133a1a8c3e506a147e601a8419010247de41a88bca39f0f848e751f5806a106214cc27700e20bb414c51f386aa302a8f8c0b108c147be0ea81d108c12c7e25484a3163d47b6456888f92e2223a8f5c22b047604b28f4c90f10d325a443451cd8e3a47323bac7770eea17528f3c277053147960588462981709dc60551e387d210028f0c5ef0e2218f28efc5ef0eae18f28eec7790aea1ee28edc1c50a6d4766350828505c912762ce810f0939475e0588464a3ab1df4264854aa3a722d4489c915122547461f28375239f09541fd51cd87ca0a1435082e5043a0d4a8e5c77303960eda8e4c6ab0fe1471e2cc83eb0f0a1fc28e2c04d0845470e38887b6841f1be40a78318841b0834112820ea35316dc8d48678a383182c02f8430a37f0a848dec2812377020c43d883592c620d28dcc77b0fe146de40587b2a36b466c43e51b3855e0a028d8c7970cf146be0178937823a031a413c8bf0d86209c49b8674a35b231c45d4415880610528d5c5b7235324cc4b08918a34f193433a441d880610728d2c64f0ce9468e3cc8676a343106433c919f917e466e4a989369117466c44548218582222c41088bb0839467639a818d06c9234e469919b92c222ea0d5c1ef019506860d581a1047d46662f3803f08391b3e36786c90fe1465e37b87850635215e49f8856a32b234c4b08840a327012c211519183de03328c7c1710e3606743a2918d90c224544ae51898e8a22644b8895481331de42a540978132003c04b51678e961d6c3f8467b881e459a1adc61506b601b414d46778cf616b433b41a3834606b40b441a3827e08fc0d18168a303193433c51678cd202ec23141418b5e18ba09fc141027e08fa441d1891105127635c849c8f7b07ec0ff80d5047e04fc8b347bb8f761f4c3de516784ee03b401581fb03fe459a8bdc27b22f5001600280032301221e2ce849c906320c44434885910a233e48588cea317258446948c79042231a8c4c96112514136327864d2099461e4b0888aa30b1e7433c48f191922352414c82911e1460e0028001125718042174823904624aa464c82311914606326844aa2ff112c446c82d1119236e4698961126520b641688daa2fb2584441484d8e8a1c1a0c5c9471099061e0c3818b005505fe0c48185005505f60bf817d0055302e038829a97af1664228849c87f30f841fc4bc181660ba41654b3f82860c6259dcb3b070a0db41c08bc096772cec605836f17ad2cee1b9838917750dc659f837107160dcc59d4371967e302c1b88b46967f0e141b68383167d45ee0a186ef063145e6113822f041545de0e881d508c945d62ed873f0e0d45ce1148231041545c6897834120c90a061378280a2df45c48b9916e9f673ecc7cf832f1f8d45ce8b9907b064243f28b8d171066e0c7c199905ca2e70c9419d9054a2df45bc8b8d17106560d048295171a0d60c9c879516fa0be43b41979116a2db444c3619114a2d731742548b0ea2d30e0c1c289daa2cf01b411f44178806105a8b2d16522ce00bc0198f8ea2cf459478a80391e0945960188037007a3c1a8b1c25507ed) (ReplayFast.packedGroup 6 0x5ec9a3534982860c529a3c59307c61c8c185835111421f429a2c411081e15229a1c1d304114d063918350a67f11640ee854ca67b006c0b4533b88a24cca99cd32b03394cde0bd872323214cd618d8364a6671f4c3eb93318a9a4cbe1188886a65b21bc0fc532b90be2142994c2310a994c9e01d841d264b031c991c84911894c8641188bca63f1f8c3dc531d8aa649aa98dc25d25914c66075922ea62f019c91a52b5a56a0fea98ac045238600aa989cf7721820a8483a53118ab24932987c85f261b22c41fd528b8ef24a2a985cf7b261343141509078a60f09a440d9284a60b07542b4820aa607099c90ac80d24294c062be85a8a52f097440b9296a5b3095c96c52ff84ba15fc96452fd827646fa97dc395242d4be61fc92f783f221b445a52f58b06121a2c0c80d0b014b2e0e192caa5e7073c0e8802aa5970f5c96552f182de0672977c1d504154bb60e99230a5d7073c0b08208a5d31f543ee87b8a5cf19e4972c84912794b8e0758699245e082c3dc81d125c31ddc16582d4a5bf20343bd87b8a5bb147c04b52db8e5a1fc296cc16304091bce37987f0a5af096c91752d5904621ea969c82d10c94b460338090a59f1de42b387b8a59b070c1e781f8a5330f7494c52cb8eda0ee2964c8170b514b1e3fd92c587f21e8c961c925115d4b0648e88f50a0d4afe0ea928aa57b039c0b38206a577220446252b9846e06fa95bc3f7256b48140ce52b382fe0d9a958c7850a9d4abe391817b0a0d4ab60c08364a5570124076486f90de25b2954c70d0f654a9e0e58536a54b06041b352a380ca479a950c6b10dad4a7e30a91e6a53b06f404b529b82e2067294cc7fb07f1160612e85810b514a5e2bd85a8a52b07542a652938c3e10fa948c23102594a3e0e28557251b1dac29b528b88a21532944c25702c6081a907c57f241d4a1e13392858aee16a2941c247250320141fc527f900e0fe293ec5ef0c8149ee34c80e3090d252645b8948a467099c2d452158af216a2907c25d0b51481643088b4a3fb470c04951f985fe025a8fac6a905c9476e41488c0a3a316943d18925121d47360708206a393230c43251c380c2018c11f51bf905621928d0c5ed0c794646111891ea2ff1abc24f51638d5e1b5a495c76b125525e63fc85590b4925de0a786f906351ef602487bc92eb17cc8fe4973880646824b8c3ed24650d2e138834a92df100c8fc496986fa47324b3c033237d258e01b919092c317848d8441b806a106a4adc7772391254e054917e8c130f9c304494f8b2e48524a3c3e1241d251620191f4927f195c902492b8b22476a48ac4051255242e40391d0920320248e143fb87c20fea171c3e705c50af613982bc858309cc16042bf84e60afa227c407089d10ae202842a88631014218435387ca0d4a146c27105190a2e138828a85cb0f9c17242df87ce0b7a225c40708950d3e1f2834e869b0f941a642e187ce0b8245cc3e122c50fde1f083f687eb0f841fa43f387c20fca260c409098110b6202842c885f101421744bd881212f225fc409097d14de2c8853690a722e442948b7917222da450c8b91141225e45c889690c722e44314223922a088a09ec915027921b648a886c91bf245446f48ab922a2402427c915109d218648a8860801b22ac006488191562202424c8ab109120f6455883c9057242c415490992162422474c90b11d1211e485884691e7242c4794927928e2512449c947112518364ad860c905f256c41748f592b623d2492c96912cd23f64b488fc914b25a4452491b92e2246a41fc971107d23ee4b888fa914725c4451489992e22262491c93f129d241e49f8906839b254c0e6490592a62412472c95311c9235e4a988d69087254c42148e392c6238a439c96110e5207e4b0881e91d7258447547d192f21f42490c9730fa1247e4bb87d0923b25d43e8491b92de1f42306c9250c192466493860c8b6f247c2db4877923a16da43ac91b0b6d21ce48c85b690e3248c2db4865924216da111c8750445214e43b822290a321cc111483f90e2088a0e6c865039904f6429813c905f214409e40ab907e02aa006c82f001920ae415800c904b2094006481f903e00321dbc3e3076d0ee61f183b88a6b164429a45018b261402282c5930a09140e2c985028a0f164c28344938b2a124a224c40708911136203844c888f101c22344c38812130a2d2c58f0b4949ae12a926aa4cb0fac93240998b320262200c3e90801490613b9240a49709e49254c3187d630c28f9c61f23e5473e40391cea43f195c90f51ef881e47ba8f8c40f23e147ee37c91faa3af103c8eb5199880646628cbc27b232d472e1f191caa3cb103c8f251c1880a47028e2c40b2389464e2059192a3ab16648ea42f387de0bca250c59d0941108e20584228a8f16642a34467881e119a230c40f08c1117e207845e967f09ec59f449b8b3a126a24cc59d0931127e2ce849e86c70fb41b1436787da0d9a1b4c3ed06d10f2e1f583ca878b0fac1e243c387d60f0a14dc27705350a5e13b8296853b09dc14e4bc184f22f0218ac27b06290c6613d8318899f1044267429584ee0a5221fc40d087d14462cd851086c30fb41b0436587da0d9218ec27b06390c5e13d8316863709ec18d42cb84f20b2a21ec40d087910e620684388877103421d4463881e118a232c40f08c9153e2cc854e8a97)) (q (ReplayFast.packedGroup 6 0x232421785fb052d36ee47893f527d650cc2f284791de530ce9fa8d171aa230cc7798dbb0b5a38026ddd3f518663bcc9f58d651b760b3c70b86571d8e11ac9ff4e01a7ea35949f18eb100b24fac2d5943308d63b1c24580a1288610ba6ddd3f518663bcc6a888f11a2e00cc6b28dbb0502504c71b8327283136ee9fa8d6527c63ac49f5887910fe462c4618c551d2e11ac763848b0142112a62ac8f100661072619d3f51aa2345c6198ec701424fd45d888f10bca35949f18eb100b200cc202826f07da0fbc14b94130bf638dc197832d1df236342708ed70dce4bf2619d3f511e235446b293fd1c2e504c71b8c33065a3632619d3f511e2345c01985e518660a041f682ab1caa0fa47004c33813e21fc5ddc847235d2ec6327864d1c2e4ff476348f19aca4ebc5d88bbb19d200bc6974005891600144789182976350aca04866d17764fd49f58d6527c60fac3f6823b0fb60fa46e98dbb287636d4236849f0dae3704361848b01d636bc6198c55079e2ec2a04cbbb27d63594a049447275e50eaa04cbbb1aca34bc0179408a88f36d423c8dd8a88b18043174bbb97764fd49f58d6527c60fac1f683ef052a0a5c02880190b860b2c6e98dbb1b4636d4a238d2f013e51242358dc10916195ca22544987d60fbc6b283ed052e170c14a801905962eec6d193eb00a24fd46e993e31b7636d49d7943f288f11b423c8dc11bb2193424580a9288b2454a21c8f1089551066b293f5275e50fe3f687db07de0fa48f586d7060d50d61f783e923d60c1a5ddd3f51ba60fac1f78d6507da0a5c2e1829500320b2c2fd80510bba4fac9d7841d117a208c462884907d233a46d18bbb1b5650d435e862d0e720e7aa1ac3ef07d20c1c08980e3281e34ba5ddc8bd1046231441e83ed07d20ac4a1a808524560e445dd543d8f2e25ca9f5cd6527c24faaa1dc041006a33a2a1cc5cb059550de01a841d23ee020a467c8cf10c950d61588035118a22f441e8823010a0dfc915488b91161072a18c83b28454fae9f59431286750cc2ef85dd1b6950ce74b85eb1ba550c69f593ff1ac950be2e1869aa85b122c217542ba75e3592a14c3eb07da050c18e542782e20534a12d18d0331508e02c8084a843172c38b53ffa8264ffc6da8e291cc70c9c73153ffa8264ffc6d394171b5650846ef83311b3e357a9dbc191276d50869ff94131b4e505c6d593b9283f357c1948daea837207c42080c2a82f0c7c6d753ffa82e0c9ca0d8041083a4ffca0ed3af19ed506e9d794199cee0abc67b5417a82638dc9cf82af282b4ebc6784d9f87da0fa46cf4e2d9c5a504e1f583ed07de504618b83150b8a006c14e4e9f87d60fb474f93c11c51503e04f80c6a81b4ebc67e540b91761072a04d3af19d1501e46388bb1289501630080590066500e140887910fe21ec463883b1046500648a8083094e18ba9ffc03325754ff61f583ef27f719a405d82caa7f323dc48f53eb9aca4fac1f783ed0b720a5a9fbd2d50c5d4fd69f08d64a7d74fac6b253f38cae112a9f5c3ed07de4fac21153f1905223329f7c59501fa088a9f6c085106a21ec14053eb801e0a529f4c5e91df14f9e27185a8a7cb1f8c11984d309c6152a9f1c3ed07de187c038829ca7c30fb41f78830a7bf19748eb53dd803203b29edc87910fe21f48c588472336112c06384a70ce94f66050887f108e032a9ebc60108554f5629c91d6a7a714249e8c067087d4f3e054865708994f360da83a4a797197434d53c9808e108a9e3c5f123254f168cd8672a78711e421153c18dde0c5a9dfd2e501954ef604f80caa777210c43e53b987da0fa40da875907414ede39c83a0a76b180402c8430a7671f6c3f493b189d21d8a9bfc04126fd37be309843e9b3f367c1cf4de78a420e726cfc7db07da1fa41f48e010ec535966b28de71b3e0c9c6f74e01836a0e726b2c3eb07da0c5c9a486ef1aca38041a28d9ea75f0fb41f793ad80ca0a529d5c3db128d4ea61f1876d12354e9e1ea83db18394e9645b87d0a7434e849d1d3a318d2129c58b53a38952128c58853a1963231ac2528c82a73f01049cec41525774aec14046f38dee1bca9cdc76d0f454e662fb9192a72f205c9195395816a02b4240539381c20964105539180ae00d404291f7082d4e3e0ef87850a954e36046808b00554c064069300a717070c3b683b6a71309a44a753878d321ee29c2c73306d11c8e391817b06a54e0e2ac81f8a70305c438d850490e32204438537f8bd61072636cc89094631b29bec4a317354dee8a38fc303de40529bcc18d0a214dde2a98b34a6eb093c0ce414d8e361d020a4c14d029208fa9b9c24d07b61fec1c183f6a6e30fac0e9823ea6df15a42d4536d83a60f229b5cb1b1912129c636534d8b0a039c2108486a57b161495e934d00554da635c810f093d4d9e2208706a68305ec9a05365895232129b1d34922dd4d861dc88a5115d4d7e8f682e2a4ff095493f535d8ee64a9a9adcc85163612946364b27964e32ac2548cae960b0db4582464584a24844402888f115a0fea321c6430b72191244fc17b0e46088c44f835082bf057c0b2802a832b214442f8194a6a34d440ec8314a6b317cc38b535780ae0a329a8c20f26a20c5a9aac157048607da9a9c76b0f45465e18d91970df2152a9a8c6f70a954d3e141830906d14d360e78161040d4d2e18591caa68f) (q (ReplayFast.packedGroup 6 0x2d965b2948989ce2cba5b2cb6516c6364459787b1290b3bf45b7c3431cf52d9659785830b2e16745b28b6d09461a445b74b2fa90a2cbca4485971dd216645b18b31045a08d40758206a90b13b4a4254899dd2165c2cc8b2f166208b411a8e7b04161e74a43c2d31ded52167748b2f1dfa165c2cc8b31045a08d473d820b0f3603ac5b154838b361664a3154818b3616642ce84390876170c00c8466a8ff1c441d34b2f965e1f843ec84ed0f6d51f61b483a2a8f70a849c84b2f8fc21f643dc8e7b1dd208b411a8d91041207c434c8b2ea8f31f843ec87b896cf1e6c73d4b31966251e45b3855916d151e62aa855716d951de2768d909943166c2cc8c990aa63282a3ac0411bad486e90d815c991f51b464787eb0fb251ce34886d69627165c2ce859b162631cc2528c64991f51b41818c8ea8e303f4354935ea8df04cc36e91be991f166c590859b0b3a51bc2528c8ea8df165c2cd8c9a906f210c41b546da8da166c63a546da8da166c2ce84a318c951b62cb859b18e551ae40283f4a8d34b0c3d05467828a133aa32c355073934fe69f94651a5a0cfc69954659a7e13b46ae83411a65518e20891faa8c3019491a545f85fe0e9aa00c8bd1046231441e88bb118e50026a3cd47021634d2a2ec5990b3a516e32e845ea8b3019c21d54578ff21e9aa2ac78503be0f22962c7fb0ed64b12a29c64d275f178c9d75451879a0cc48e5537da4ba1692949c07125254dde9be8b9496632cc49bb8b32a373202c8dc544fa64218ba948c2252521512e4099232a7b7011c02693db28963c541a18f34a8974f6c1a2944aa89b017c145544b809a011c9ed83411e39512617391e698ab028462a4921868a3cd2452c921114a0edaa23d447065e0cc478a54479e320d1479854438b66130a9edc047009a3cac79f833f1ef9258e050864d27b52586309843c921312942ae485992c21e5c0f785e10dba04cc499893b127223ac42c88471212248c260815d12c61584383833d023e16848c754418fca1b5aa0ec4c1001210c28d5d1ab283950fe3bc8546a87719a423254338bb23b5c96a8280a85b0474066542b8142031aa14c1bb035208faa0fc64d283b1b0c33a54198142193422554178c0201642174e018c0238029f8c4c327e22452a0ac355053550363bd87b4a6af180c9ab54098c0218c2a02c3550631500e39a93789e1f00e40198f0e9aeb476c20e4d6b986e35c46b58327065a35d26b5cd6b067e38929ffce0f0e814fd694c883f11594be612392f8a77304ec37384c29c1f22dc4af4c379ae2369ca0f8d711c1e36ac6d38daf06564ee46ef4c35986a30dc2aa8b88a7ab11c49ea518390021d044af88b707f53a7e40083fa9d2f14a42614e0fa82e369a6bdc1b3012d35c66b883eb07da4d2418b86ef1bbe357c1a18dae9ae30c246b885eb0bd23a7a6b8ce0f1d2e35ec8c18d7127ea35ec74b8e0f230635c41a28d289ae335c41a2804107de0fa420e88bf23364bf41698307059a3bfc35e91a51c394fae009802101d94ebe20e919f0ce935c61f583ed1b1a0c5c9d78d710ec24f8e2de85c50c814ebe1998d74a30735ec74b829d23060a7c9d793e31a514ebe19c91839af63a5c707918327d64ebc69453f5a5fa35629f5d3e327d60d1497e8113053a4f7c69153eba7c60fac1f693eb068a4f0472e53eba5fa4fac1a28ef8a7d70fb41f481bd0ec20e929f1c113053a049c67193df80ae50da8c1c29d0542460c694812719c5460e8c193afa5fa0d146ac52fd87d60fb49e05183853a0a841a2812707da0fa46798d231a2e3ad63ab839e9d2f0fac1f693489c5b0c0c31f4e0f9af6010414e82a3273935ee18483eb07da35969a48e9f068a35ea478c47327bd0a76478829c9a3b466c74b4d118c9e258262ac529089930ce0f793bc91e3315461988f11aca0abc9d7941319e10a764788c330bbe38b4a02918318aa23c461985df27ea4fac6b28d11007a00e414e93ff282611e469b429d98aa35941f683ef1c7634746c980652852171414e4d119866460c7078c5511e2177c6b2828110fe211c461841d281a3444a098e3a9a234fac6b2847908ea4ebc6888cde9c5b31546b293e31c59383e8c188f11866177c6b293e325fa00cc140887910fe21ec463883b1046500475a82cf1c1d5006300805928014bf66b28c55282a504c6b251838cda1fb43ed93f50dae4fac6b293af230650fa8dad1b50ce9380602c942c98ab4fac62a8e0108f21fb43ed93f50dae460e1f783e91d61380670094409daf1804763c6c30c5d3a5e22680cb0aae4602742c3ef07d20c1a700d3eb1aca4ebc8f583ef07d21a441834d11a81e4ef408e8d1103e633da67ec083246e18ba62accfd1aca3154a068c331aca4f8c742860111e2177c15780592805315667e88f11866177c70082af25763152700c8f11aca0c9ca0e4dbb8152195c681c48b089533f64788d65008200e40198d0319fa5032681cdbb1ac933f69f58d6508f24ebc47880330072010461993eb1aca4f8c67e8cdf1a06347423680051a0d36ee9d78cde986735949d793f51aca4fac6198dbb1c023bcc23c93fe9c034fd468b8c331b76380474b8c55117e466c5d893eb07de0fa433a86bd1d63038c1834e01a7ea2ec46198d6527c63ac468b805927d611b4763848b1dae385c0548e0108953b5e1668c329c0335941f683ef11aa) (ReplayFast.packedGroup 6 0x16cc22340a3a4ee3a6c42c84ed1b2200fc2728ee9082e029c45e88e3117623ac462815b16c205c426a8edb0266100c66c858d29263864139848d091e16c421484270986003429680a310a6093c12584ac891f123493b8e9b0b3223c4a498e1904e61fac3ec86d710b2135476d8b6109da364401f84e51dd2105c46089071176056c0b88133080633642cb858d0b3a12dc247855d196a090c0f280fb10a5123e2cc859d18fa128c633448da4ee3a6c2cc88f11dee178ca498e190c9e09cc3f587d90dae216426a8edb16c213b46c8803f09ca3ba420b80a709f622f447188c1120e22ec4758133080633642c6859d091a12dc43986e50c0a168424787d10d7e32da302c5970b1a16642ad8cbd0f2a1afc3e8448d89f616c43028427098614ac3e885a10d8a12aa053c85909ca3ba426a8edb1d66029c29494811d95029e2ce859b1d66042c6fe82711182241c45d88eb2316056c5b0817124ee3a6c42c84ed1b2200fc2728ee909aa3b6c099840319b2163426185b30dca1b8428388f911ee52047658447089a03ec24680a7123e214c2d082430ab912de5b0885909ca3ba426a8edb24ee3a6c20185990a5212dc765949311e2386477b864f0bc621ca5b0d2771d3621642768d91007e135476d81330fd61f642cc8b6d1d9623c477b86d7241a22ec46388eb098216c45b09475085524764ac891ca8eb165c2cd934998e6128c63a4b6da4ee3a6c42c84ed1b2200fc2728ee909aa3b6c0998529097e20a45b6527789d2216277ec837010530d6a498eca891f123c2d087d096cf017c305842e90b33bf43f087d90b322d9c74d885909c63ba42698edb24ee11b423c8ecb186a3bda93bc5990b3a47c47658d1b8a52166462d485996ce3a6c77e8d1b1aaa08b411a859909c6134c2758ee91db6364410381ef10b23b2c2948b9690b313ac6c884d31db6138c77480750b32167442c845f0b764f225d7c5990b3a122c2948bae90b300dca49846b1c323bdc32788589a372d9c74d8d1b09c63ba46aa823d045a08d42758d91040e07bc096811d15c52dbe41288d728312d9ea3a8efd16de2d9a8c7c24f0ffe169492e874496cf2d9c39c815b230b064471cc5970b3614925b3cd911dfa38e436e8b670bce10744608923118a212438391850b32167429485570f2e3b2c77b945d08e619742338d550136032a71ccefd0b36166471c4b679dfa166c2cc8b671c733b6c20891fb1c72135c1988d9096cf3bf42f3841d117623ac36e84c3026636445b3918589ce3ba273dc171049e1fe493b85a496cf2d9c77e4dd78726463a5b3c5e7083a1b740ad88c116ce248c2f381910b2e166c3838c8f8e7214920adc15b1bad0c3e32688ef1052235c460844d000648320adcc8f1d364d24774830f1d96056c2f1864d0082483445f919b230a39ea9a4d49709ca5212903c067240d323e2698edb09d23bf41878ecb02b619b43f087d90b32138c7748c358f6614a43cb8c8096e31934294844690ab166c2ce945882b7056ca438d5482b721540ad84d51db5056e27284ed1dd20c3c765852902b602f411a92890b3236440f78b9690ab215477484e7290a364242acefd10aa2dbc6c8485590aa0c3c7658efd014213ac74d85e716e2107242ac0370076523c6c848458b8a0c62376c13302b90c3e42a8edb0dda0c3c26b8d908ddb166c2cc859d08c2117c01085cb099d0c3e2cd8599081e215476d91fb1c7216741878ef70cba1bb2187cc351aaa00dca498e19013e166c2cc840f10aa3b6c8fd8e3902620c3c74d84691dd207bc065884510ae0572187c59b0b32103c42a8edb23f638e42ce830f0ddb119c01084cf0dda0cc477e430f8bc6100ca498e190c9e30d46aa8037013e166c2cc840f10aa3b6c8fd8e39026209cc64785c30b96133c00d84191042481c45d8eb3103e10a41878872986b166c2cc840f10aa3b6c8fd8e390262167447891f11dee11c42368ee91d36178c9a448558b32167442a8d5511e247c477b847108da3ba474d85e3186a36440999349807e1074462885b02ba07c473d4c358b3a166442a8d5523e211b405884671d3623c477b85e30b9e1fac3ec86d7081e056c0d98d1b0b2e16740af80512742044c4b74855a926056c42a8d9129123bdca4c8ee928f238643f087d90b2e08b411a859902c639ec1e4879d03e630d41d583cd1c722e449a4839523c551e6a44947929332154a4bc4e71b21525605e82d4a92716642ce9491817619a4233548f89d63a6aa46c6ef063552262cc859d28ba1974235846f08ce3a6c774809b0076105c5b8c8c51092032c0f98e7a90ab04cc01b88551dee5174235846f1d363ba40f7815d10ae2db6460841696c352047594855806e04cc0a98b2f16c23a6c274815d10aa24142718efd0cda02f43f587d9045a08d42ce8ee9040e1e5c2b08b658dae4dda5b0c0370266102490d8418965f07b473d415b965e056c5b083df1cf52d8627384e309a213946c88e9b1db63bf401f91990266486a0adc15b16ca2d825b4c4ef0f692d863f587d90b2e1b5c5b48b5f09462d825b4c59d16b1056e59784e502b503ee07b80fb103d056e2cb8b2f0b062db42c28b35049216645b494891b222d9477b8c8f1dfa17845b8873909c6134474d8edb02b6483425b9366a917248c3834b718b2e2db45978551191e2dc438d87ff0b4a244419e89590e89)))) (q (q (ReplayFast.packedGroup 6 0x16c2ce865d08ce008404d801128ba11ac21380390146177c05e822d046a35fc74a8653108e21fc14085b5055a340472381b119b1194e01c80cb03e6399a328c14302d118162458b668bfb21546df45b58bbe46ca298c5df050114be2ee841c8a0b06c40474115807636e202dc05b09ce0452280c6030c0213ee6d0810b1b7d124612a880707f611168e9926a82374c8c20e411580b6028c6c280a1022a138c6bf85dd0076107445d918b09165064225811b1b2d0a2e0de85248237195c1678d68822b016c051859d0b3636040858d6710aa339c2718d7f022a13946ce41158bb6015c154802f083a231441e811d0105016e05e80a30b3608b411a858d0b3a181402d8d8b1b0a33141038d9d080e02842ed81151afe00ec20e88bb118a22f48be918b107a21244118431051611342da86510ca611146c0810b10aa359c673805702360aa440f922b010a0a340b9873b0e7e1cf44318198888b36746c58d7f0bb600ec20e88bb2316028405e822d046a081c145848b08910a2e21885db0076107446089231176231c2038cc50b3616342cc85290a5e362420891fb1ada09d436f828b0e761cf44398651088a247c47b84910a02141402e842e8923165c2cd859d196615545d644318b36167430186011ace042c6c0428b8dbe1c1c3cd8d78832f2e742aa8c84822b134c6c48529017a08f41168599032e360442a8ce7025a04520cbc5990b3a122c633405b89d6016a08ac11d1629016e59786050146135c2fe84030bba00ec02d81151d823b4436e841d1176065c439826f1b89065e2cd859d0c0618046fb810b1d4d045601d80a30bba100c26b859b0b1a1674050878d19a23b8c27d841b022a22ec46288bd118e45f48c5883d1092208c226844b023614bc42e81971d56042c6fc860300ae4d5c14593910c6218bc38e86a102de1cf429841978c0201642488197086121761578dca8f1b00ec62a877191a6107227dc0a30bba135c6878855083a3aac45d918b1a05016e26b805b1d82193432b8edf059e384a0f5c85d0339065e31880850e761cf49fc9380822b00ec2ee841d118a212408a405b8f1a016c0cb8d0a822b0454063411b807607ac08d80c4832f02f411e822d023a11fc0968b0e80b718143c68ed1199e2cbc2fe803b0146177420e88c1124622ec47588c70b6a16cc2d78403017a163448487710a5a2154753805b0d46065c25c84fb09fa03ec23f8b590aa61c1c39e891f0b46088a5acc59718b9218e43187d0832f16cc2d7941c80b7215475381b300ea333c2cb858d0b3a10ac21784fd00b611fc6498b590b464cac0cb49098076177420e88c1120e231442488bb11d602f42cc859d0986002c097890908fe32423c6cb2f0c0a17f401d80a30bba107445d88eb0b6616bc05e822d046a028429484bd098600240978c8f1bc61e346938045036633623c6c8bd1046231441e803b0bba0abc6c8862f0f1a02143fe838b284d323e2d98605165e17f401d80a30bba107445d88eb0a52130c09780092316028422488bd104623044838923118a21242d78ccb1aaa323c383879b19f636462ee82af0c61323e2ee841d118a20f439f8c8f032206d467a82af010935560508908999716cc3028b2f0bfa00ec05185dd083a22ec4758529098604bc8c580a10892230448388c51092332c484c045036605a40f189090189323e2cb859b191d332e3028b2f0bfa00ec05185dd083a14a405088bd1046230449188c51092165c2cd859919da31ec66587390e7e149468ec1b51b59332e2d985af0e0e31fc31885210ab22d3c03f80c48bfb028c2cb859b1d1a3a8c2fe87390e7e30cc723482d8b36167430186010f2737cc0858e888f1b07ac08d8efd018917f675184d71d221b7405185db199616346aa8e2b1b7209bc2fe85af0cae383468e894d104618c415182af055a37cc6808e4700ca0d5417382948bfb14a436e85db080e315446c882d124620a44328707097a130c2fe85ff0c021e343c981752581355636e86e111d6252c68ec7070f36399a66cc20b02d114c6298852f232132de02281b1186b019404a4b6d8b361674702810b1d792d862cd859928cd2cbe30280a31de22d842758e950bb6107445e882316da1ce405e847f165e165c2ce862d18ae128c62e4b6d8c0a028c7788b6109d63a542ed841d117a208c2cb859b16da1cfc61a4b6d81462cbc2ed85970b3618c45b68d15056230d67298c33836a14925b6c5970b3606cc2924b61807613ac74a4b2f8b361674301860111f337ec0858eae8c0b028c2768d8b1b0a02843028d97165e13746bf85dd00761074462884911f12cbe6c580bd045a08d410385f30b3236242948b2f1ada1bbc6b18d7903e62e8c34c83330e2e1d646b94b2f9ac60c9c6bc48f9819621660f98d788dc314a49dc46058142028c2ec864d0c0a362426e8d7f0076107445d88c5117e462c4248d1c8c0b19342038c55231622ec20c84b789d235fa247c6ef091b050c18d40a783e6032a051c85909ca123493b8e9b0146355401d84170146123c7748d9124ee3a6c6aa803b118a212405380cb1c32028461a448f89da2162246c85928ee028c5978d548853231442480ca884f11bca2e40a78146355493b8e9b007630ca051d2771d3621642768d91007e13947748417117623ac8c584d51db604cc05380a31d96056e294848b0986) (ReplayFast.packedGroup 6 0xab44168e5882b700fc20d85dd083a22ec475918b0266157c0ad84e51ba1056e2cc88f102b637122afc79309f60cfc1568e45055e06ac311882c89f700fc20d85dd083a22f441188c1120e06ac28085990c621ce466c88f10be6332c37787170f121ec42af8339067e500472284fb19f5336620d85dd007e10740d58ddd06720cb4a008e591c7a13ec690455f9b8a374466c85290abd323e0218c8e9a3721cc3238bb68f27188c3c98cf589da10c40d58827199533666e881f11b65332e6658da9067e389a665c32d065236ca413c7e1046a1bbc1aa8319062e006c413482d905a13b42188ced067e33ea416c0431059323e0328127011d1e4e0d58793191e0ab41588ded19d9323e0d58dad055e37b467a47938836177431184ed086200fc20e88bd10463b5a0d5c623035610c402d8d351b42135c6fc85df04de106c202850119b2381436e84eb1be6332c20e88bb10e61e4c6478dfe99b3188c57381ab835637ec2728e05068637c25b2c48b122906ae5b28df31996177420e88c5109234fc6fc85990b3a336468d8df708c247c404d81ab1a69336620d8b651be6332c2ee841d117623ac8c58d3f1bf233646a3815b1bed351e69f8df916ca37cc66585dd083a22ec8c588eb118a21246a388bf233611cc5db8dff0c8e1b0c338879d1be1351e66c8d3503de35546a38df69aab14a4a218c549a8f524c9de8de496cb34fc6fc84e91c0a1b742ed84e31bf6054c20d84050a0208b411a85990b3a188c6a38df729262bb46f28d35040e09cc0f78b6508be517432391ab1bfd2d963f587d90b2e16742358b651731351e2cc859d091614a46334d3f8b36166420891fb1bd613541988e0499b3166c2cc8133026237e4a318dea999701046d044fb8fc208d40328355282a0a542e284fb062d209e14a84fb85ce0f2220dc41b09f5194e08e80c489f7166c2ce84fa8837188c6aa84310836135c69f441b8c46355402d8ccb0ca6336401985df04de1404204841b16da1b7470588270c8e2edc6a38ea69c173554311805b1996166c2ce810b05a6106c5b686dd0812188c6aa805b1996194c66c80330bbe09bc2808dff104e1e4e323864d176e37da20dc4091aaa188c218841b09ea1e4a20dc65319b200cc20d8e0b11891e4e2cd859d0f25355619f8d548b6b00cc2da4e1186aa0e7a6aac59b0b3a3552705c8810b69194e42a8e6b10aa382c6658dbf0c46194a705c8551bea37b603289668ca70cfc3294d478cae193470882d11d7133be0de809492cf010c0938092905b019409381bd011d140631185fb0c0618044168cd9240e33bc21885011bda351c19789669bdb188c2fd86030c0220b466c920719de10c46f68ccf1c56259a6f6d2071c1533be3018601105a33642fd8df50a020cb419c8d471bda333a668c3550632006ca0a482d8b5633bc41680350a020abc95d8cd09a8f166c2ce8d469c570cec2804cef8c4638642fd8cef0c02180c71584e916d938ae30083431cd5386627584309c2706f4706c0471869382e6fa8ded80ca50526aace6b021637c26a3ce2f021637aa69fc59b0b3a37e40858eaa9a5b188c5734d0380860252677c59b0b3a10e266cc59b0b3a34140858cee99a316ac20e4ccf8b361674725810b1bd9332e2cd859d1a8d331602b93ec997f0a8c1578cee991f0b4c02d8d3e8a03166c2ce850095cf13b421848d1907a234248fc1b1024e495a431c355062d12de2fa804b278510c602d8d2d08620b4c6cb44318146358c2ef805b1a5a16642ce8ae7096e36742188d8523e22bb42388d7f1b160104a1e44319ac609bc25b80a30bbe2b9c2188d9d10c6101c43b919b0d8619c448f87971afe138c6c544b795ce12da5dbc5990b3a02c42334ae78c9a193c6c294931ad112de6b180a315ce12da576c5990b3a11b48f84ae78bbe010439d491f90ca230c20a48638b36166436e86df1b12518c6b64821891631aa3c6c64d10e51cf61c1852f8332109e90283f6822b1e345db405b814616642ce805b2926194c410842728ba1974235846701361cf408a88631c2a38342978e0b118a2124053486390c616642ce865d08ce0064008945d08d6028c6dc852f118a2124a07811319da24260d9808e90c751742358427017a028c11e8597045a08d42ce8075025a218c42488c50a5e3a5408e8e67041607cc5758ae70d22128c5764863823a503a39ecd7f0bba00ec20e88c510921cf4065482180b6524c05188630bb220842188d6904e6193c48484d109ca138c6c48d9d1afe102448f49099042016ca498d6910c6028c6c5864f086217644848d9d09d235fc01d89730f3a35e2484c64f04e621c43cb8d7f09a6362420489089043218c329805b0146524c6d284e71ba220842758db89043193c04f85d9080600ec4388de309ae372c20c88211176231445f83a911d621248cd848f019619e46d4855727712eb6990922a96b31e5c3834b2fa64210724b3c4ed16d9247e36e91c90831242636e91a890e3100c688919f0831218e3298ddc90bb00840b4485980ae259a413c8710b691e3665f855519811cee413841c8ca7016ca4994950072028c2ef873b118a1074329473b8b32016c2ce865d08ce008400c809b0022109c01c80a30bbe212444080cb018e0a042da8113055a1cec0f1873d02d206c468a81f319f51cf642c8d8a8e77024c67a46538b32)) (q (ReplayFast.packedGroup 6 0x2e463ef87d70b124e1a44ec3d307aa2e42449c893113921be1ef886e95bf0f441ee8adeaa7b17749cf553b8e061fd41288385275654e6707814c95c309341218ae0aa6f196434d4b0d9ff643b4196905e960b1a542ea478d8f1a21e2580cb0516022c32582c385160954d638e8379294551d6121815728e954cea6e8c8aaa631f7c3eb87b4aa5f091c1ec94a2aa5b005401180eca7bb003c9ee552b87aa2e12954c7df0fae4aa2a94c20b09ce08123a3c0390e8d2d2e5a58b50983b0f4c60e5527900a0fdaa92c80107ed548e0b7834caa431bbc18c551f820a126aa51c8012945547602c951b806646f2a52c801294954661c594dcaa2f0954124824f1655198e33182ca982305c40b78c1097130f341ec83db17112d165a28243171d14be0b8852eaa2b20044028c88aa271c546f555118bc650daa16c3db28594bde12383d925ee53f2a87c66108c5543605780ad047d4d06185934098630894618550b82d60da2437c76b0aae071443755098ab247a49c1550791ee22d25a5c4a3169554162b681e0a93705bc38e949aaa07154427b55018c1e18faa7fc2851e9953f612383d907ed53ee2e285cb0d7553e60ab83d92973090c1fb88b1116a217c43694b890df07dc437922ca9ef05bc38e9424a9eb070c9b7418986ca0d8c0c491e6a9e71fe40ab94f18ab25392a76c7df0fca0c4ca768368a7ff0e449b9870327fd53be34687b2a9bb1fd412494dca9db08bc1e544c9899211442a354eb809205a2a74c5850419539e13b827b06c553761ef94dca9cb090c2d28911121e217c43494b9a9720662a6ec5590e0653742d254e38c1e18ea8ddc033237616d2713c6b51c4d253e1c1852e8f8315dc4a7452f849a055c1ec852e8e8f179414047438e8e1f043a154e18e361d12a6fc24915c15376488890f12b224943a087c72459536e2c28486a9af2564492870329ad53662698510a9a715d494a5425a84a1d02a65c18d06d1529e1cb8762a3d347a42d24eb39d66532ca69909091a301649da88d10105067e0cf94a6a9af1e7c3e38740a9ab019c24d54d386620d1482d54d1844a152aa67c55907ba474aa66c22f06d1141e38d8506a9973acc7ec435391360d4aa64c041083948de02c923728890dfe38e837f0e894cae9958198884f09340ab83d9084e066a8c6d18d0339531e3ce8799225d53162628524a98700cc2da8059237553060c68366a97f4f1443e544d8c1651328c4d1890e4552f612383dd128d23f647e88aea513161494453bb80724eeca0754bb807203249ddd3bb050152263b09488a88f1d84321419fa88e3cac1968f5e8337067c108819aa973085c0fb54b7969230e41c88c60a96b1494268851096030dcc58052b790024adaa59c551090d52c61cd8096a56f093495b54af966e055c5bb54ad8ae21ecaa55c1df079552a603891e6a3ef47dc0444883910618baa53d4471e7d529612694a387ee52867078744a93f1c0c0a641cd839a2092a4ec06f0a1e10faa4dc85f113625641a8819906621d02a4cc8330105525e3fa87030e81523e0088019012952263ac85f8a90f01940318368a90b467c906547984d608faa3bc0311e6d51d60cc821703e9519e09f8168a3a749ac8e988b8a46f48dc04154498292133a066c71d0e8903260668003019125860338960a88747dc4a2543d8136031a48ec91d0e89250e4ac8942a85b1c0c1c29116a83f0964102541d80ce10f2a00d44f08391ef613b87bc913f164c44f49738bc625ca765c2511d954fe62f2941ea7df00e4a1940a7813e029a5acc5e116b13b1e2ec8ec6a78700bca16538384924e0a77bc60f1ded3a9e0a58ea6939f09244e74d478aaa351a9dcc039050146e61f591b8a71700ec20e4ed78bb23b5a9bcc5d9283d4dbe1f393eea3b30f9c8ec4e598e6a39629abc2a926ad3c3e0208f0ea6430f5c9c5530584ba4dba94cc24725314b3612e9304a51715c494552bf8ae64afa20cc4030831253e132894e927f09cc49f48b9900e22e28bfc10522fd37f60d58dfca5834b049668a5d079e281a966c3d107ba2792960ca4914e20f5c4f352bb8bba251293bc09f0c9e0afa92bc5ef0eaa498a915c60f0c221fc2903c615289147ee2f893c8a3e315bc8f843518e3a0d422b4c569263547c626291b2a39331ec58a84a518cd46ce0ea854aa35701bc21d4efd8cc2119a77bc6590bda1752774c06b047d3b6e2548c5e9d970fcc8f686089d730964080823e9d673acc88383451fed3ace197832d20613aae14e82a3053e3952753c23504663a6e379831a9d2f1674082823e9d1b09340cc4e6b84ee103430f87749cb313549bc49cf8aaa16924e6c9cd139e1752719c24704a209345694e2b920a23ba713c6b30ba9382e2b28451267637fe2d48225045215343ef88869bef02e429f84649bd71f5c3ef87b29bcb096407092009aab096c8f14d47838a34b269fc24903ed34b612481f89a43091c9664cf58ffe053266cc5970b3231ec5cb85591901332e1a283311b512d8e2a98b62905b04cc74b48278dde1c5a0adcd2d02b6209c274833f1ccd209e2748db882b7056c69683390f270cd46d9455f9a6607bc6e8415b8c4633d46d6862302b634e402d84fb867e39120adc4d502b634b427d83391b9513ee0ad8d2d035613547288dcb065a209c719415b8c462b9c3c981ab0c4613ec0ad8ddd055e) (q (ReplayFast.packedGroup 6 0x16542c8846f08f63b3c6ad86cf814211222d6d4071b3612fc770803f19ba16542c885930b1e483420e8f010b5a16ac2ee8efb0d9e11bc23d8ecf1ab6111c46a88c911c610ac2568ebb023a184c28493d11a491b3e2c8858d0b26163c62d8c5d18b214ec2d385190a161b3caf444bf807e105c8ed84beac4338ac2ae44d98b22163c4148907097e3b8426c8eef2c3f07bc2ae44bf8b22164c09984beac3b3c0408e82d31ab5586e0a2802aac33231c9da561398be315c62e9611902e458aa03d6110b2a164c6f085eb2c323494b098ebb00b2501c21656158b2a163cb0a56139bc2586469296131c0601c420682770b2a16442c7937f117622f48c588eb11c612b408e8d5b0092586c015809b01621124767561b8b22164c0978145097e3b82b0cc0451bc216542c7937f117622f446388e3095a044c0d9808f2c2f16542c9805100ce10b475d5615a6fe481425656138542556a9efc2a127bd58462758ea0998b0a840198cc4838f461c05282c1038e207ab07c5892ba51136326844cac1b00bc04151bd806603b408991bc8ce71e642f08672ac172c3c62e84a518ad58261f6872b0fe1375e125807f1bad50ee05d943a887b01c421e56078c7218dc2ea5605902e1abc2d48229093d10f630f843cac07170c2dd8640ac031bcc18b46f596ee01fc59646f18dea1bc43f8553996922c3c03f8bdaa7e312cc902c8e5117d47d637586e90fe11b9612888012a720fea264c77d09911b0607e91f48a57201c12a83fb1162256438d874502e248141c8871b100e09542c783e109461b0424883fb116222b442f88f512363a3428393810dca14ac099805927e148161c89204abff1c9c39285d4960b1a1458255fd884a4da2afdc399254957e611b849ea6eb50ac8ca9418a40b4dd490291ce8a0f05c428355f7a40a5572afac45d094157ce40487b2abe319dc97280c8a68f008c232408986da4d1a043c0890002021aaf7c383084d57b632e8466abd7186c3f855e9a45618eaaf1d3a72bc53ace3158eb2abcf09dc17955d9abb22fa2af2c25107f1578e62383cd185557860c081beabbf01ac24c55dd82c60822aedc09300c2019c24f55d997be2f9c57b953b1799575e21c806b887e01ac44355d580ce024aab7c38f2add5286a5083faaba71a643dd55d18e221d8aae7c7112b9b161c3dd55cb84c21002ae4c3a72339571e31c86370ee957160c083a6ab87056c05155c18c2618faadfc3d116e556062fa84750d352f665ba8bd907ae2f0aa69cc8718820f745cc54c18bd656025a2c66d16892b861258ae0a9531de4a6952e38e6a530260dc61f295130262c492e286f30de460d8c0918a1306e1ba838f183530261be8c08ab7b320c63e8555173556ee3ff85a4ab73467c20a5041854e0ab482055b7a1720a8c83550b3a16644ac1519064ab6b004c00d8094ab67198c16a55b1856a56be44488b0978f2f1c5bc4c2f989e30bc1e78ba6978f2f1c1e78bceab5b005400e8094ab57128c54355a9833a569e90283f2a83b185c24a941cab4b0194abf55a38fbe1f94288822f0a9545568a690c7054641ea80dd0bb20da0a8c89c4fc9a2aa0a8c8654fb19faa3f94151901a9f533ec47d482a31f91433e8af908d0546433aad0c26724013d2e7a59587ab0e0abc15090ccab3f30e42488c5cab3b186414b5597ab2e5572acdd0ad1ec20a8482f51a1979a2f9c1c88b369e9f1d848d04f09a49a2f8a5dfcf13054e3c221bccbef179e0de45df4f3d9e9e41a4acd8f3c9e9f5674acd829f1e9d56767b682a1216d566e15582a52089410e905922524ed3e2682190d1211e0a847c45043a0863cf41518f4ea0870abc821559997ba2f8c2518be4ab2f2524aa8559584aa09245ba559396962d4aaacd55918bd4fce05493f29e973d2c79c82a31f0956467d282a11f5d563e15582a1217156361529046ab173c241518f12ab133e941548f9aab0f42241549040ab0b05f493355838bce4242abdc7610c79410e82282a9211d40fe02b8059207d3d3623b87b29e77410c7a68f3b1e5a0a9c7994f4daaf60ab414f8f4caaf755ec7b55043ab060ac415282ab2085560eac190390552419aac1c2af054242d2ac0c5e30bba423a8a9c5df0bca17ac8a9557f8c32479aabec61905da479aabdc2a31e8955e62b881e0aaef41f481e82a91e6d55d67ab82a31e8155ceab98f791e6a0a8c7a35573aae641dc154903aaae70a8415790c2aae3234c225556f8c565502ab6c5ed0c7d559e1e79566a13b2f4c5bd83cf1791414661c838d169140d682882a9055e40d2828d051054242728fbc945006a47daab5c03d1e3d55a62f593baa5cf193c04f92e7018d2d162f1915696672ccc5a2556783864be2a6cd4d90a49545e12683912ab92d16a8b8b44aa832004aa083faaacb09541268b509a432e646908c24aac7095412689d2aac307142aa8d3eaaa73104aa98c42aabf177c9dd555d900a0feaaadc5eb273d55662518c56aaaf304caaacc150946303aaa9c4a31875250e4a186c6aaa32014363554f88a2126aaa6c8050d8e2524940554b844e08dc0964b33aa2e09341238b3298db038c24044c7898e149229ac76b038a155c29a482798da32121a8c5f3104d085e1a88217076d55262b687b2aa8f15f42435545894a30eaaa1c7032a83383c3a1553f9c1e525a9c3c05f051946360b8918d0299) (ReplayFast.packedGroup 6 0x14249e994590b8a114424b8cbb099e052428f80130121183638081f31cc902ae22780ab08f211d4235860c8ce735342238d128c1b183421544478b2a163c223460d8b22163c27584d30c1a23bc25e8d491da63afc6c3813d03de2364483855c8c1b16442c789050c1a3534695855d03e234f2306c90511ae16442c7813d1d86587c6c140ab889e10ac2c8858f0156355c306813d1d9a11a477584eb09a6365476e81ef2c4212f2306c60d085502ae21580ab0c1b2364414860c8157113c2368ecd0156354a2b3c8e51195113e2c7821f0a263172223c11d0959068601d87710279051636587f0815716542c880a90cae113a001c0030856051422385d70342138c36180ab1b9e0abc2da887d10f6466c411862f0b5e19cc739450b91c62352223c1450856111c00144ab90221b5a223c1a10d86142c2fa85f10b7216542c786cf08ee11b425588e1118e462c25f84471a123a9476193d10ace142475f484b8d5e576a367c6c30d9d1f3e0338094834317d46ed84eb03411f2609380968e0316442c7855c8c1b12f42698edc8a1717d42f885950b1e18346ed8d310d8612ac47088e72316241c09e8dc30d9e11a42858dce8d9f16542c796128cdf011caea460d8bae14ec2fa83411cfd14ee2ca858f0d8612ac47188e9126a24bc33a86770b5e1c0c31644d983de2e4a224c9332301051600185f11baa10ac1a08e788007000c21581451b6d086e0f784d71af905161a08e64815716542c786c30956239c483850a800710ac2eb80ab028a000c20a88bb0a7622ec45e88c711c612fc10d8edd1d6e142426d82d1843e11f42288220843716542c786c30955000e2eb85950b22105445d88c7231612fc10d813d0892000c0548d5b09b20d14380834105a2382226dc5910b2631c226cc2d31a61086e2c8858f043636f4756937f1182241c2ad879b1cd1086e2eb84db0c1a136410d80411ab60b4c6a4421b84363722306c5910b1e370c761937f1182241c2ad879b1cd9136e2eb80bd0076356c26d84d90a1211fc10f44db9b920d0473744d98b22164c284821f0442114463842218b2a164c632421f8b2631620a2c42b0bae051410dc4bd1052230420a4145828a13446e441458156188c21585f9028a1544b0a86970bae010420e88c5110219b43e4821504421f1434a85b502420d0442589250f46318a0a2c5d70082356c20e88bb23160d0409e8e6d08de1644737853918b504f62ca85910d9d02ae2158145121217b468c8cdb0156347c675804109b2343426d834519c902ae2a888bd11c622ec8c585bb0bae16542c780351ab633bc22384ad095604740558d311b924f546e140ab8bae02ac03c939e81570d1445d85d7006a230449188c5107a1834426833b010a0a84197889104421f3c17288a70b26231c2ca842d068209bc8c584470bae356c8c384030f92086c10f83b70cde04f400680ab0c9e0af2337c7cf0f9a257448c866e8c1b175c306884d80fe4e7a306c9590b26231c2ca842d006a20f43e787cd06760214150860d0cdd1c066a484d71a5519be13785d708061c04439866f0f9a1f1442647018b661c044b94cef8b7616542c88cef2c2a04746ab8d25089202a46a9c2cd1c3534662eb89451a3e33ac020920c99b723044838cdb0a16373c1a08e7299b716442c78eeb0ab61e6c73f49098bae34644848ee7128a3374460811d120e354c28582d31de924262eb80351ab6134476c4145885605142eb85950b2624240288067082a22ec46088c711d6241c21684bd0a163aa475684db19b524266cd8cdb008a242266dccdb1ac20d0c6d84cdb86820d146bb41459b36175c67780411ab64dfc45d918b118e37842f68edd1c0605140d0c3451b29051666d85c10b7e16542c8858d008a0514015809b08923b3405c80b50342023a701c5950b260144033842d1d6d378667783451b1e175c0208d5b09ae3b62677ccef1ba9366e08985d719b9356e20e91db097934967758d571d9a4f5476e4cef8bda376a66ec5950b1e12b490284148b5b4c5c6be45a78686399225ec6dd0b22164c25e45678b22164c36e850b1c5612f2285c5910b1e142a29dc6dd0b22164c47584bc8123099c04844d98b22164c36e84d92419142e3cb855a89b3476c25e442b8856397ca038d9b0672378223dc0ad0162221a215c42b1d42501c6cd847b1a4a142c77d853b11c2239c8c5856709b2356a2b3c4b71e02111c767846d17b60abc6f044478b2a164432684468a77142c77d847b1a4a16542c784ab095a1b0cb0e450b8b2a163c28588cb11ca1d8425586bd0c85142e2158ea10be2164c3b092630c82380c30991c11d7511ee23d88e1118e585c2158ea1008e33ba25fc5950b264f5a23dc5950b1e12b4089929c8857501c6cd803f0b2a163c21585d7083a22f447184ab0d7a11ec77d8de1288e0ce472f447b8b1e1654a038d9b007e10ac2eb841d117a238c25681131bc20ce472f939f055e4a74692442ba80e366c01f85910b1e10ac77784171182241c2ae81f11d0110aea038d9b097e3b8466e85950b22164c2c785ad117622f4463918b11c612ac35e847b1e021b0c77d850b08563aec2848c730aca31c2215c5950b2610ac2fd863e8a1716442c685930b1e316c62e8c590a76169c28c95e888f733742c8858d0b26163c23d8c5b18ba316429d85670b4e142ca9b87f088f7))))) (q (q (q (ReplayFast.packedGroup 6 0x166c2cc863f2742170c2e285fb0c2a044c2338dfb018e008402f8841099e51b440f887309763b523c5c5990b3a2d6a353c5e909d23bc2303c6071d2a1a9c2758d8a8d4f0cfc73a46079a9e00e42f5939c838f353c48f8ef10bd224dc76281c729263854230c11d2775071ea498e15013e24242f488f9007209bc66a859b0b1a16740d582a11bf6042c757840519323a5408e846108d6210c0638eed1082193c97392272086071c43987990f221e2c18686a70c0e2292230c615292638542cc859d28ba1184776801923ce0b5c8214c99a926385404f85e90072251a624d325128924de48f8ef10bd2353c01c80a1126e06ac1508dfb0c2a31244a38e949893110c03a8d4f0be2047411e822d0c7e1b440968483161d24de0508039050221fc4238936923f23e448f4b5b88d6516a47cc59b0b3a015c02c88f8923f353c5ad8ec52926385404f896d1d2a137476a8409123d2d6e6a78407014225b474a891f9086241448f4843807209bc4128843126d25b601c85eb128f25144628849126d24d6245937f1176231c8c58b671bf6185403291e727e60b9c70a491f89ea362a48cd57126fd24160998131120906ae05182ad055e0a8c7298d152b8606ac77883451b16016c48f8d4e92131b7c36e89059c6a520c76a48ef8ff60e144a388b129ae22ba476c6dd0985239e2fa93ca91cb11b402580ec9133177c15785b525aa502210bc37306161c743b6821712aa525a10bc8991146085a470cc1b021e10f2389c7130e16175235bc3ef0d6e1fc2284c25901be082a110c68d0dad000e28480030441236630984388b4f07742d348cd8e021e7a426d32d0f41142600185950b1e31a226dc7a125865492223c7ad0da61f3210fcb9902ae2d4210ac509093d000e26d800283430b34a2a4003843e111c0018215098a068210ac451043e08523e6c5f30d351f161cb8d548ab712fc2ea845b0a99000e2ad821f0b26163c2c88cbb0006326c22884d50341156e10f85930b1e16442ad8cba89b71394001421f8a26136c705821e8ee3077c3c283c68e5b0e6c371470192da22dc1fc46cf8c264f42339c5f30bde1b5a306c6b50866127a2d6c39b060d169e0ec802a8abb1abca80454f84b2480229dd3470ba9143e24c849b0fca142611b8510897b08c42a7442b8ef2153a187c49909361f7c99441a18a8e15243ef932e8123077c95840038a7606842ca85930b1e02441878003196632e4262856d287d000e2ae85170a2a000c0d0853b061e02442c794c50856221c24c8231081a1524287856d159910ae187853b298a02440d0858f0fbe151c2b5856d19590c3e29d8446812314ec2c8858f18f614ec2ca858f18d2000c0d0853b0aba163c0488887093208c420685090a1e15242b58a9c8123000c0d0855d0f12024421585910b1a1f5c3ef87ed0d5e145426295e90a8e3b2476c84e30ad612f474c9537061e3bd22aec5930b1e14ec639455b8ad6326a29dc5130a76158c2c885930aee326229dc51309b6068411093331bfd088628982208a1f12644438509086608c42a784bf8efa1e042ea421b8d5e221a0d0c1a10a26086c10ac58f18b906862c785930342086c64d41a18122086c0d093890f9a08543e285931892147428f8c9f097e2d6a10dc5950b26143c10d845118c9143e10d85130b1e11442ca8c688437086c26d44bf8722528222bc5e72715111e2c7859118f50b46082849e834316442c9858f03420b4422385771975111e2ca85930b1e15942288cb285a306842c885930b1e326c2b18c98843716442c7851318f506860d0821b034216442c7857718f5068628982d10856000c0d084570ad614fc29e840f0b2a16342c784e70a2e14542b7853b097a23b441488e31182111c35e855b0aba331c54e84b1097e143a2aec457085614ec25e8829118246622adc42b0a7612f441488c109ce02442ad8456888f0244001842b0b1e2a04223855ba332363a223c63b29c612fc223453b8ade145428b84e705a210ac22b85e70a7e14f429c81a1081e02440018ed91b0e00fc2ad853b0c76538c223c613088d14ee207855b19a6163429d850f8226143a2adc58f150212fa287c6af088e143c3f8453b8d7a16542c7841d240a12c2168c56b05a1143e40c850f092e51e222bc4e309ce115c6be44bf8c221cb42ea44578b4e10aa227c6130c81111eafc94b48343068422b845b05a316542c785131925086e2c8858f0a26328a0d0c5950b22163c2898cb508a6328a048c42b0122176c29d413d85ce306a055c2f71835024621580ab0122176c74e84151176231c47584bf097a3adc76e850909b61344168409185a6113c055809108fe10ac0d08d411d1604f446c8829097a134474741a1889e02ac048847f0856176c20a88bb11d612f40d084d11a9106860d084d11d7d0246227842b0bb616442c7846f0436105445d88c1118e241c25f80911d5a35142ae81f31cd1024621585db082a22ec47584bd117a238c237844719ae19cc0488ed2888f163c21585db082a230448385910ab61e6c69e85db082a22ec47584bd19ba047467c8cc9012239ba10dc42b089e02ac23785910b1e3504749860d1d0e16b467f844711c2239c4758907097a157410d8e8e8c1b12fc46689070c1916b62378e93199a16442c780911d1e12f447789050aba07bc2d6409180ce16442c685930b1e) (ReplayFast.packedGroup 6 0x1034208942729ee2ab4a018a3a9cff0e045124e798932272a55ec40d081e128ca8f8a7a94af0f746644a2d87c20f9c4cb8a2c81232af40488a569ceb1a7c3508e73954e37245164e6f8b062722736c57b140907de12381c503ed1e863b587fb0f4135d611a87f08dc301042f58d750dc139a6395836291a7122c9c588d3283139960e983c29cc70c045304e5f806617948da82809ca71fe4a844e35ac3222ea715c5eb050138a62f18675233e251270dd44301093856126838d2ab910ae2158abc9c13182c9c34e038fba1ed26ffc68d0816103c2c1847c8857103c208842a9bf710342078db4932f0bdc4cb4db18ade36c26f0cd1f1a31376e1ae829a937f274404889be9bab56241579590947f1034208816f02e2268e51f9403156126464c89403134537467c48f4b0f3a55ca4fbc25b0801265e17a899693c7278ca0189f69b9f1034208940313ee0e541cb89b3140a29be3fe8a678c56375a4cbc2f91b92299c53784a7132d0f5e1eb939a9b931ae4206840f021e12826e1c22f044e08226dec40d081e1abc2504db781d612126dac6af093136c60ea93449b3719b423e4b7996f22faa6cac25726e1363e10681e09b17405c83c8345229d1ebe3d783411a311ebe3d78fdd06563f3a3d7c329068641723d5c7af0f561fc26c3d205095d360ea678b7696f32de4a678bf09afb0e5492f4217978a085c5f44d7789462f726b2c3d1273535862b884669ab72024ae847298c361ca49e8465b8a8213da32cc6590cb61fc26abc6970d0e17526a9c5bb28411c3e8a994c120fe176483e47098e121c3c2ea4c2187be30826a7c80f281935367ec832920b5352601d8d458bba180ca004d4188de4f2a4a0c9410d8d34f639a94ca975b2eb495d4d3184c25782695c0190022024a692c5c50b7a18ea68fc32f06820d147f94d199a320cb419f90fc9a3340641938ff89a2b1cacafd4d1387be1c0c3d34d0d83860f5c0fc4d098d5e10d424f472d902a1cb267fc37725e133e615794c297072e2444e8b8299df03ac1054ceb82260c1a672c30b21d933762cd92da99b71bcc18e4cd78b7a1a6a66ad17928f907660ec84cb0a91334e17591e6999b0114b0d4cc98ff607142ab92f8998f1cbc65dc3a706cd32e61e7928303864d8265ac77b24252d96350828516ca0b82659c0570bba50da10bc3d5042d1f1640a87c4993f07542ba91dd05a6082a64cc5890f752d96449834e96b70e3c8e74b138b86172c18d8188939327244e3802a95db066c56dc24d261d24de32e8464818b00ec20e9323018924d613c82d4923f11fcaf68486921317ac2ef911c920b1774ac1411b8236032247cc5c90b8218f2452c5cf0b821a6a421c2792bcd20be3958364889f17c42274791a5e608123c5c78b1cc636d23c5cdb507d60fb46b28e288d4f00dc0f680ca8c5f17948da87468973180c31741c78eaa49f20d5c24d04a22b6a0bac18107da1fc41b483bf1d4d042e3278678800300046e8400584e6027c40f40018216028c0e38e95000a3abc42a8d150b6a21f48cd841b0bbe06ac0ba8aed1d8a165c2ce93790002216477684a9094e11e46494005821606ac0518175038e3a545768ec5096e3bb400294328217042c0ba85970b3a181c75784b91a2a049c9d046078b36167446c44b982ea071c74a8aed1d8a122c085859d18d605d40e38e9515da3b1424585970b3a31a40e38e95097217c408584a910b237ec25dc6150c7d12e60e386a71d29042e08585e50bbe3bb436880a282171af40ba81c71d2a2bb4762810b0002028c25c8d1500660a0443e919b0da2469c77644b9838e3a540ba810b15da3b142ce88551d5e122c5ee400182ea071c74a8aed1d8a140431789291262231c44082810b6a000468a885516ca3aba085c1ab0da2071c74a81750d7a2bb4762804b1dda193433a8933118e462c0858d1510aa049c7578093091601945b38dfa8217071c74a817515da3b142cd859d054237ec0858eaf09164fcc30341c782ea17ac0e38d1509721af425d8945117e466c3688eed234a181e1668e14897712e435e81c71a2a17ac05181ab0a024fdc2da44b9838e34542f5939f03560a841558dfb1ca618548ef8ef1068239d20e3c5eb0082071c0d5939c838f05d4093859d0bd601040ba85970b32071c762949311e23854776841d117e466c9d191a4838f16744b089351d5d05d66a781c71a2a05d474a85eb0b3a00e430381ab12c23abc25c811309761e2c31f85ed0bde3bb47788419118a0d14197833b1092362c71a8e53019201140d8814303c605a23c5cd4f0072181c0d581751d2a071c68a859d12c23abc2f584b9097618546fd829f288e394a25dc1131a9e1af425d86d11dd912ee20c9453118a3b144249493281e385225cce951a9e165c2cc859d2c1612ec20e8487118a57b425c8849287905d62ce81c71a2a353c01c86070356258475791fb02ea12ee6a78ec50142122c24184b9018e21048c593f3059e385225cc5970b3a044c36893a082eb071c68a8d4f0072181c0d580470b3a2584757840504de165c2cc844329261e2c70a8eed013e179432784bb0d7a4694499893b230e211c16080c70196044c0e18b13012647240288773103e14dc482830d02ea12e441788fe8977524c70a878b1dda193c2f28d4f013e071c68a80390c0e06ac2f8859d12c23abc202826f0b2e)) (q (ReplayFast.packedGroup 6 0x9ec2e085c921f243ec368863c93ab089c8f149d19eae0eac7ae49cd836255ca4e5c27b1a3241ea4e2d0c720f60a847be49559a3e3f4a3dfc1df12a91e9e40685a88f4b1e9c3df87a487970c441e540cd8ffe03324dfd29100ea0ad24ddc20301624aaa4dccc871732155c63d49b78c06177c1518630935300fc4d449b3807e04cc4d4d21b0839268e023809293371feca3483f4932f0f6c5d54991802e1dfc3c1960693171a3c36b49878542397a4abc249048e0914585495584f609e43c283ca90eb091c122899490c315643d145c7831a1cd4a5a44118bda1a6a207c24d2bee3a32206c5e708390bf61cd89f6802f005c28e8a8305fa2af42e3430584b254a217eca8b0822284c207830510c2005c2068a35133645fc17e8a7b145603f4354828505ca2244447889b115a1c8c4858a7d0a322a0a182ca61060a266a3b4cf511e5a0cbc7a144118226005c2e38768881f005c2078397081a1044a01895515160c0c530824d10c221d4458885f12ae06740b88a7c92af266c03f8a1290eb298443091cf0ed2005a207ca8b10ea0c0c00b89570ba249b46e49245081d255e92282371b7a103e50989c5081e01fc4cd440f90c210342078f651ece122c53d486190c225564e288758a42005a132c26523c5218643a926d06d6005c4308a61102a284c1bd91e3044e174451a4875932e21861c68a128f8f1f7c3db47698a3a2a0a3b3c8151aa91d061ee924c8d3b0f840e293f48ba31cac1b345cd806a386a2dfc7690ece21d2287c77b24a1136e166936c88570934aae440b82ae558200bc017151902462c184f6802f024400b8dff14ed005e2068411002e16fc541840f0a1e10ac9d04017802e024454c840b081e160c26d45bf802e144c53e4017802e16fc28f8a828b7f171c04880170a3e29dc6ff8a8308572af4545414d901a48ca014c7ff139d009693a95ba803f13b41064017829a02442158029003e00942058017081e272426dc69908f910ae0a680910052007c01280171cdd05360b8838b0e3602440a68a6110020934297842b261a0e2c42f895903320d0c3a0442b849a20041c5840b08220fdc39e88b1116a054c4ac89130e821bf427b85510b0e15e493589fc829b02442e88029029a096c2c3842b0412370c10681d3063627dc1f8899709b60b4c974442b812205342c384ed0855136e936947c88571744014880f0f6e1dec18d87dd0f7627dc1f8899705a649b466a414d81220bfc0a68157131610ac4fe921706020e8c4ef8dcf140110ae0ab84a9094a27cc500414d85fe053400b802902d205c41c58593081610440cc885f10c224444ae84db085656ec67a85510dfa13da215c2ff029a27ac51689a91ce64cac0e081c50855136e1349214829b090c125898a81232a540a68091151a145c74040918f8e053428b851f01222a3426d8957124a16fc2e3c99b094a12a46fd8a8a8b7f1fe4205840d081e547c53b80e318da11fc33686910aa21614689937689b7525c1c48a1281230f9c5658ab113461fd42c984db01222554a4b8389143d136e565840d1cea1aa45638aa722fe26a4a9d8e628123103c208891b27521dac048414d8f8e0f9c2e885bf0b9a171c4db814d13b626ec3fa949712aa136c4ea8513139a164c34e891b275226e234ec6a10d52272a26dc9bb292e25543fa83e7081a103c2c794dd136636c44e8876b12361a743548e78829b26dc2e885bf0e2e102c2068411137e05345308a8d0fea1c0c26d824f130e36c44c884f702a628eca1385530b4a45648a8891110be25640cd87431c6a4aea4c8c301049e1c0c3fa840d082215442d2891112b2526c67a82ff13222ad4a0184a91485261e3fa80290816005c208816913c613dca4b855126f9136e4df85d10b7e1c5c014840b002e104426d816913fa27bc27b44db829a298426d824b05fe266a26dc14d14c22a3438187f5136e17442df871709b615ec54f44db8816104427b81532712268c51f9424829b26fc4db85d10b7e1c5c1ed93731162217c0a68987140905369b988b112b21fec381814d09b526fe2e885bf0e2e2a3400b802903c605a40ab83df0e0640624dbce8b144a0e2c4db49b98ed626fa3e3ca090f8e45a44cb89b9071628ba3e3ca090ba216fc38b87c713b628bc4cb87fb1d1d261e6d88ab715822b2c2a991d28f8f28242e885bf0e2e1fd43818e9307b61f1c38d953b029a4ffc4c3895f116e53f445c89b313aa15ec4ec8b488f8f17442df85cd0b8e136c4e685131b36275226dc3db0e061fd4205840d081e10449ff8e6d049a1c643e389e311de136c336855109ee054c39e816b0a2236dc54c4a098a3e28245468e7f1d27265c5154e7f9506366e1ed840b081e09548e988ef0aa2366c53b4a09941228bc73f899694130e141c4899714113a3e9b988b1116a217c4898e6d140a2adc6d88acb263a2b02736c0290816005c20881e329f205a4a814ab78816104473684f70a26054c55b81711d1926ee2e885bf0b9a171c20684110e361c744e6940313753a2e1c3838913b537ee6fd8a7a93e737ec4f94e878a5a4e0254fc585153d268e20684110e361c744d149ef8aee27ba740c71b14f92766205840f13b139ce07980f11ce526fe2078411137d2646206841113212ad62548ab493b3038c23f49cb939637ec4ec49e3881a104438d871d13c52ab6075820c9477) (q (ReplayFast.packedGroup 6 0x9ec13b86c7000618ac9d4883f060e1c640b5944b06d2291202ec10312fe283c5068a210ff6091c94c876d03861a8465c819f116a22b445782bb0aae237c44788a3124a285450d93211c16229450b866d0b2a03f49b784930d8255343cf93a900ba176c1a54449831606540f192c10aa211243b688ff033e283a47fc55103c6065408185c104ee09e43b28565114a19b46a089af217a41c48708a6d14d20b6c15187f71281229608182d704f23ac416a47658b8209dc2e4827914fa229416a8127140a55ca224c551032a078c9608a4914b24a0c45a88ab1256294c2b28a4c831706540f192c1031629245069299116a22ac22487651256294c2b283030f7f09dc13c8a092a5a55cc36882d4889328342e082770b9211220c5c1950b8209dc2e48537141e1efc435818b089315449cb8a09089255ca0c5ca0f03161d92435c19504f202f416a869114c51efe0ca830310e91d9613b90c120ea4e5c1508a091eed062e0e18d0d10ce23ec9468a6910d6062c0f1810304ee159418189952a5a03c40908fad05423e7a29bc277033e15449cb8a09142255cc2e085c908931474320436f84ee09e416a86d10d2255cc50a419fa53222bc49287fb038609e46b28a7b25f1031e0ca810304f609e43df83c50786067c3b287d3038208940e9836f14e2289c5238ac3140e0dd41238285018e11244e18536889323fc481889b116e1c8c8e783fb15722b34400851915a1031e081836f144e067c5238285032a29c413d82790786074c50383a9018e0f6422449c38aa215542d48acc889309dc13c90992076431490f85e5230e1122063c3a906de289c0cf8a4704f2110c0818285032a09dc16989c3213240ec7d6921f244a031a4e1c36f04f609e41e181d3140e06541ec8a70818f00e40638aa286df065413d82790786074c1b789c307b6279a4e6c03b2779270e1ef836e818f040c16b827704f21a441838113281e031c050909a86df065408189c306de0a144f149c384f609e41e181d3078a1d940cf87bf146628e44e189e086df09dc81d827b2146067c0ca89e306de0cbc19690ad218e3f8c1ce839f0eae27324f1c27b04f20f0c0e983c50eca1efc5078a1b13ba270e1238557199229ec96349af848e4b1a0cac2ff0329255618590a2909b09ec13b8a8c833f09ec13b8279078a0f0c3ee94cc832b270c5308301032a26bc2548ace832b2a7c53b83011386298442689ab032a2afc3df8a59033e23e44aa419f84f61cb44eb807f070e0f547ac8a3f061629020cac253020603c42c7827b0b8209dc2e489550c7a1cb44eb807f070e06547a28e69050a29020cac9d70b92170431e810307ce09ec013801523be0e5c0cf8a4102a605a40b7819513c6072c52c495584f609e451483d507be296473289fe909b2a7c53b89c314c212a455289a5109a2a2c514484d8aa61dac08186a10ff20c0413d80270b82172413c80150c4618f439689851516093c4ce89410cda0b5405e80eb131205a40e2815712aa21324a0c94126a52a964e18a6114ee2a7c2548aa5154e15ac4ce4aa784ee2a2c9894aa58aa215644c4899d01d6096c9774a9f8602270c5308a99931a12a45104a958aa2154c50d8a1503aa33ba53dc66d292929de18085d304f600742e08015011e1cb454388f90e2e29ec5138a230e0629dc8b781b1139529ee2e085d30e2e09ec8b78a7b03622b447598ace94f7040c13d827722de06c43d791550e06347c53d8a44951b0e5c7344a8784f609dc6be4a8384ee09e484c82a1209529ee142903a93872a4453d8301138617042e48a09140a28a253dc30110362a0c53d80eb142929ee13c82d5241e22924e1c9c3142129de13d827907aa0f7c5068e6513b9270e28e8a770ba6170438b8a8b00fe09ec3d789c3036a485a53bc301242e174c13d85c104f22a1c97d872d11f21c5c1ea83df0f5e06c453d8e6514ed2a1e28e8a86951709ec13c83d507be264c7328988950f00542e9827b004e170438b87af07aa05a44f18a4a95074c1c53ec5c10b9e09e434d952d05a929de081827713fe280c53b89e093a309ec13c89d094f7040c13b8a5914b628c453bc62b29fd29865668a6104f609e41ea83df14aa39944fd4a61943a269c00e8277002a0c045628a7714863d1c047872d159223e431590c29487269c53b8a1d020609ec00e8277002a0a145308a3d14863cd253bca1d0b82172403a807f1452274c396863c94c32874081827b003a09dc00a8285053e0a8451e8a3f148735f40474a3f8b8217245148f61072e18f251dc37524be28f2514c2772ae5040e51482f9020528d63fd939b258a29543df8aba8443202c1104a0193f60f3c52a499f932a264c1e78988820728d40818a29140228ec4cf8aa5094e269a51dc103145228044d58aa9094a2b124cfc4a90946267a51ac2f7145128be85b913113330a8c8344949aaa22524a3548438906138c2404103945229d44cc810310861f5c9434a2d84a25572515c57f22e526665148a75140228ac53c8999094e2a1a515c27704f21ac440b82f304524a12512cdd52b163c1a50fcfab1f3a0a847854a138a3a058c1d34a09803a00540494a058a3a18f2500c10f0d72210a4fec2a31f8527ce19681f4926b03ac348893493df452483a832f21ed27ae0a983311395278e13d82791cc9277e34c80eb1269276e047957293b3) (ReplayFast.packedGroup 6 0x9ec13c805d24ca292a249c27b04ee473c5ad836b1cd2296a1a5c69911490b062ab9354833f1c6c0b89190818f0f340634195a4fe57944d3411b8b26164455540c786da339202ec05d018e0654081826d02360b041a58a0f144e283449587fb060622943b68a210cda1a842499299048e067c45688af2a9a000c45193a9124a17fc3cf85db0ad1124e5138195141e240c50e84ff04aa4b1a0cfc557033d0d2e160811b00ba031c0ca834b03c64b0454883030926297a29bc8d727e5124e452866d01c6110c24985370c4a29640cf85510aae48cc23f8abf0fa6134c2a34625a53222bc49288ad1146091c3fd810304da1a84aa686290c4a292c0cf85570ad3101c3b6932125961e7c36f865725a64f3a29bd299115e249445688a3048e1fec203810304da29545628a350eda4c8496586a12a9a155c3cf86df0cae4f3c314862525a5124e94c88af124a1fec13c88610ab21dac3b68a5914a6128c4a9856b21c50d2e54880c7032a0d2c1ed88de8697046c16080c7032a0c0c452866d13d20d2c4c084931492294c52a876b04aa250496344938b821724716876d06062294336801d04ee0054ab9809514be124c963855102c64962249c25515011126ab18a6b049e2702160c11b032a040c16b8307126a27a454881950582297a1fac4e91ef90b060ca8875018e040c16b8307023624d41fa82790d220b5405e92c100ba4a6466488b5109e11244c980f102422a0c32b80a9279e22341604449a53222b445188b5109e21b4664819510ea101c081826d033e070c29b9321259615640fa80a9279e269c09888d701e2048403e807910490fd60ca92c1141e289c50689dd033e14dc2ac8a1c8237285408d80c708920c0c1fa849288932a8c0ca85690892298a2b4c10305ae0c1c5318a9b0ad22a7494b87be8ad3154c926411b8236124e0ca8a628237031c08d8a1507eb065408182d7060e09e42e085cf0d360b5406f92c10eca06549608aa3149a2a744f68559033d046e55180c70606285413c87fb02360b5405e952d03c615a424983d107ea22d44278a9d07a21e8c926411b818e0c0c169811a86df27f47cf411b803a0054224809306dd0176063805d023623fc0ca92c11302040c16b896a9303097400e85c10b9e09e406f830305aa1a6c2bf8a2b24b248d4096496ba52e0c1a47fc8ff1207099c00e85c10b9e09e400a830313d2037c16a869b1456147c04a812c91ff065408182d7060e27a400b8a090ba617042e782770b9224d42b4853b217a41c47ba82a11429062e38c950a8237031c08d88ff03162b341e88a54831723fc0ca92c102060b5c0c5855112060c1c28481d5079a250652e855314a5240e0ca92c1126a11264a08aa2831723fc0ca92c104f2240c49a818b05aa11244a0c3d11499062e55183d10315240e47f819502060b5c1838195258217042e7827901be0b5434d834b12060f6c52e490387a2240c561492b944e0f445064903900e09543b992a711f624342d248ff832a29c446fc3d514910d2e0ea85730a11046e02e80c7032a046c53889e7149229ac46f810305ae15442a98a6914c6075449a834a91bf065453887f90eda283c08182d704ee09e446f82d50cda4e6c4b588ab254e29a40ea856f218241d428482a3060e1b448a348df81d6298a08dc11b152111263488aa28237065402e87fb07ea22d4457884f124a112427f811b017a27a407580df0f462a72435c27726111e8e2a88103004e007401180150aa6095454d899d03aa03c4090807f1392165612b95dc823701744f4827905aa065402e87fb07ea22bc492844909fe1544458888904f617042e7827722f208342ca83030a121a6c08d836106d21cac47c957303620e9a08dc1d50226040c13b83810f460a1481d90bd1f5a00e423589bf2176177c08d47a3947a154c51c4595841a09e416a819502060b5c00e8277002a0c1c368957302c6023a27fc10305ae277450e8a95142a096449a830687eb09ec13b83f907ea49fc126836b143a28ec4e944498ff60174063827908921e8c33682d5249a27ec0758a9c8927062c4f24449832a040c16b876b0eda294c4f281d5149a24d42b9834ba7260c1a0c5c0eb14990176063819503c64b04548805d0316070c524931114a9062e0ca80c703c64b04548805d031622d44b5929914d60d2c3fc82490ab247a20c5c195018e078c9608a9100ba21b40c588a3115a259494c834b84f22924535876d0ff24e0c53d8860831722ac4368195018e078c9608a9100ba040c16b85c10b9e09b413b8279031626045078a4914d64c84965855927060ae469f892b017a21ac01b813114d20b54183869b14da044c251940f14ca2104228881f050e42f20c5c86d04f609e494c88af124a062c52a8559270634fc05e815305aa19b4a2b86fd1a3e27ac82a418b833e1564540405d9522065406381e32582040c0c5844900ba1d94452866d0926155c1a58a531492296470582470d42553452784a70c56264ca258a5a8927040c16b85c104ee172486090750546451c183944b0c790d2e52f855703861db433681030ff6091c94c88b5115a22bc45988a3124a249c99092cb0f3e13fc14282db05b2124c1a58e0b157d13fe13b832f2075124e46f87fb020609ec13b828505b60b641a58a41155234f42ca936f09262acc27f93a88697040c3fd83e705ae)))) (q (q (ReplayFast.packedGroup 6 0x9c13b801514b207d45188d3d150e21345288169137a296c38d81710f5e055c3fe86fd284907d602e827b04f249941808a5901ea283490b836b02060a148ec889111361c8c2898a50832b0c9c7ef40f98c56274207ac27b04f2017493280f50512065417f80f504f609e402e926501f212a44c983d3131103e607c80f504f609e402e926514b20f4c4ff419581f218a407a827b04f20174932819505aa1a640fa83cf1499065613d827900ba499407a8a0101f206541e78a5903f212a44cf41f984f609e402e926501c629320cac27b04f2017493280f5140203e40fc89fe81f303e407a856904f609e402e926502060c04181899f032a28041a589e513ba0eac1428375121622c4456889b111e0d3c3e5860886970f3c525419584f2017418080f504f649941db40f981ea09ec13c805d24ca03e41a5819506020ede4f383d314910d2e07a827b04f20174932828994aa0f4c4fd419581f203d413d827900ba49940ca828907a62962144c0f901ea09ec13c805d24ca0a2416e899f0bfe0eda16ec10305ae33aa144c0f9032a03d413d827900ba499417f84a904330f4c4c9419584f609dc4f389e113fe2a1c42682ff1a7a200c4ee89b11406262453389f481f303d413d827900ba49941f88a0101f206544ff81f505aa07e625489ed01c6267a0fac69913d906561ec80f481f3017434783f104f609dc07c89e113ba1efc248836b071e39a450140f984f2017434780f504f649941f883cf146228343df8445092503d613d827900ba49940fc844901ea28c44f080f91466201c0ca880b0d1e0b5405e95670aa215543dc87791471065602e834b146d03e617f8301131e12a452040f5889218942b4827b04f20174932828913ca065407a8a4905fe0c043b240f584f609e402e9265020603d41428a0c81eb09ec13c805d24ca040c93f82dd116a293410c80f101f203d443681f4832b09ec13c805d24ca27942248569020609dc3e186a10d520b6c52c8a4f06021a3c1818a4905aa065405e952d116a21b44a98d47217a1144529428984f609dc1448954876f0bfc53142dda4fe47b417242898ad2040c15d84490b1e01743c483e704f609b416d82890616415434d8679100e49fc45683b705ba070c1da869912fa246c87d871f0bca46a21dbd27f115a228c0818289050a01741db876f0eda1e8e34c8a148edb09ec82a805d0f1209b487d85e512fe46a234dc103050a0bfc1808a988cf3040c1428a0e8c4b0954129824913ce0bfc4c4444983f228f4081827b04f201749328a5504ee2874109c28512a907e634d821314d627ec54e827b04ee34f45578593048e09e402e926514aa070c081869905aa02f407189a701e207e445a95e507e620041b58e69159107e602e810307ce09ec13b886d044607e40b5876c842709ec13c805d24ca084c0e082dd0d320b54071844913ca26240e584a513f24a2c4f84449838209ec13c805d24ca070c0e2899314a612949458a4e85bb09ec13c805d24ca29340e189ec84271a6c081844901e2084c4ca83030c51084e081844901e21a6c109898906061892109c1030ad2112493f88b510da22b440382d901ea03e407882130b1e07d413b856902060b646f8827b21460b7407783ed04f2017493283e705ae009c2e48015149a0ecc48d871906d2062411781810346271c0ab8fe283eb09dc81d827b214601743c4826d04f21a6416a90c5017a038c32785e503ea25ec33c8131007a1e7e8cd882488931a6c13d827900ba499422489e51492201c526869905aa02f43df92f88893163c34d827b04ee017408183e705ae09e43cf8449060e1a3c16a80bd2a5a1efc3d18861049220fc0b583690b064ba2430d24d13cd1e8e43388ad1a5a1e8a3dfc05d02060b5c13d82770b92154497487bb06d206240c0947e8893163c34d827b04ee34f402e810307ce112434c8a6304aa49fc45888b512b2088c0b5836106d20dac3ea87dd0e5649342a887b70dfa2a5c67a8aa088930c0c2c7869b00ba040c1f3827b0b8209dc2e4827905aa02f409395730c7a3454734872b0892477c1b487bb02d6154441f8867115a07e43d1d27f13cd1e7e02e879f06060d2c50a479f941e201caca89dd0b1e017408183e705ae09ec13b8279060e49fc34788b505aa088c05e816b2ace1db61b4855125d11a6e00e8015150e213417f8301011e23e45148a991439062e2c7810307ce09ec13b880724fe22d445682230316246a2b4c569060215a434d8a1d14420bfc254898c8d3715a413d827900ba499417f869b14aa27ec1e9827704f2290c84c469b8ad209ec13c805d24ca0bfc34d876594b212a44c9469b820609ec00e827704f200543b6808f0e5a2a1c47c876504f2291434d8a410c5643923b6c1030b8209dc2e482790eda3d047978f55050a0a8c14f89d11ea618f41cb869a8edb040c13d85c104ee172413c8a83206a18f4426869b0ecb0a1418590948d370f4c4f045698ad2297a314c5ff14c515a627f8569079e27a2312c5ff13d915a627f827704f24264825862513f62874123829f07e622d443685690bfe2a72312c279209609ec86a82772132172412a927f116a21b42b485ff142a0a7c15190d921ca477c19790e68bff0d2c02e456984f2412c13d90d500ba0c0c34782d5017a15a44ee81c313e515a613c801d002a2a0c0498f5489ff) (ReplayFast.packedGroup 6 0x43401547758b061eea3b7c0db283d1db660d849d08791d9617c93fa8e47233c21747218b9218543098073005518d63f287d70ec518ce31a85ab0c651c7e30b95ea8e27133437781508e130e14a9f93aa802f005c384469b802e355a33cc017160918a600b8ccc8c4b005c389455b802e156a25fc017097d169e00b85a68bff005c3c845d5802e4bca2e9c0172b8d173e00b95fe8b1f005c9594575802e581a2b4c0172b0914ee00b8e268a5f005c77b451b802e4e320afc01702bd141600b92bc89ff005c98a44c9802e4982249c0170f79112600b9208888b005c4ba43cb802e1dd20bfc01702fd05f600b817c830f005c0c3402b802e00aa1dcc0170ba90ede1ee94bd25861e921d9c7970ced0ec6405898a875f00dc9ba43ad8a3a0e9a1d5ca792b562a021a7d00705463f421a6c5e312dd0b7628b873685b740d4aba8f2e85b30934ad442bb8a96247a15cc29d1ba60a9c6d542899f560a8c7de4287846635d2136c2491ca508662f188d284271de4aa4411b9002046a0fac1d7079506ae0208e2a8317043468441738bd624120b4c3951a6104ee12a81aa826b02c4472412188d6239a083c56b0991040e00b82d70206041a08dc3910a5d03e61c894a481eb0e14a9740c38ff64ffa047c38329f101f61ef94f280f30abc8dd405d87224ada013c3e5113d008e1e6889c803b1a34aa34015802a08640b4401589fe008c10c805d002a202c07a868f23ba0c0c180827905aa02f454d87730396163c35e878902060f9c136899d14c6260c50a80f104a649fc45a88ad109e088c451812123960ee403e807910d604d415c879f0ced005610c8a1500ba03d400a81f52952037c08984ff0046078c08185d304f6009c13b8279003a4264851903b1f5a42f415d82b90072030c420918b011e34f407c84cf11f242fc62a832d065e43047f184f322a9023e10c808f146d007610c808f146e09e4011811b209613fc13d905507660ec408182d905b603d410c801d00ba16045318a9d04aa062a08dc103050e03d400a80df04f20b54336805d03ea52a4047801d022613fc01181e30ba609ec013826d04ee0a7c151811b1a7a03e426788f913b245148728fc3081204ec15c80392835046e0818a3314821a844a440f981ea017413d82770e560da42c39178811f13fc081802304f609dc10982191429007617f8015811e13fc011810304f609dc51080150426290200ac08f14420a2401180f5003a09dc00a87c5150e23e44ed408f820603e407880f500ba0a2412d880f193e13fc01183e704f6007413b80150d420b741a38d3d0f8a2a1c08d88f9011e28a450d8173143226d40e587730ffa05c438d824b23210b7610c8a37051203e416e805d01ea27dc1b584ff0046040c13d827706164d2c85188a7050a226c9a084a91432287428d851907450b7607a805d0512096c4078c9f09fe008c081827b04ee084c50d40f989fe03d402e828904b6203c64f89a50ee626ac011810304f609dc4c680f90426263a10cc0f513be0172011c02300ba09e407a80df05aa1a6417f827b24ca298c1e68a4c8423041444341f5802e017413c80f501be0b5434c85d30b82173c2e491770a76067e2ba850882ef161c974402394ea008c49a80f482d32a7407a858100b9008e1448023020609ec13c805d24ca03d412d880f05ae3024526402380ba03d414489f706d6203c12d8c9f02060f9c13d8277004626ac5108abf01e216440e58169148234f45438ab313ae05c4125807f267105a6081827b003a09dc2e4801506160a1481b8341067e42ac7ef91df21520abc2828f4280470a2402e80f513ee203c12d8c9f020609ec00e82770b920054011898d134a1dcc07c898f06160a1481b83412156477c854862b055e26b47a1872d011d03e607a805d101e096c64f89a50b22040c35089f706d60f9c13d82771a7a1f144d089ad0e361ff4315891c8047040c07a82d700ba0a2412d880f193e30240b481770e7223e451b87fd020603c435083e704f6007413b80151a7a2a1c08d808f0046092c07c8a1b1432072c3b9819e80472a1c013801d004600544e44177954203d402e880f04b6327c0b487c5146d05ce07a8a230f8a282a0b4c017020603c42e985c90b82173c29d805d01ea27dc1b5830b02d207d450a830b02060f9c13d826d04ee09e414291d91bd2425481b90a71122225415d82b9075a09fc13e84071136088c1a7817702e61c8438f91be83eb040c078805d01ea27dc1b58211049607d414291d911260d320faca230e5a26d20b4c71d03ea000c0b441f582061dcc1d78b65143505a638e87fd02061a841f387d11142225c4b48a1481eb27a413d827900ba49940fa82dd132605a407a8a09131a0f4c514416985ba0eaa07ac2dd03ea03d402e827b004e172400a82190a3e26140b481571fe63f4c19791e11395086616e81f504f609e402e926504310b7607a805d0af2099c3d3805c83eb03d416e921703ea044c2e48301076e11145048f4f1451111602e811305ba1e8c1dbc0f500ba09a413c82d5260254b216ec11305ba0eae02e80f5101a172413c868f05aa54b42be87b90f761f7c0e386d68697098c2d4428982060b5c18341f9901a4b3a0fac27b04f2017493281f507a60f6452441f587a607d207cc07f01f107d602e827b04f2499418080f5242e0dac122810301e2)) (q (ReplayFast.packedGroup 6 0x3de14187ef0fc21f643d381c72b85009e2cb859b089a009c3ac828a804f009c6768da1089a165c2cd84ed09d213543ac85251ac636e46e58191007e04cc07b80a30e124e4207bcdb908063684676805704e202242a885990b3a105c45d881f2c06190c04d84670da211f2013c44d06d609bc0ad80a30c0e03ec27e84ed09d2135425a8d7f1be63a246808e91032200f4099805f05421014a1188331072231c8be881f10ae47045b38e0901ee05740f281e9065a009a27ec15b0dbe028a0cbc303134503ee0ad80a30dbe056c05180fb032212d207dc89f089a056c051875706d602242f5841301461bf42a884ed09aa03ec6fc8d67136607bc69a96030c861b4434f40fb8bd61054462885b1176231c020840304de165c2c6859923822d9ca3d8cc319ce343c376813309fa078c0f281e901f621444ac8743032d227e0ad80a30c0e37d436f84b51a0a0644a3d46ed99ce1bb4687415b889a13a4457844d02b60a8c2cb859b0eb214940c881bd067e227a457c62315ce11320cbc19718fd2276179830691370a8caad488d8b2e16644dc8cd90aaa154c5cf48658ec24f323b9c035128d1b7e0de84b58b2e166c3b08524889b113444686d1288d113644684b5089a181c75e444d896a219444686df0ee6181c2758d808017113400588ec8ee7181c74446df8ee6104c25a888d0aa20cbc36f88a709ed1b7ea4186071c5d12d63b98865111a1544202889b115e17a44538d7f1ace13dca64860b096a520c44e86df1ad922762f4826f117621cc19788ff0c9a193c44e94931c0d22be44688651b3a229e2cb859b0ec230ca44dc89b09d6365a44dc40504de1f643f085510f6616642f284eb09a636746b38d890f2e182c36e8c811b1214a46c294931ad2193c8d4477390ca22341b58de31b4237746b185e111ce09c445787731b8a226c203887312962d6439c85970b36233c29247739bc637743cb88e70bc21dcca408dbe8ee722bc138877290cb22344538de31b4237742f082710f2e22bc45288651b8a52046df8773880a1dca432cde3114a09c46ee889b10c9229636e86df114a372a44dc60b0c0e36fa432c407115e378c2f0886511e620b46e59483113522be326864f1b8a524c6d248a7914e17942f48f02914f22341a28e05007a165c2cd87610a4a181c0c881bd1d7a349c1508281286221fa44ec59b0b3238c4a318ec0911b15443f587e10fb237f445788a7111a054c47c87b3113a1b5c1a2808908da165c2ce8ed109a64e8477180e10a52336247fc59b0b3238f4a318ede913b154427b9483113923e66fe82d3115d2236051888d1bfa229c15188f908624e7c2758e6691f310c42758341273e3a8a453c0a31bfa22bc46988a7086222342808de311ca239c6dc8403059a0b4c6d2923b1bb9239e36c86dd16c2372a472c79b1b65229e6f18551114d234e6f180a3011215443f587e10fb2165c2cc859d096e1ecc36b8ddd27421e5c36180e1022922be2a8822d046a22bc4698d3300b607bc0a9820701121fac2cb85990b3a2e5c5cc855326ee08845cf48d38146154411682350546234c6ae805b03de054c1038b7691a70d1470c48af814622bc15188d31d46350c1a2805a91a722bc051888d273d22be2a88de31a66016c453c153066213dc452d4831b51227e67d93911ccd225e4dc8b770ab22fa2449cde7073d1dce30591a88e7b0bfc9d04709850632fc1548cec8d3f2edc23e455f8abe358a26dc24d0e790f8e12a871b0e11072e0da8761074d02262a8808903961f843ec87b70f721a3c2cc822d046a13b410488971125072e04485510b2e08b411a85990b3a227c65085090412054c0b188a7049e05c40e5819910be22c458f9223060222bc9b98c97094a2ca20e5c5990112227c2a8822d046a08240b188a70fb20dac1c18d55115d02262a887e10b2e08b411a8089185a072c45284db0415072e3f087d9046a48c416787b88113165c2ce8c9301122c8c469859b0b2e326c0448b23039632ac38d859919461dcc1f1859d1926163435488e5060231341e68251070a20049d283f68113165c2cc8ca30ee61674649859b193608e43f3830305ee0bfc6548c05189a2fac34f80fd079a20141c0808928d63064456888f11460b949a791ca8397165c2ce8c930396234e60282f911a5072e2cb859d192603cc2cc8ca303960f8c2cd8c9b0b1a1aa44728301189a2fac1e6825107020fcc76588b505060a141118c1902e234545af48e58b2e167446fcc9311a7129c65448cf9a3a358a457cc4b0aa6314a453cb6316b922962cb85991143227c6568ca30aae2e9244fc89f1756154c5d1489f8aaa1564653489d913636746b1832f1ad9226e6658e41065a378a44bc4a3174e155465248938b2e16642ce8c91192615545d0488d8bb6177c6f1487586360da232dc53d0cb50ae675582b88d270a7473b82a31b5d1a2640a89d5105d051636981448cff19fc34483b88d071a0c34985ce90d70424086815e90cf57141b44861868a3fc2427c779295921362da803310f221fc43d917d107620364119357068e203239ec1710e790b060e282c0904b03ac944480d8c624edc04247c38ae607543e1406f80de3ba23e5c4ff040d1f0e12c91cc8f7f23c423286650f711ef612b924904091e9e141923f0c2a570a3d2c059237d1e8e83d833120a91e7e44d95228f23) (q (ReplayFast.packedGroup 6 0xe04aa9445988b2152242bc047012a065c42ac5210c85076e2ac8553172d075e0ed81d7005521462f8855d008e1fba41cc0b908c90df6142837d23111fc611492b88f4737843d18fd2856b0ad4ad791ce8fdf0b44aed478197ca2bdc5f182d11aed12f622d8781097a12823f5c2492b760714487886926a9197e925865f09011f9e262856b271d1f862f886408207040c17947d980da01a411f47cb846247bc8bb86b3093d1eae032920705a91be60a786f928091c260228708846b0fbc1f6823505391e9e05b823e8f271caca5347438c560e4c3a142f185e2198a037c23f0baa1c22000c00100dd1c7e000871e8ebb00043e541458002051239fc0012c011c2600094668cb3000432c46f380023652378c0010f551bb600091668dcf0004a1446e18002336a35bc0010d6d05d600081748dbf000474d469f800257a2318c0012a19181e00091f48bfb00048fe459d800258222cdc0011d711666000922a8b2f000490e458d800246e22afc0010de514ae0009370829300040a444ff800213fa280c001238513f6000895a89f7000491f44938002124a270c0010eb911260008448834700040d1413f800204fa267c0010fe108fe000823e896b00043789448889b4a8c1b444318b5e112a20dc6c32349105e1c8852a86e72f8c5ee84a3094a2f941818af684eb019494f423d8606582a11cc5c50b7a18fa11acc13050a2ffa116c11d12dd07a643d88232889079617382d4835711dc9e3415d88ee464a044c4a517a1016e5848adf1639009e15082808003016c0008de31d060cfc0448d9c8003009c000815d1b660d142738d78810b00cc02b82a1010905761a083430112358a07dc79912e5028e007933c8113009c273800080b7009c2728000804f07940ae918503d213a401381ab01f6022405181e92b860a8c02d85df007a4e74723405b8356009c3f38239011207a4ae1828306ce028c07d85df04de1404218805b09ea13848bd8d391c8e3944711840329921b8437388bb1a36393a0d5c08903d206ac57341e983d203ec19d83331d0507a607d802703d239820d5c33901f703ec04480271b5a36e42748de311a634cc19e805a81f7022405185dd01f600fc1168415088206aa116c08915cd03ee04480a30bba10744608923035603ecae141ab804e36b404480a30fb2165c3f385990ec6378c39f88a518fe32142a9917481f7009c6d680fb19da022405185dd083a22f441188bb22fa1404153863110aa36fc1b98e0881f7022407d843102ba028c01385970b361494275822d1c8e233c95d8035055e51ec46281ab199d08b604480fb086213ac0518501056208b439f833b175a36e2116c08901f610c427584ed01463a8c6f192bb006a51ec4628b6d035720f4a11415d8112009c3ec87e709da1d8a07dc22d047201d40138153037e02242a88597046a1f9c2cc80fb1ab6082459840fb845a08e403a8027037e38e2044c0270112154411e82390b2e08b411a85990b3a06ac27484eb083606fc0ae8479040e04b413a8417099e2cc407d93a0882f09d42a88235035613ac116808902ba11e4103846b089a106c3038d051a1612d46704275835613ac044815d08d611343038d811b0a105c13a44cf8aa208d40d584eb045a02240ae8479040e11ac2268607004e064c7258e4f1a7212d60f78bae889b08b411c81ab09d6009c20d81bf09a613a42a887e10fb236247288d0f0326113425a87b316ad12d60d584eb09a636240138e510836343c0c9822d047206fc0448551047a08d423c82071a9604b40f7811d15a511360d584eb09a636240138e510836343c0c984e91dc608b411c81bf011215442cb82350b321e243cb8b311dbe11e4103441b8356134c226841b1b95113620d81ab09a613a477183411ce1106e0d5808902ba11ac20b8dc5082e17f413ac551046a06ac275822d011211e41038274882f06ac27584e9004e105c6b9833b1b39105e2a88235035613ac116808908f2081c23584e90c0e105c0f783451d7a2ebc7684417868a35720aec1ab09d613a43ec87e10aa21ecc0ae42758abe2eba0d5c1e509da06ac75180271c8e0cec6dc41ab882e09d419b81ab1b65105e0d581e509da378a0d5c5eb2992231444081ab04ea0794276829f05560cec69394611c0909d60f284ed004e39846d681e9868239120f2c02703ca07a46b983331af107a619c84fa83cb36b43c98d6282bb08b411a81e482b70c0c04b413182620e1c1c08b4282632cdc1c18bcc81f702242a887e10fb253ba07bc5c32545009e01380890aa216642ce80f71c2601940de948f1a06247a07bc02701f603dc04485510fd61f843ec85970b3a04c4275815b08f21b5c3d9888d01c24e820adc0890aa21f8411e87d90b2e08b411a859d040e22343d9868d025a4e82098c02701ee056c0988d2719da0d0467d413181f6028c2ee8415117a208c46089230a02009c07b85970b3604c421881b50a4a1ce46c88de311ce239438341318aa2054c27b9483026239041a28da88263054c05180270506106c2ee8415117600d402c84050aa21f843ec822d046a16642ce82750262207c04d833102ba3b44af687b303cb0824446415d8152028470f82cd1ab9056e01380f71d4636e41a08e6681f7009c07b80890aa2166c2cc859d0ec21854453926327c6580c93485f109ee133c010846708f9) (ReplayFast.packedGroup 6 0xaa543c52509ae500a4e5c1d513952a0e3bc84ce9503202c110868d14fb1f7c3dc4a7b82e24ad24e5c233050e074c4e54a79a72603849484a7794ee0aac152903a94ef3cd414f8f4694e329c453b907705563de253bc2ad05623cd2538d11320be0abc7b04a4d949a417c81d82a720ed293652682ad053e430a536cf1d1fc60a847e94a6b853a33dc1508dae94d31fecaf74999933242da525c3eb1495299e2f195b90ce929968ff8f6294c713942434a5faa26297a530c283052e13ee14e84fa94bf4aa42644a5d8e061dac4cd4a5b8dae458c77e4a598fa61f7c36b4a558bb624aa529ccbb07490c4e189839c937326e40ed8b9f0aaa3202479d1e7003223ca528cbe917c615645bb4a4f84ce04b2526d0ad0546444a525c09503ae248a524c0150416083402285d4948f169c2a448e78466239a522d0751eee0abc8a34a4398ba30e463194cf172529061df814b063928fe2768d6a947b0fb40bf802b047e052c1b44a3b96ee2cdc5f4807d17c528e67b48a37a2560abc8324a358ff24742515c88f1455275e070825923d6552c948812d0b36275a519d291137928c62ee8b2f0c5928ae14286c093f32f6c4fc8bfa945300fc7c74a27870e0e041c48b468f9f011c3e74a23a50e1492398c7310c41288685790610546447250ec2a7055a40f250dc29f21a50a261448f9c943317d49e449f1966e27c40b88bde80bb05c402e4a1796f22f3a50ac015002e1ed2507c7112be5220e154860311064d5a506c7d52881282e23691e494134fc49c54a078082180c1518946940b171c292492b855224aa1b7c36f1f5914fe233853f090d262e4c58422940702dc491948e9403361c90649ff88da4f1a4fec5eb27bd27ee02b82a12a2127e61428c0c93eb52d424349f387da0ee44cf855f0311142e24584afa832142c25740cda39e383c06649f1979a0b6459b49ed874e26324f5c0730ba927a640587b487c731646318c3918c20f8c62e49e796ae2d0c5968a57169d27964cf836493c7267c95649e18b5214924d2c9a5162d277e126953493bb267c1b449db8cd60ee23a2c7fd0e8927662f385eb168a424a4ebc0ff0a09275608a85590aa62eca4e9c7dd0cd6267a4e8cb6b02ae2ed23c2c7852955272e32c87869393181c9ac418f8032063a4e3c50d0a4921be0ab886e9387311c3818c448f2720543c949c18aae32f24dfc7d9052926f612c8206936b267c26749b3a0d6414c1988fd09363000421d49af979a2fa46c18be2935b20242ce49ab93562b52044c08915e926ae1bb8af0934f337439883b8934b2b8c58e8ad92a322c6a4d0c0170c6915ce24085732921267e399872f0771267633284ce932b204c2d449938ffa1ffc64141df83be08fa0c7c021031d26463a7875f099d263e37b8786931b4b8c292498b89c6120a4c4c257040926169e2892c9307173c3b149818e561d8a4bfc61d1bb525f640487b492f714549494975846225ae114820884031f743e9876283fb08040fe823e8acf505c2b384ae92d317bc377924a92b7445c1a28ffa92ab18044a3494b8f5a181a4a4ccc70749251e2ee940092831774a27938a926b0d147e3492b80ae180c67e4923834e06e411f490b867a41ea482c5d5047d240e0a1802a825304a4091823e91ff0184a6a48f9a452503a479c4bf113d18ee2e883670c2218ea476c757074d239e3f1854c8767466c1d948e589d6134c80148d78bca17a481945278b66191c261852708cd234e28e93a090b700e4a1548419876129c621437d8e3a0df2002d40f000a2102031c4e300c50eee1dd82d490af157c18c42b5a54a3454308864080c7215c00c91fb056a04ac09380630a02216cb0186430da2120c9f2846690b70ad418182b50256215c031850107d60fb400d85f10c7e171418e83e910b6022c1ce916e90b7258442b82b50256018c28087db24660fac1f683e9024e044c2f8877d003613d43ab870b0e22081c18c830311a6216a031c4e900c5216e42d8b0c91a72e24aa9406389d6018a412c545113d018e11985f10efa018c3ee86110dda1f823bec6cd2a01018e11980630fa61b54376864280c70ad4093885701160194031801b12c247ec2f880472466134c28885250ec225c43be8233099e006444f88250905227e3328466904b08cc26786d10c7e209490c83bf22dd209600d80190ef6363a3bec233099e1df48e3831d22dd0ad604b81bd05691aa63ce867687830c041cf42b5915e215c03280470be219043088971012e06e4274889f0daa1b4428f91fb0c4601d41e085fd07d20fbc3f187b3104a0ad21e0c4e9115e4f8c42b8065008e17c4320861112e20f0404b9603113e1b3436a86d10a3e188c14386a90f762292354c0750f121e1c18081d505f21aa21e0c0970372215c03280470be222bc320861112e2227c36686d50a3e018c030862300ea0fac379858d0b3217f418088a507820bcc35448af8a42025a354c78905690dd6ad883fa856b1aa445388af06ea0ad4467caf7094a2f721bacb03094a303a15ac375050a0ad2457caff094a2ff2453d54516111aa6a698be3162e304c6348bff18820a1435483751d95229658e8c6f094a321a44fc855012d22361e082ca90ef1de40f0482d8a46190a414c3eb1322133a2dbc6dd1059002e2f0864d080e14a436e88770b6e235c414800a90d3122c9ba485b8f02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eba39bc4cf0e3e1cda617c01903c21f62616c189106130862ee85e322612fae01a803f1e352ed62f7863c975f3ef478582a91f552ea6ac7906a974714ec1084b8d830a17425c3c7d9253d2dfe94f801b16252dae5b5838707122d525b5cbaf17cd256e4ad905e947b051c18d49f1a71e083c3b8497f910e582a3e7c53b0931077e0ef8c4707be2e2a08ac11507da0e723dac32d21e91dbe32f8ac2822b04541d34729988a18ac62147079a7a1492226c5512b3d04563ac811483bf0f6c1ec8b9e822b045404b82f70256049409395b5291e56b41ce872b03be01143848cb702fe14ac51e831b28720b520efc097022a0bdc093948f0ebe1ca43af8097073a1cac08a82f70256049409395b5291e0dac3b781df089a0b5433182cb0cce2642226c51d00ea1dc41f941df86ae1c1c0ef844c8edf0e7404b82f7024e56d4a478b6b137a1134a43809512fe0da4117876e8e530b543da8667170d1c1e1ab823f07760782226d5b30dbd109e24193fb05a904563ac811486df564c0ab8b2e8337554c1ec8b2e822b04540338095008a1ca43e7809702560494a47875f0cb214545d1843f283a1c7c32d8465096a11bc27b41158336011ca4795ad2b6a00ac04b8a1908d6547c2fa86870b9e147423a8699059e0bdc181836b00ea13ac3af9259073a521c55994552b262cbcaa98bb50229066e28e8097024a04ac1ce875f0a2a1d8439587392b6a523cad6836b0336011438484e709fe32dc0bf81e303a60da4753848d0fbe1b644808097024e044c03a95e313e2455480d87070e0a1054462884901920dba0cdcb7f0e56025c17b8125024e56d4a47844d03361a6421384650cb615b44804427812e0c0c5d4419b812e56d4093812505ee113403a8427012e04940938303291e01d41f9856b2a9e066c23f43f393720fca226c303283e49645b58587045e16145f58b79156611324dbc659082125460b885908f5f0a8c8a34707a2aa406c0b987af0e0d25364a68341064e43fa4a6d0810656415a3d7c951129a230c411841520da44e44db90ba8f471ebc3d14997932e314c1ef8b8c932f0f644cb4c1f959641da60cc577090d303e2b89490980b1eb43d489b497e350ec24e49d5845e27525f7c76505a92fae24d82d10d6637da213cc390606109a5efc29f2ab52f663fe8dd697a312fc2a549d38fca274a5e5c5b924e12ace18d94fb0dbd25fe4bf92a32b4a48642674147828e2aca5e3d13b227a1e5c89b4bb78d5a188210bcbbd042e2f9a222c7a909f611125dac8052bdd2ece3f487db0ec526f60ea856f13792ebe1c58b36975b401c833832d21e12eae33084648883179c01d8707088210325adc2ad2ab52a0e5ad937e94d3203c54149c18e221f324ced4fb0c0d1986330899c91bf270446f47c389c61194269854a87e729a42488c47168601f45c5419baaa6119c3e18b33165e0f641f988b110be564c0ab819a884f31745a48c5f1726200c2134b25ab4a0b4258fc64f11f127466a987cc93832c7c59284a5192925e63128634822b2cbc1ec89d1022a25e44e04b6b84b249ba4e8cb2f07b2474c4e88cc116d61feca5c4ba980ea147428a8b331746547cac98b2f2aa6055c1ec95a703352e8ea2c93d10d6a08424d6c9ad07392e863509596970f1dec1654b7f87da1cac32c4b798b7250ba591c0411645260e404898296db20243db49b587da26d232fc5c30b76172c32f47338e664a8a5b2c79d03e657c25b1c5c30b7618fa5b0d48f186a163a5afd05117b528a601d8a28964700e401e8f9491bf237c5914b5996b24fea5aec7e50fbe1bec29d4b5ba35a2d9a5acc77129212d1e9fd8480968b556462e4b3184b2083410282330de2272a597d37717312ca61158204961714ec24f4b058fbe127a578cbdb18c218ac62f4a27944e4682573c5f508d64f224bcc97923a52b7e126956e95ab306c72c4ad3933e163a568c5cb19ad2b3e0099242959b2ea4617862b178d2b2e565833f064e3fda565d0f9065a40524eac227040925e62cf89d490532044414441b8bb2106a43ac18110e9164612385908bff00542ff48518bca042a124c24912f112f635984bc88b3214403141dd83ba1162344c3970d1119fe00a867e937711c44dd4a418dee290227dc28309f5187630e84ce9593164c99b469d806a31222c8c5910d392b1e3278e28958b0cfc1a0900a94cf193c53349db802a276a29fc53f09012b0e2408467158315ac243486f98c631845c98b4918b6090c4374a3da90e28f255fc3410656416255ec36529ce05fa4f2c9e504ee0d8240fc81f28152aee55d838507022fba55dcbcf0712314255ccb4302ae2e2a55bc4e724cd2ad600c91e68b1f539c2c74ab3829608fa558d42b25ca469a557d35f07ed2aae5bb8be907ba2f32554c3db17e12a962ac8c62879f0f3c55240f58e3603d2553caa707b20f4c60f4aa7971e0f345c343cf97b20f741e78bca954b2dfcadf8b7486270c4c1e24a69990e2d446208a69173108d611a8be295471c5426447138e264d62011c02318412a6654c8f7693b713244ed4aa18426078254fc0150ba61d5c9284a9d979a2fe41428c0693d3174c4f44a9b816e0b2a54cd14720ea226489f4a9790161ee427289e88fd715543f549a7934e133a54ac9ff152311c427b4a8d849a23be1ed88ee9517202c3dc40db8d625672067c0cf01b6) (ReplayFast.packedGroup 6 0xcfc1a0901c99cb247c1a18fb099c33d6c85282a120ad33767a482a31efd250e7a883411e591d163fe89430e890a6660582991369336e08e8ce899b3005434a83cb0f6d335e83690f5065e44f266ac6f726d90efe11f83bf1479333e0bf8368999b2c7464584a718dd1dce04f877299970c9c1a08f5f055e441a664c11d1f3d32f6a8385069973291483a955b226d32860ea85489483504c520491fa1023e0415090ca8f3711fc24a891e814f3d2cab980a70f362e9a4f7cabf13dd290614b89bf148213ea5d3cf3f21220aa48234ba59e7e0cac79848859fb20d0c8484415910a3822053c341219e09f413f8fc9082a23144248fa9014e427c15190ea95cb2b945d384a91749325638687a90e3e19e25f5d1f902292f3e94e8b2d85fe2c4e0de8114957f2afc84683272209269e3ee87e50fd2269a41cc65d10712bf617993a095f741d47e981ef1f3d2be605d83bd05952bd60b1923c95533c1c1588fa490ef0a5c27d877b05060a7414b8295137e13ec00c801b10ed2a5e15582b121111b7e18f83331b4d030e0b186de8113022429080c28f7b1b344144089818602240b180150186022436fc6df0f79021e41b8086811302244f5c30107011e9e5cc84a51729022654b830113d602243d3868f15f2007457d4a978f4e3cea4f5c7a701860c0479d851f13d502261698a971552022456ec4ed0f752a5e3d38f3b15ba030c18087a7152d2b763d383010d7a2aac65e4aa98f4e2aa4405808914b21ee2554c30115521e9c54b80c295531e9c061924906020b3479d86bd14b20f241e78cb88113139c061801518a2022455486810d16299c59d4aa98f4e02240618c51152f28349528b3a81131e9c79d8bdb0f4e3cec0618c510fe249242a88303002a1af406c869101d211c465e8a5902fa086c16681bf0792098c84e849101112a062aa935c94cf267c95249eb979a2aac5288f088f4f030c28f89eb0da20c0406185170f4e299627384ed0f760f8a3d3c7a722ca1b444f583011576030c28b86bd07c61e245ed8f3d14ca287ea42867693d70c041c080c30da21e9c24384e70fe2161456092f50a2e0c04366819109020b54a48849f0c2610fc32080510bae26bc5328a1f045a26ae4d08f1a8f4f1e9c36680c3060626ac0b192ab08f6582a4d5c30301861b343d38517002a1fc436f93dd1bde127cb0547a781d60b3436883010f4e139c27683810f7626aa3d3c0c30da2036407582cd06021b3492487f10f4e1dd41c089ab8d7a299c4d747a7a7c6580c93c84e509aa071c23e80990c26127c23346df81ca03540be923c81cf02cc3d340d781ce035c0be40f582861b7a061c0c30a3a03d41808a2692f31b5c35586ad12f103d64d580f51e762f6a4d5c0f501860c0497f86bd197226ac79d8aaa935715f454040f58da203d428e80c2934b45e4a94917313d503d607a8bdb060203d406188170aee306423e80b10a260c0c00a95d90f721dd438a81f90796227c309960481eb0c0451389a51356030c2898623252e289c061859f0d7a3cf45328a1f083222f445f88e3233603d433b8789132e3d824d5c0c306061af479e8a65252e32a41668beb07e632524d2c301144e030c35e8c19059a299a4d0cf33067e3d8207ac3030d7a493c259807f165a2d3407a8b42830b006c08881468187030c4d088110ba2089c8f18131030926860c28301247115ce6d583271c4106162b9868f018606142b984ab002a1aac35689a08ae70c0435e81851e7632f45548691030a030c25586af134a03ac2b982d4934b061479d8a3a931b531c89a879b225923363fd88cc8f0f0ef43c343b39022005441486de846b26ac57a4185818618e431b8811002a1b343a5882905f208d42e889f3030a2c4a11ac2f90602030c36887550d7a48e44c6829d0f16395c6798e5d0bc6251411a8a9d117e0ecc248498d818620443a587550d9a0054414873f22dd251e57a8add07ba2bf2198c33121dd0fce32793ae819b02d423240c38602030c4c683708187030c0668f3b128d030e0668f3b06020b4c29292e314b22a5c5e68b3717ce2ef45f4871d0185033636880cd0a4a4b8c17c8301060632842438ac125ea16141f989a51476047450f40cd8d7a1b4418086230a4a4b8c1668a67179a2f8c5f380cd1779229e4538c40928f0c0c35e894715ed2beea598afa95532aa45e74af986061af44a38af895f70c0c35e894715ea124457d4cc388ba00aa4a3ccc3128e04747b18d491e89251e7858fb9006a251c7d54cc39ed604747de4cc1816a08fa4a3c6031f7a251c7dc45738ae6121a65fc16103f600040154cbda2263d8488590ad006a3512265c4cb236532e682f91132216281c8564cb7a216445456390d8995b0be460d4ca9a7d653aa653c70d0e2a0ee2652c63101d9328e734923887030e045e6838517cd3286a9c89f91e8901ae03588d8955f0f645574c9fa97e0a02533cc951e7a299c5324c97a216556c82f4c95a092425c1508f52985f006c6174c9395ee2f742538be48f0f199c3c34c91902e4a8221cc43d087131562bc87ba98a3098440c91e2919f233c5f14c4da6d24e821c0c38107123112625cf0b1f7a0abc7ce46bb899e166435d4c49893e043494f4c3b8b320ee2619c99f06cd10e697184392356186c1b342f38d720bca5dfc11d15ed0bce08782f2975f2ebc5df82b1054a)) (q (ReplayFast.packedGroup 6 0x2ade1178ab68e47101439143138efe0c4a479c27711e51efe05887be942b0f945644a0390122852059c0b31405349e485865122dd2cfe4858b3f22dd347e68781f303e23e4242ec01110b934760b381610055343e7fd911103de3eda660c143167e335418a4bf181d2013a562cbf105e5063e397818f126d052e18c8317029648c2397c839198224da379c48d167e060437941898b8a1cbc0c4449385060a74249495ba0ea0cec8a4490b92b6343c562890b1fa52b1619b83351fb9256e4ad8ac520d60d0c7e849a78faa269a214c03b0851346e161848c9a2b094ca6f4d13a2e24442687c33906660cec80c4d0b82e2253a665cccb0a3a340c6654d099f8204747bb4cf58bea1a648e286789997332c0374ce584761fb44434ccb923e4e842358cbf893a0c1a65cd01320ea0d148a44c6f89c601ba626c0651345226624e8c1b113114ee374853b110d2f765718b9b094e2e52177c2ef052921ae435849e91bf237c1cf4bd9a80a1714a0a4b899026483a5c1c6e9093d2dce806834522792bb63fe8aec95fb0fac18a4abf8c2e4f424d8ce9713610ef661791e681eb0ef407a4aa783fe32fa3a2c71b0e891a7e3d487ad0d3d25ae24f87cb12d5289601a803f1e29272e1aa9410935f0abcaad49a586aa1e8a1e6c3cd16e5237e4cf88669133126c24c810d2afd19e62c3820c840b08c4114820489a31474681432ba4424d62053c32b0cf101be053806f09a20b4c44c857b04ba45cc8bc852b2712578a44cc06f0a3e144c28e889905fe4c1c5ec8bda9133029c26881de8f371fd46eb47738ee654ac5cf477387be0f4c615474f87d20fac01146d99886322c1ee8b9a8cf30d04220cf8b0542434a195c341060b0abc1518f50814f01bc053818d8a3a190a053c06f014e147427288de814f01bc28e851f014e05ce98383a6814f01bc28f851d179e13445bc83a705ea4e242bd8bdb2ae60a5c1aa91e725f6028c3d1406f80de1d845e7806f02e61cb41cb82f507fe0bfc1fe82d3286a1ce42688015059e0c143ac874f031a54a40e981d503a2073c18a891f0b0a19e43cd89cb0db228145128ccb0656029c220418d86d628ec9d0891f0ee6139c0c647738ee611fa1e1c2a31e2d0c1660589bf2b3a08c424f93a082e701bc3b0817280472e0c5c4802282e713445e782cf05a605cc1e1894325220c140ef43c382e60b4c1678bcf09a201bc290889925220f0c1ce489980de1454949899287870d541e195e282e70b4c1678bcf09a201bc290836b0eb214540b99573179a2f945f184a3095212445ee8af70a9e29420b9c739252626941838899073a044c1aa8fb319ae027c0b993269133412c8728f551132437a4d2c2f7189926766458c87094631ba4a1cafd060d1dce2288cee80df190c4d284d1179e0b4c03783a30e261dcc5e59359073e0ffc17a899d052e13944a14773934a190c03783a30d2e2f3c16782d3135e0bfc17a8773140b2bdc5f184a917c91dce5028a252ae606d43b9494388fe11444a14a05802a302c14b82950b8a01a458593a0935f190c037839e8e2716143c8406f87da26942688bcf002a0b4c1b5806f05fe552c948945f13ae1b9c0da80ff0202013c0158713135e077c306d573092b38443d1406f87da269426882d300de4d6430683ff072a27244ce84e508fe125466c460d903a1832037c9a509a22f3c16782d306d62a9c17a839500de161450284e71836063651d8a250ee655ca037caa7072a0ff400a89a50d0e1a5c4cf83ed09a22f3c169847f0a4a06349d08451157e00540378aac957f0dac51d89b919723d2c1aa8abe954f0b3c18383a71a124e824d2c9a509a20e9c28b83e2934b0bfc48f406fa2e6059c037852509ae10d428849438c8626e47a58cb917d20f7c5bb479182c62ab23b9cce502e61dcc3c8833f06862e9a3b9c77320691e464a18f2705463c52374c1090f2119e64d281670419183618383ef0dd21bbc67a860689a3183428e84d10d322f6a268c60d179e0b3c169836b192a0bfc948923109a21d8494886992ae6289461c86791e96142437dc1f3172519e62a8858709222a9a268cc9505ee183434c8c1b09a21f7c1688b4489a3005434286950b9e2024388890109f6134433c829706aa1bea64ac699123d264e62683068bab005428481670ba9183634c860d0f62264c2c0851f2712144c5a48c6118722e4c08d8c58932718343d680150d322f3c169899307460fb464a8cd99cb21492593c16304192b961e68b8493272d14901891fa2d6317a306c60d0af2237e28f86f1a7120e9a306cd0b05ea0bfc34c860d0746145c5938bdb132631645788bfb06fa3032306cd0b05fe1a6446f8d0b072a149400a86950d0a267ca2382f507fe0bfc1698bcf286a1a64167860d0b0e28143788c1b0a7653b45ed891f2ae60f4c572460d8d321f1c66c8a690c1a10cc08489370931343624f8109126d342e1698bcf0d320b3c1d381bb168a48041838d0985e64da4682c51725251f1e3eb87c697b3318462f8b0f169231645788bd885270054106917922e6059c9c2829300dd340e28f83a69a030f645c94cfd836a0e9a67dc7d70c4133d618382ed10cf219c1cf4cef93723d2a4cec3e905ea2672398c4330e6133b627d8678999755cc6658ba6923f2c1c76d8c248657335c48f832b19c1103620685e726cd33ae2f695c099cf) (q (ReplayFast.packedGroup 6 0x13f41e5861311da05dc07287bf0942058437448ed8b0e0be40ba41a98d1e57320bbc2d528762f0444341758d1e1eec9748a7d0b1a05d455680eb091e0b545ac848282eb0054405868f0f72174c3dd85ef24c605d41808177035223b404441a9a38a4e6410641778d1e1eec2748257002a202c34787b90f7617bc1e585d324c605d404481b50352494c106820901ca08c40e7872082eb018c13a83010d1e202c1818287153e0e7c1d3894b07da095c0c081b124a6044411f817702e90a1e143894b8b0e29f2143c587050d210618192630e4f025c04442878e4a202c18180150b021eec06e92e90f7217bc27e85d30796498c3098089012e1c4c12b8163041208c4143960a8e4b202c36b46c98bca327a33fc5f1097519f6514841c83a3082c0e88acc8c8b10e4a01459380724f649dc4533a18e40ec19790a2876b42cc8208d44872316f42dc8cd0841f202c2f787a90cfa1b244a58c3a839b083c9c793508273210458440a5849a1c6c1c8918280f71d8c36b87250e4e19fa03bc3910ffa1c6c35080f104960f9c0b885932a2e191445888b5115a217c47a8223123606749c080a50a6604e41da807700f607320cccc830922310a012c24f004a06621b1d4e706c6350e37783b89a630fa491c46bb8cc21aea689c3e907da0dc2680c2f704ea0c0c3218755288e08e4045948f2b5a2cfc2e8817f194701144854b239946289a514cb2314510dde04583032b26554c1bb955501160c0cac98377182529f63eb8a7c98db17bc3ab8640983f126424f82370e5d307601993ec982316241064c0798be2c3c2538c56974b004c00d8092822301840884b818a3a147c1d24151846205421f2c3e507c2301a5b9c35d052d03f65ca80fd170105be0b7955695cb4d246324acd802a347249acf93126a3e7a55bc5f108450dbe045830306dd2a865b9906c953711e47a64a67896e01ba52bc5f500dd271e6218b9b18fa295c64549918d8624aa44fc26f0c02002a3c3c991138d157e2af8787099d213e138800a82f730445a6817b16791cce427889f0f650d861b0873325591c7e38f843e949722847a545698ad20f645724a3980ae3d824eccd432761223663f862b18f90a1e2508129817204a414346678ef625f205bc0b7050e199c44649858f72199c3bd8a9a91272ddc5ce862b17351cde2ec86c3130a3b5a2ffc7a90f5a1cda2f3c9d922ad151613b8071005514463dd92652af1097e3aa86428297344c51c41298a8a1192091c01507962db2068cd4f154102ce4d38510811b1bbc0a5408b81a2022c12f80b302c6023406f85fe81a302cc06f80b30606147c2a7929125122d12059c0b3024e0c0c42a889301660344290818104be0fb431881230322044c16982ff025200540af805114962adc27687bb0702077c2f34a4b836a224e05980d10a42097caf0816901c60c0c16688931c22292c0ef926514cb34042b44a4b95e2307a449c0e317b655cc3dacd0118710346059812701a1179e7b0910b222e179c4b74569983a2e2a06ec7db263d034617f80b305a6037406880e3002a145c28f85210f6a29942b447b585fe224a28dca7117b5069e5d2832706823d7a096c7110ee903de3da906c8167352c00a80b3046e03fc080815f024a499a059c12d0166023400a808b1496069c0d985211a960c0c17b82ff059e146c48585f314ce0d4407b451b8c862cec48593c112162c345d68d310d322b32059c12d1a960bfc17b83030a42190c04680150116292c0d9851f0246097c16a8d6301664fec28d8c6d028e3592096c25f0259351e5f18d47190918366208c6917fe2e6463d860d190d359e14f90c89acb2aec5788bac9a9706f46a54d6386064ff46728c6d168935365658d4d183d21d62e588749abb32245cd95331905355e2de877c9a97352c28f825f1aab0c0c9008b449a97048c181806f24060b54243856b292231b26a4c4e50909048e274812313cb13ac48540f7a4be03dc4f24d459a8a42ca676cced17c526c628b94588c1b03f42c84123837a048c06f812302c6138c51945e98bd2546a270c5df0bb617648494123836a048a0cdc4e10c85048e17f819b0606511c26981bd0a42147c27184e904be224c1f6860d096e048c07187bb232616f43d18e11028e0c6c7a5938f114118361819201165e554c1ec860c83370bfc0de81a90a3e145c271836b09d2097c44983ed1a920c0c0899201252226c40cd878119721f1c5284d4981c612dc3dd8a169a8f18ac6414d438be2350a6a2d089053e43326a1d5c108b133b65f0855516ed054611b81510dd1335e8e383590ee12bf618083a6929b253466b485795fa215a595ce3316551ade358957e802f005c2e786b694cf1eb43d486850be6278c53386ef19d933ee3ea8cfa8c3b0a5cace92190c391d3e1f6874f1676390a249c161092534fe78e9015055e3f4a3d7d0c10f5e41d2214c429271515363ef854c9a272a5c7c282ad1e71256e5388c96866f344c4ad833706664232585cb27167e45bc1f5855e816b02d45854d39a02a3f4c7f68f1d1f26177c2304d358bbe2132699c70d0f521eb46764d318656008a696c90b091a45ba593d36312152be607594e88dbf161c59345738dbe15ca0cfc1d5033d0bbe03482ee8e631ad43984ac98cd22be2265c56f099529a61f48a68904b02e4412490384f6240a426c2a91099) (ReplayFast.packedGroup 6 0x16d443f8847032e3e6408e8d72830f0284017811d030e5262496d031032e3e647ee88d7855e16d40a0c87b104605020cbd031032e0b4c3619032832f40c416982cd20663fbc7ee864f055e397a028c92d032e40cc0288f2b06061af44978f99005e3f7446b828110fe21f4423919b278604740f186770f120c044a39018925f360449681972066193c0288f2b0d7a397c7ee492d80a23cac496900b05563f72496c92d206201447958d851fd20a847ee492d80a224b4795419780a23cac0cb86d1206224b61578fdc832f065c1698f98832f01447958303177d01460cb8067204224bc0288691143101467ee8a492062065c0328fe900ce408449780510d7a40cc15185df097224a4498892d118e22048cd89152772469c33a84891f3240943238a0a832f361c8108197125d361e1818d87134640726c3cd872ab63f726c3ca4920623f741518cad1fd124be7ee901d149240c42ef86bd1b0e24bca224d879fba292481882ad057a402a6c2cd8705f236126c3c615134a0a5a6c2c6151b0a55b48194d858c2a55ec33685f12912190a6c1c08b28bd0e461c887a29b030b347f74d7f9fba2924818955b055a0a8c8058fe917d601940458ba517b237820a0c5df0d860504317492f9afa24ba524ca491fb935f6461937e9493340494e8a492066116480e80410bd6107445d91871afe3fa413a8065240e0b5c7f792771bda3e62524c459203a29247f48d7d1aff2f7c8054d7d8da201ba22ccd0108b135ee271902c9af30aa4aad41fd85060a749ee806900da07f252ac11d14a935de2b18524946b15dc29244318ed6154c51a4187a316231c02c848b086210ba059c1870165203645d88c5117a45f441e880c88934ba453e844894d7139c53580bd09d61e2c6bb84ed186e0a743f183eb0fb60fa47428113024e037c16987b3079e39f44fd8cf694d735dc1f583e91d0a049c06f80e314ca29aa6bbcd7709da367c593c3eb07da2c9a6bbc29d05060fb41f489f709d621940444bb197623bca4c6c2cd25ae0bd4165469f931a445c88887972229083e2f9820f0d3d16b604585ac996702849df47bd8e961ef250eca1d144124264848f3320ce4184659903892132424aad8f6310b242ba51cca39215935d61818c6e9ae700e4a074d6da81e41226a2d039212e027c85a85df1a8935a615193ee9acb1b0c8334d63a25242c450390629a974ff47264c2198424c9a6a2d32714424474830955f21b5266636189989a1b52344854cf58b8616e46028bca83af075c9184b73848653d215fc00700a20afc16b91e689f71f743ea84fb16e5215e3ea835910ad339e045851f123d33460f88490993f3434a2d4c8f98c60f6c61c42c98042004416481029877022c0d781a519492ca603288ed808e024a426c2af17b51b263219263011107a630185df00ae213203cd05d03d242ac364910711da3d7c02b8b291f6a047403c4b29a0ba1b2488381e921560a8c30188ed1ebe0b4c2da910910f6208c7634a9f823a27f2364c1e921561b247af905d05422a7caad90fe953f13ac3d146c993ee1e8a15ec303253907a60f482bd220e0be4a23916e857b45bc82e88ed1ebe0abc01981e905ce435c16b82f905ee0bd42da8ccb10f244248c3864f057a43f43618bd507a21b220f4c1e91ebe23b6476916e83d307a454f910720ba2ca42da8879118e33e4253941683d32a7c883905d03d23d7c5c88b29983644020f4ca9f220e417461d90f3055a2ca42ef8c8f18363ed488081e9277130ee5948a9f220e417460d910117222fac7af4b918bbe0abc0f485b49653417454f910704ee064460d9101159a3d7c95193ad0b72170c0de89e2959b177c157805918392a7e94f806d0c2a0a5c566864304ea3d7c35e8615052e4a7c0368a9f1f6a41741699109159a00cc16690d70c9e4ebc3f090fe959b1d844174a9f84ea3d7c82e8a4922121794566929f153e014487982ab023a546a566ca4922120b5c173904321ad2a7e52480bd05aa306c880929f0036003c54f8a49221209dc56683070d7a2a845ac811d0a16440a566c615052e2dcc71f839707fa0ffc5c380b70d9a190a550c6cd17052a7e045876128bd292630a86d12ad9025603280938126022c04a4a29823a482c41b960c8d3b50dc003869c93ef34046bd4991823a26424b5c69100dd252e3b0844e88b319bc22c49379a024a72476cbeb03621e8a143c46d2325007e00f80eb01be067c0bb8581050e247a00fc587003e067cae6489d93ee067cae68711144d1efe3888982833f227434786990b02523c04b82d304b2067c49b8b4511fe1efa222c809088a260a44ec5810d1e1a6448f825901be160434c8d548f7f161c524417782ee13a4ae64175859a4bb209dc13b07f5048e09182d302e91c864b591e482eb05d412f95cc8cf30b3444e45d58faa380a091c1230bda17bcae6412382ea161c33c917322f2059c0b087bf1a02175400c87210c7a478409147bf82ea16043df87112c1e247a3dfc1750c8512861198b2882ef12dc67a417582ea05da0d4c2f9253d05d6347880b002a03ac2c4960f172245cc97487b90bde16341e582d50c260be49fd84a102e905de47681770b0e06a227ecce7154106a6357868f1016477400a87bb0f7208342f783cb0f7e184c4ba84a082ef1a3c40591dd002a06a42f7858701ba4ba453e87b90b1a)))) (q (q (ReplayFast.packedGroup 6 0x12242cf816e813b3404093828902260674167809d090e139c474419da0ce288401d90dd033a503a04ecd011442049c144803b0606044c51788d51692317c61088c50d7e1b1404e809f05fe0bdc4248c3917f603241268aae91d30d3c833833f149923569bf841d0bba419a1a7c34f1fc1232640294fc9173306c59248b390224a8240fc6e90935100e2018059103d22763cb8cb0911b14e4a1d485798c6317c41ad5310e4920ce8a3915f0f32457237ac6f515c5020608e802f107a21240408007235d208603380928f9b160c65a435386a622423dfc88d17c11e562dd846485cb1a8417246858d321a143ca85ed238a1ee6a23890a8f2b270432145e99ec2417c8568a39222e0a842f4465987720f2c32c87b88eb70224183473b845e089c11b814706ae48c418a46f78116288a0ebc01503ad1b1e13b8d32877f1f8c1df46bb8d32005a34ec7e510ad1a5602392d08d1701a4669467d86d62272322c1092be918be68080968c531a2c52b45ff84aa167c599808b1a29173e5bf88308b570124553429984ee0a621dfc6f7077d01ae309806a8b3b2a5c51b4415882a2d9a2bec9d7024a05bc5eb87df257d156e2be95d28a4f1144108445f90261672123c6af047902d623280b508bd09163fe87f71919090e1218245048e2b5a261c08b0739111653b959a84ff347c6878fbb03da40120bbc9a70b9e149200bc177088a2f6c2ad834918721a3c16982cf0986005c6308643071e43748338fbd223a027c1ec827f0851005e0bb8445069229d434a8685002e260c09187b4802f20240bb8445069229d434786950d0a1ea400b87b50b560c1a261c68f02ee29d434a86850c461efc57841778d1e1a540378423238a28642ad800f002605dc3118bdb15e255cc3888bd90f4505de1a48c3906d61a3c03781771726091c336852705ee332a222c3490d1e18a4222891f0a46130a2d9c15709b5130e5af95390bfd11161a48c390d1e317c40285b31726091c1fc88b3124e29d434a86850cda2f6c2618445149918a61a48c390b662e4c123868f0cda18a404582f7296e2bc4293462985a60d243478b0f123e147ca5b8fb7023a17fe04b8f608b671a3c2c0801f0116247a2d5c08b003d156e1a481770f69149e61c8c5f17422fea261cc5f0c461b1c35082f717f50d2618082ff0692485c48f443998c6154c62d434985fe01bc48f82a589c64e220cec849118a4dfa0b7c34901162faca4795ad02de4b8c21c864500ca18a472c890a82df0c0c17f95530116564c260838d049a01d415288b110be05bc0ce44c1860656621a4c34905fe0c0c04595932aa60e34acc44b1aa4e12c21a4c08b06060bfcaa98075069112c645c8c828693564c1268ae52536217c45882a58856473c641428d8d86397a145cb5115b212a45a9427984f21ffc4008c4084f332144038c44835731042548c42830f359c83e40cb819620143fd8cb08197313c3fb8c528107020c35a8211115d020e04186b5110e08dc1148231093210cc21b86130c3e0844672849d0b9217142e185b9030e30cc0d585fd0cde010c13c830101962cfa13cc3070d1e1a441f140cb89ca032c23f87cc8357170c2dc85c91866259c4d184810bfa00b4022891f0d7a06ac180837883571c3c0d59061223a3ee488c8a1d223e258c29841ab8e1e19f446288bf1102466c6b191a720d228bc140418781061ad424c84330515032e60285fe81071ad410892dc80a33f740288f2b010640740658187206101460289033010640742f18a4920623f7436180412ab61cec50382ad0c9e3fa48058fef00ca0b9c4d28294830f556c15082ab1fd23614805411f8bba1a72065c083135e4072028c083203a35fc7ee8f2b00a2402c15580832ab64072028c08300a201ba041c0cb0be20144258875b0e96020c08f412fa7e646546b94083851a402c09780cb14923cac0288059010640940c3848b1f3212dc0d59033205a134c8148b7111aa23243028278825f032c5248f2b0be20144152812e8107032c5248f2b010611b47cc811d00b201446cc960d145220cc7f788c722fa09e45b38e09289a12241a482d700f22b2435d44b181960144321428d81960144a234197a3aa156a041c0cb14923cac7ee819700a2020c02b82798cfe3fa20cbc0cb14923cac2f88051054204be25d8fe88107032c5248f2b278e3e6408e8fdd22ca020c419883522fa21ec9dc85ab019617c4211801300a21e8c25d8fe9051a0d1c11c8318823f570481040cb832e3cac023903101963e6425b90330d86047c049902500a2019c47f88212041047e81880cb1f3212dc81986c300a211b462f40cb832e3cac7ee80472062032c045811f054630d47f4411f8196044c08f903320623f742ef93bb125d032e08f9033032e3cac50c8475205a032c81290311fba177c496901903e6164a08fc0cb204a3f7401c90310bbe1b0c4b18ab10a62044c49640cb832e3cac57390331af640c40cb8f2b1fba032c15682a32016384c7f440cba0621b0c0cb8f2b1fba00e4023874727de18bc43c887f10fa4084327864b0c9245f4475884711d2466c0338fef0cee09e405d8795005604bc2d985af09a640a429384c10986122427c85570aa614b425892930196045c08f8fe9000e2854146492d832e3cac7ee9031054631347f44197925a40cc0cb892f859e3fba0cbd0311fba) (ReplayFast.packedGroup 6 0x8ac80a8d011e3a405c2f28303022619fc42c8fe2845708ac78e80470466065c80b86c306062f92119c08b05fe30d408a8fe3054e3fea115c197202e1b0c2ec811304563e4c17b802f12563f8c60d900f19f23f4a115c075032e405c36186230606038c69f8bec8413122c8074197832e082469f82d3059e34e2104c197202a3f4c2ef82d31f2600e41678fed041240340238821201e08ac140887923162b9c6dd9010845708248068fd3032e405415682a31ff6384c7f14209832e40547e985df05a63e4c1678fed013e4c9caad8113055a025c0de8ffa832f065c80686d10bda01bc7fd8fd309762f7c7f1419789d21b443dc411f86660c7c19a8fce81f71abc0358db4809b0134024848681bb0e2ca4f405b8a5e18d2016c19700b603ec27584e9005a1f8c3ed822b04660fa410487b70e9d016e016805b276603ea016c0dd005a047c1f4823b1626348a11dc24304763bfa121c29d00b63be415183ed01f60b3c25b8e1d08c2356211dc05b1df216d443d8823053a0a8c3018ec6823f00b41f6805b023e08ec1868d170066090c7798bb1050221f48cd83ed00b6065c8d88ee48487016c07d82cf096e090c70b93bb1aa1090e02d80fb096e04746a8423b80b60fa443283451b19047e1f48b13005a047c14389c084332b6c746411f805a0a7402b860307d234d2016c9a5005a03ec25b8dd900b6374c14e86031bbe09c42718dcd09a64f946e3800b1b8202c410c402d9a5e377c02d8dd3053a00b4674811f1bb200bc15c411f9a5e33a4017805b1ba603ec14e87ed047617d421191eb19b6047c2358a55110e2c442518b16805b016c07d829d005a012c02382430d7a0c746978ce91bbe29546e9431d848600b407d804b008e013435e831d00b60a746948d8d19c62954028431d81f6011c025802d063a0cb41f543ed80b6177c9f443eb80b60a7469b8cf11c6e295403c431d80260fac1f68314861b016c14e82a30542345a121c24307da0fa45c042b98d862952121c0fb084203ec023804b0456355448f40dd89d203ea02dc0dd125e016c0cbc4e301f5016e143805b002a03ec2f883eb0fda08ec3ed822b04660fb42d4830d0846247cb05801100261af4368849f110e184c0cb84650c8e172c18e8243057238ec1968d928573261c14e4243850e0ae4121805a861b3a141f783eb01ba1b44213428789d603ea02dc2870572037407d83eb045608cc1f48d2f1bb2336c3688daf0d0a016c25084f104150a1e08f8286857b101c0508b6e850f0a1c15cc45901f50a1e11d87ed050e221c06e83ef07d64fec07d8d2f19d2368c9058849127a138c07d8dcd1a2213a46ef4287850e4e843688dd8850f03ecb05828708d24e8435e80fb00c603746978cdb1b9a2d946d74287ac1603ec21093a10da203742f8898a81bb03ec2f887e30fda08ec3ed84b7278e05744ff811f11ce221c14380dd1bb237346e091c90a52371c26e8ddf15361e5c45240dd850e03ec11d87ed13fe221c031811f278e03ec25b829d07d60fa446780eb054233dc06e8022850f03ec07193c68487338c19f8cf681bb03ec3f187db16d2037211ac24315c22caa10cc28708da1e5208fc0fb0fb608ac9f3400591f20c3400240fb843203ec08f8a3f0d25047e3c5829d153e047408f8dd281f703ec10c878b053a08d416982b900de1af415e8d1719d2337c30182a312810af63c5821901f608d415c82bd00dd0ae615c8dab2a7a395211ac23507da0fa459d4235846a14841b58113053a0a0c1f48b2306d61a9c10c8d1307d60fb45d986ef159e0c7211ac21907da0fa42b982350a422c02353c29d05060fbc1f4875a846b0dac15c83ed07d208d22b9c08b07da34c21bcc5dd271503ee10c80fb06f215cc68b878b1de60a7451f89471ba515ce1bc80fb04321e2c14e828307d60fbc1f48a3f017a0b549fd86c51e7602243538307091e044c08f857319ed1b1607d92fd0eb21b12353c5dd0fd24aecaad88c51b5e357c6e0884901421a9a3f4cce919ee338c4988d068d8b0a7414187e907d2219a1bcc3e91626086415c878b06f203ec51f83ef07d602f416a93fb125a3524362493183da164a496c3e910ca0fac247892d1c8636bc1908e24925b0fac24783e90ae621960d8811481f703ec349cc371ad629ac69d83411ab103ee10c83eb07de52549fd886501f6376477f83411cf903ee3c5803b01f624b4349955a925b0a741a08ef91af2348a07dcdc11b5e377c32680fa90cb0fa45898b2686f3556c6d7411f8552047a10cc21910ca36ac49683eb0fda08ec1f683ef07d20de491c808b060e1b4429182d527f612044bf4379843221946d5892d07d60fb41f783e91a26022c18386d105aa2d1c1bc486587da0fa43b0839e843324b410c8a3f1ab235c41978d3684330fb41f488651d6a260c10c8cf7066633ca10cc92d0f160a741f587ed04760fbc49886d105aa4fec443896117be395c6a582191c912196593898307da0fa44d28d2310ca27061a28ce2934b0fa458949838f162a7c14e4947854217ae2f58041050221fc461841892630fbc1f48d01060d24be68091ea925b02f45358d6a924f03aca6d48e9a7c22e1a362c3e90942299235fc08b0139067630a8c2c813b049c680811314420a2401d809d11aa2314424819d059e35141518d6c833b177401d8d01022628bc4cc8a011412)) (q (ReplayFast.packedGroup 6 0x14062f785010771182630981c6804f00cc013435386a6182239dcb57071a311a295c52b0d251cde7b1955b1e651cbe52c91b6866b0cd40c3472985ca47b4464471f85f24b82384d2e90c4219622adc4e90ab51afe4d98d19065e21822a1c15702b9020e04193d11b69111e0458bcf08261afc17f8130866b104c5e7833501161afc17f8b5e866b2f3c04b8d2b066a111c9b484978a3e08f219ac349060e0cd434789971499111e28b81b3082651649e88abf0e12170c30d808308ca125c32381290a86111c27b4709a8b24f442e180831bee1b9e24b864685131b9c1444187944228740c346ed8dda0a7c15690d08dcf1b9c14f82ad1f5d1bb684782a720891b9e7d282a71f3500b6016873a8cb300b432c420f805a083a370c02d1875039e01680e68d9f00b460f46cb805a1c7a362c02d0f0d157e016855e8d4f00b4397418f805a063a30ec02d0c391a760168ca4877b00b41de45ab805a16aa149c02d05251a5601689b68d2700b451e467f805a30ba33ac02d1755051e01681468cc300b4330466f805a2722323c02d124518f601689be8c6300b43ec4607805a1c2225ac02d0969000601680008bfb00b43ae4145805a05122cdc02d0e7d166601686ec8b2f00b43734573805a1b82294c02d0c611406016860689ff00b42fe44cf805a3a5a25cc02d0b3512860168598889300b42cb4149805a0522218c02d09fd109e0168500834700b40d1413f805a04fa1aec02d099d08fe016823e816f0d7417380b687df011461a42999cd60a621f6c02d10161de42cc43eb80ce259a1e8ca0505fe2fa46a38bcd140a022c51394cf11260f440e9802d04b2022c5088bdb2b3212440708de50aa256d4a47875c87a32f3412a8be517d228445e283d117b61b0c218857d17c10fa619083391fed0ece19c8ff4830b00b4559802103090e46134930086db093467f431f983655fc168420585a60db410283350d960be4368868f0d220c0418f436d866a1b2c17c86d10d1e1a441808391063f0c7c24f8c1b06d90e463488015252e08f408681091a390db65ed8c8f2ae50cd6181809705a61a0434881b3131208148bb821b063f4a5c11e431d8e522f3211ec23d168903d63b081430d3a0c74321802d0d9a03d42cb431d9b061b541ff8d251a360c1a186c3fd035a0e9a15cc02d0d9a0eca14ed30b20f2556c89d4287805a095c482423b82e2201c4a7422b808e2082104c6af26d231220aec02d002a065c80b822b030640347e98209202a17c411d82870c2a0a740ae8ded20263c7493188990892147445288cf0f2e0aac02887571ff50a761049015030640344ff823a850f082480a8183201a08ec4ff90110306403410490150be208ec0ae9013032e405c22c8f1d1fa600cc53685e5050221f48cd91810f2e06da11dc209202a060c8068f930476116478e423b841240540cb90171fa608ec3a382ab1ff6060c80682871296403a143c11d1fa6065c80b823b0e8e0aac7fd807514da00e40c1900d041240542f8829d1fda0a1c4349010850f1854143924a853b0164202811d032e405c7e9823b0e8e0aac7fd807514da00e43279227208600141d482d713963fca143c02d0c2a0b9c41893fb09f60d543bf87a30b2e477a11dc87f108e065c80b920b1fda3f4c8d780070bca00e44b19011023a546c03a8183201a082480a85f11fa600541558a6d1ff6498c33f874d0efa20a43b242099fa6082478e85b50c46082469f8197202e3f4c36185e510fa21ec8cd8823234a3b5c25c8fed201e04f47f142099fa6060c806822b032e405c11d828708d211dc8088f9327f224cc8c5866f04125062143cfd30306403411582870476065c80b8183201a404c14e8f9308da404432682b900a21e5c1158737201e1a540de890a8573060c274900c853b3f4c0c1900d0456065c80b866f189a403c6b48fe2850f0a8c6268fe28477060c8068623032e405c36184e909c60144809879710ad06de27480508307065c80b81b7202a0a1c7c98379117e466c20d8fed117a208c361823b1e3a060c03285e31fa6556c33a8677055a0b9c2d787891ff6479c9d6862d0b7217141aa87390e2e1e8a143c1b7202a065c80b86c30bc63f4c9bf88bf233646941668fec8487178c445893e836f08ec78e8183032e37b43d541839fc63f4c0c1889b2029060e7f18183201e3f4c9bf88bb118e45f45b3848904763c7411589371ff60a7ca268e09119e0b5c1a3836d242e2a720c1cfd300823f8c0cb9017241a060c80a819b8d86281a0c1c8bb23163f4c7f1823b1e3a08ac0cb90170d9e184c4b08097174a57540c1848900863e4caad9419053e40447fd941d092e06dc0cd8c6d0f45066e01683bf0d3a165c0cd423b9fa608ec03a8d3f2ab508ee03a823b14da556a11dc23b2ab60aac7fd423b8c2a08ec01a8197202e178c3b0920d023a22fc7c9919b059a3fb48d286bd23be0e4431e423b8476065c80b82430c26071c65687b8847701d40cb90170bc6403c02c951d055629b47fd86150ec225bc0c883a3074e0d5418091df0f4508ae0cb901702260c0c115900d0bc63f4c17b823b1e3a0a1c8078cf92a3a40541558a6d1ff6185441891df06aa01441978ff2850f08ec78e82f71fa6065c80b822b201a044c60d824393f63f8a11dcfd3045640346808b2d202a2d6c7fd42338be25702115c1971fa6) (q (ReplayFast.packedGroup 6 0x13ac27481b6856b316c5c9855718c5065e27482e509d6065c25b81b7856a06dc1a083431fb50ad68498051067e453a0dbc1b702b9065e271819683db306c7a5419789d613a40f6837f082a13a427582b503da0dfc1068197068a13647e3437f841a0dfc57d8b9286ff0dfc37d8f8e83db083420d8fa320ea3f5c0f68b92883732e420ac33f068201421bfc1f117250bb6275820c856b13ac17284e909fe13a4172837f09d608ac15a841b05da3ca41a28f8c85db10a420a8a3305d910a61a2884d205d106e7ed9093068641e220acfcb09b201421bfc2e509d2422c8b084eb068a40aa1bcc341069f0d140ae42ed823a2c3a172c4e309d219b43dd82e5056a318c41986c318be32b41158dd117b50b9627482b505ca138c33687bb18c61e5c3ce914c85cb0ad4271866d09d21b0c17282ed09d21e5c3ce884d04563df2176c6c3056a138c33684e905da0b943ce907a85db1b0c336879705da1eec44e42ed8e5e318a172cc630e5e317a15ac5f10c262adc320800f0a2a37ba0a0c1410e8d017e3fe921105ca195402f860b082a1c8c313837e84eb26b41d3424393fe17c42ae805700d6145422741b7868a41e2062c4990a2a01aa02bc55d093100de31e81d50c39009e2408b92804b001c22c906920ce3e7482f803703da0094234906319664de2012c0071f3a417c0f690691aca4194106879d173e2e6c00bca7d0e49002ea9087ec800f001c7fe80171f22009400589ff2001002e0038ffd11ca001c7fe81b7004e40140038ffd004a17c400b8f910dba4f1c25b90090c9a17843cb800b0c7e1af4338864112721ce4a45400b804a005c7c880071ffa17ec30a800b04e23f82013c00709c63ff2012c0171f220b4c0038ffd004a17dc4854025802e3e440038ffd2326001c7fe8fd1200e402400b8f9108da40041668feb051a3c6c0038ffd002e3e4423681271bda259c04b834f11fe147c46740179fa2009c80380251e36005c80480071ffa011c1158fff1ad202547f04027804a3c6c00384591ff9009601390091fa2015c80080071ffa009480385f1023a02f400a8ffb05aa19a4062887f108e0324271827e818b21ec1a083271fc201447f886151a85015e01390091fa20094803811d005e001c7fe85e515624dd435e848b04663ffa013c0071ffa009480385f1023a1b447e884bb0d0a3f84090805705424004b06883710b50096012900911ae3f42012cfd1055e177c230887c800f001c80480171e360b3c1698feb018a3e42003c0070d7a1b0c2f19007004a3c6c4a288c511023f44013890b1fc2079e2f7875524b500967e880070d86401c33686bd08264dfc45d88c7004a3f840f38feb059a242c2f795c11ffe18145b39001091219a405d8ac30cf5079e7e8937f117e466c00386c3200e1af448588510f121d5493940259fa2010400a80650072185413a920705ae3fac121890b20022ed43a88748800f00947f58007059a3e42012cfd10082001c7c882d307e64022003c0251e36001c7f580c59fa2014e04f896c800f009478d811d000e401c7e889fd26fe3f844628ffb0c2a2124193834110b63fc40288969200100967e8890b000e401c92b85ef1a02025c5d282b52a423fc41938ffa800f00ec20985dd06f222f445f88232336001c00b900908360bb47f58ffb23464ebc33b80510b5e1e24316873905ce2f2c95140079ade3c6c00382af1fa1001e2ee811d14120de445e8823118a20f4319960d23ee001c0298055004a093c06281e70f550bb67fe8fe103363f42005c47708da4014005900080730bb4ad24017905a005c7fe80470b2602541a7401785a63e441678feb013e3f4401c882d200e177c7fd80170852235413f88bb07a611bc8c3921f2001005e1a48017191e3fea416cd011116025c368882d123d222e6808691012e33ac321872d0a46264a43ec2cf1fd5164e7e88459200e177c25b8f9115ce400450c847504fe164a43dc5e5004d14de700848b0a6e232a146c657055e0a3243cc7a309ce27ba0f5c79503d521a63f884eb01111d263a486610a01218601d803500823c1a42ccc6f2711215e024813f0a89214e08e85e52772546c43f800717751c9e18185f10e4d0ae6366801510521b542cd8b8d0571074600a86d113d1033e12c92eb002a033c0e8820c90831a3c397483f8ba61662406d5b722651fb685082a321e10a9e15390468fd3234c9b547e386961bc22e7cbe907b62f3214bc2970b9e27ca3edc76304021cac53047d9806655aa38fc5830af2582a2dbc8eb0b6d13fe7d38f97068a3f2a107c75527c617bc38b84e9126e17bc3aa88410372071c30886ad002a202c10783ed0b1a12840918303174a34ac0f084ff00861c7a1e6c3cd16ea0f4c5e143cd87b20f323e8d19f10a11ee63888d828f4f283c292475b9e7624223abc7a715c51bce2f784a10c7d0c5e274808884f70e9c00f41758b0e1c44377827b02ea45cc10686f3003e08348b986f3074d09ee377825b196a4bac18d417582ea123c4ba87110dde09ec18d83170d26004c00d875704b60e9c3ad46df85a61b7c0cf44c9802a1322001c00312391eae001932a8447000c1114795800620fa3c5c00310a51e1e00187d08eff000c48d477d92062af2301c0570c0620323aec63105351d6e00f80e50eaf0604143474fa25a1b0c895433594320cd239fc35514c1) (ReplayFast.packedGroup 6 0x411e845d1a3a037c4de416784b217f42a74161819e167c11e8551123e05843bc86af2662059c22d8015194e0fb4347866482cf202c34787b282c3167c11e891f002a033c2d085a30aa2318c2ac8b9302d631640b08167084a0c041b5859f18720fec458885f11ea4abc606834907320f8a1a4c36b169254e494d4167847a005448f86af093e19140868d1d12e9058611e8015123e05ac357805d02c2059c0cb834882cf08f400a891f02d601740b086af069216e400a816b00ba05840ea9293086e02240b381d90dce2b3a0b3c1d523aa059c021820c82cf330c29d41618d5e05840b386e91706086c0cb843708ba34721a4c975093d065e9e89293011105ae0ea86af031613148f885490fba1f4c22e82151a3a10cc25f8673032e196a067c43918b615442cf85a10aaa2e4c067891f047a202c091868f22c5033e11e8105062a185c1a480cf05fe30e2067c08b04b205ac26791770f961ddc3d38435019d05ae045867d02d608640a98dc28693022c33e8259062a23c441c941f0d4e0d240a9816b043230e230bca75110e126c3eb87df0c2e1acc65387b68df7286c84846e5aa621c3455146dd8116517c00f46db884e024a33ac6df2b9913c627887a28ccb297c39240f981f208f232ec23d05a2247a0c1c3390666060a32ac813130118fe2f686c88c670b0c16a462d9a0222ba280c6cd0a01189e4308f0f1e6e00bc7d040c7818e578c526407b902201ea30ec2d102dd182e2fb86ef0991181635886ad0d5e2ad4a8745c1a53e55fc36b40b9a72a02e411f455d8e56163a198c91f1b6a582a132c331224102ce3fd87010f41018e60d959d093d017e0128bcf00be11fc2438a4d00c6022c50288cf0d5e1b4ca394063804a29342f9865d012e044c181816f0f021f943eb86b504ca0d8c91c8c9680bf29345ed4025979e0094457802525ba009404b80b300be0094626855d09c613a43dd80632742283495288a516761a7a02fc0250166485c04b8c512741009609380b30b82144ca2c851d242e022c18184e309d6018c2ae80472466017c3ea8c350b86009488a91131f6e44346b490ac8b872d841b845c1816605ba24cc499103e050c5ae45a789d24532059c0b3083e01722c9c303109502ce26980470846164c2298455002a08ac3f780b30fca1f5c35785a70a3e4a1c04b45a788b2011c04980650a62281437b8b2d13b1164e02385748abb011c573855d0aeb23fc049455d94321a4427484eb0a96147c98381151215152e0b793a08a8f11b43e54531979e293227fc4eb02b913661df844884bf083c12f44bd82ba2c3419c832320a9031e5e68bbd018e2f121afc6132939079e53b82ab06d629c430a8015097a17bc19c832102ba3d64377848f22f60d7c1dc87830892079a25ec2ab08c70cec7be4461841a3c445c944298ee64e3c4dc441ba6ca3222204c5d124710dfe3d8837989ce242a18cc5ff12ae2e3a18ac08b16910b9629193a0856b00bc2ec8990851b17c4931427f80da06a201fc041144900f601f803d28ed09ce08a827e84df486425042079012084a02ec03109d6138c02f80f9047a144c28f851d054a0c0c04b823d26362d24a9c8b9318c230e462c8f0500b9042662b8b491726316c61c8b0f18b2318c079895081f3017c27184eb09a613a40cb86af2c0a4da424f8231021a03e49c784bd23aa152c3e9810922c617d42118013232e1e8a084c2310a961f7404c80310452081c11b8015032e47ec94f857529b221a41b58301148503e60cb805f0d5e127c6da80cd0b8616ec33280f90b32190207cc4e900be065c6da86af093e03342dd93c90846138c018823109d608a41039605193e19948db88a127b6170c084823714b62834408881929b21a2c3f8958706d6285a02fc0f900be247a07cc2ff00be00c426984e3032e08f4a8f82d10fca1f5c3ef826f0d6613ac27480f90c6a2c4c1b58a330f8e290a137d1fb156e4a44008854b0ce906de948854a81f31f940458031032e1494a6c95a32a96523c232405f8a26147c28e82a5036e017c9818c611692316461c89970e362bc407c405f832e301c9b48489036e147c15282350a3a144c62f8b0f296e31845398b4918b230e45fd86e50ffa1c6c53783e11d3e03c435088b1115a23d44ac888f0efe141c36d805e836f138c2758031041901ce2a391b3026900c60998073253a00c2099c4e913c9026e18a8cd5063101ce0938031832e13ac271919309a616ec0188073194246cc3ef872080e713ac271803112ea464c2dd91d7032e126c11e84eb09d2147c28e82a5074e242a018c4b709c613a43dd91930b8216f42dd84d309c613ac27493c70096065c01880b123ae118c09a938f020a022c172849f045e169c3f287d700e648cca6c876310c61e8a018d1930b82134c271804b032e00c4523854727ba1f4ca8f9233047900c602581b72326175c26984b709c613ac27493c7032e0ad40188f8306fe3e1c1a28f3880630ad404d803100a2409c80f8fd720461b7420486010b6a09bc3c64031856a0b34139803121d20a348ad409b9066318a018c133081200c415a809b06f2456204dc2af04de01648de809b105621fc29842738062421c8469089210a413c8269083081204cc36e8601015209cc3d2437f80a23c547928f231e4e227c79042e5a32616ec0cb80b108c62c143e141b7896e))))) (q (q (q (ReplayFast.packedGroup 6 0x141e6fb80cd0b2d015e02b87e30479029626a929b00b20292200ccb500de1002123d60f0e221b72052c7fb07c2538428380a50e36176ca2286010dfe24a441188c710e616fc48a86a30f0d03e66318b4918722a34630406f81f2091c0378859199503e618080f88ba70d5452040f980be03e41d682468b17267c2af89dc8a930ff4135449b80ce1b2a187c81914c20a5441283fd0c61091e187824717b50c3e314806f12d61a6434884b708d611d49d08a05093a168c187822b03da0bb41e7c10713710c3e9d08899140a126c187810d22e626e44d18f4a848f01bc48f86d1179e01bc48f868f048e0c0410282f90da60b3c340823d0c52005407c826b0b1622640348cad06aa26d436787850a7a008c2e18a4480df17f42e9830300de11d4533869908d618a416782ff01160e9c3ac8303288e005417f808b022a4a4428484eb09a615245288cb90c0e0f3c1898ba28a934a442a485090606185c4dc8a448c2f181c44c8cee8c0f554c59783dd133917f66ba82ff0116512c1d345d38606017403745c3819e31722a1cb0b167e355c31a454189c61eea280c6d50a0110e61ef854285fb1aec40487bb0426160c28a82fd26d2301a17ec54111b1067e00a95cf05fa067c02f80c285fb573c21c8ccb05fa067a2a0d293158910e600a8587040a10e227dc2c305e505161c1947481f31b4434884970d22147c35786d305f21a3c10281b506022f6c0ef9573113213ec6568069028a327c1cc853d0a8219bc07c458baae6008ca2a858b149501a614a806900c516ae07d96108b4733ac02b44c59a4a13143e7441b88362c6a2d0cc9d164212a464d453b90aa18ba29bc81112f11446407825b0a210e16400838525ed144617a8c0889ab093465e8e9e899f306c10444cb802a1d34414417782ee4eb2208c08b0a3e0f26502884b119d0dde02f85f505a60bfc18181132a960f2432184bb16c65404342863b2b020b442088a7928962cbc1bb87812aa626741ee959a8793017417f82d325220b3c04583030d3211d42358a792a3e132c1e4802314e25664a258a2687930f2451384e90401132e0ef833488bb44ac7b4912308ba446a262c61324d111fe045847f0a1a0534292447fa5d21a6418187e52606197222ec03511a10aae607848082cf2aa415682ab1e25013e027815081371afc04d833b02cd11062208ba6888f4a6447e928e875f154418182ff075e2df45ea85830e822fda1d7c4a30b06200c04582ff1666044c2a8856b17d22ddc5f08aab179a071497c92c524fe22d443688ab03ee0ebc94744398e2246dc2e9872e8813102451344378f8a03d4660420385a6080c075843902c6111c21b852503961d7c22dd163047910de06f80eb0872058c21b8524888f284c101c20301be03ac1809389123d0e86ae483a08873135c06a801502c614542d59403074510de0ff82030ebe16a448f443584a22c5a03dc63500f510ce16a820500dd074e7d8833f203500de31e81d3006d1096389830119cd0d8e58e8c870952322a1b0c25511dd0d2685691131ec20ad488a43359ec2443c86c91130a6e4432195cc8d188e305c4ef8b56864b005437242c187be0b02191c5e5234904a63308128840f1c4410341758dbe05d215dc0410fb10a9e17f94b0803b156c00e429b99321442068c80f01a1085e3f286c483131bb4517417783020d820b5c0490dc1059e192833d1f9d04962288898818f203437d82ad054d026e028807906461afa02fc09b037a017c0d9890a8137017c5f589e5012e04ac17f830317d618bc02f80750136242c0a9804507de139c15d8be7018e170c1b887d50e6a2782063cb3717ca2bb45e6409b97d6017c04b82ff059e059c317820116da025c092812b2b6a1f24a47890b008a181c1f7855d245e026c063416797d60de402fc05f0a3a13a45e7817702d6097c04b82bb05ee0b3c02f816726b21bbc0c49221042d05de28f805e82cf1ec43d6814d0696025a02fc1770ea6059c19a881d04be05ac14d82ff012e06cc16782d309ca53a428b8bcb06564f443b9805e82ef097c19a8bcf02d6005414d81770fba1f7c37582cf0d3618841a4808b0dc60c1c17989b0869305ac12f81770fba1f7c00a829b0dd61a6c310931705a6059c2748bcf012e0bfc59882bb155652bc0ae42bb888e061a0bbc16709d22f3c0b585f3002a0a6c34382cf05a60d24a47809702ee0bfc1ae82bb04be109215dc17718660d8c26a822f0d6a139415d4425ab6a54841e280c686930cd41678bcf02d6022c37189428537097c5e7829a82cf0cd45e7816b0f5a1ea4379869902cd0cd6348815b037a083c14dc16702d70cd429080650be60cd40de816b0d8e4d620b5c2770b8a05ac14d433589ca019401c8277012e02ac17b82d125460a5467a944b02dd07668368a3120ed05ae2e586ef13c5059e19a8bda82c30c0c4574107802a4e842288107083e1a5c23e410788a20764083853b084203a423f40cf82c20c5417f8c39070605842a880cf02d6059c5c982ff18720c543bc85a1069103e607c84f686930c0c62f88c9116a21b4458885f0f6a57bc0ab84db28ea01d462c80bd036f13140db416b82ce2a945c9416782c229d42cf823d020a033c2a881d5069211740b582d10fbe132c06f816682d715442cf823d019e0584082834914ea05aa1a4c8870fbe4a520b5c25903aa) (ReplayFast.packedGroup 6 0x4394238920b1f8500d689c8f79006a483445e88e31176231c336808b022600548a080592a220d34ab981db09120414168951f08a23794229936900c612b4216842f0fae18642cf84f90b621bdc09686250e721e4c4dc914d081a04c42488ab91cf5076e0898f7922720164a888035241a2314424866d0116038c7e18481241643941738a7116b20bfca3240e1887a19b42a8848701c211f489c8f79006a483445e88e30226122422884ad03b641dc24c82cd21c90cee0458b490606154411e8c5f271205349198c3918c6204c126879718c255bc5ed40d380de009483b8f79005e444c02e846b2286047416790e50cae23e419c833b01a60ea40ae848f229906c625e8045098206c404a8a4c89830fbc29844bdaab641da25bc4f32299126e7e19077229613ac2f5913889331f44906445b8442015c287438f871e16141c7879102b510d62c48aac884703ac243438f871e0c0c5d2815b04ae058c9378d0d023d0e3e187836104790e1e0f68a0c86f707b48b143618086164a19ac1ed08b50ca62b2933e861f0c0c96e401783da005a17dc1ed05a90bb620f84c885970b2c645839118bd0b2e6448be505fe2c643fa851f242e2d4c1b5824b00fe1c0c8c682b18a2631d2152c2090c850816949820883db1b44348868f060207b4102899683db1a44037805f0a3503ce4778361086903c607880f317f907361ae850d0935059e2898c788243048464a855b00b90486090842100b904862fa842305621fa40f6851d0a3e11d415281cd096e048403782cf012e190c6498167029629c40f98b8b071e3cec21e8335199a0f745ee42b183da0a940908cbe83db4e8409081ed11fe268a153c01b0a2a10fa0f6c5f50242073448f8475079e10849d0801500de0a9c0f687cf103e1c2c2668499121507b62fa8121039a247c23a83cf2742127450285a303d90a9e9d0801500de13140a58a04839b073423a857b123d073625b82ec838f46744f1852481a7034c037811e81a713d4069411f897a047c003833f0652414a069c06f22dd021e158811d005e07bc0c980870ca501ee28e823d038e01ec0698303002a2294346871f0cc9034e11e83ab2742267440487110b06073423e848701a61cca0e6c06f0d06356a0e3c51d047a071c2a583ab2742275c59741c78a3a0c0c3ab851d047a16140758691090d01ee28e823d0a4201ec3ac84ed038e00543488536838f564c0ab8007070e566203dc5150a3a148403d86bd27420bfc0e38b4b0d7a4e840f187892aa64a64a6788b518d231cc0b882f706b618345ff82b728aa2dcc61241c78d7a4e845a581c72aa60e3426041c78d7a1cf203dc51d047a14840e3836b00f6564c6418249122e22dc94c8c430f2656641bd8c14838f147428a85210b76071c2ab81cd274231ac641819904920bec3c9890d2b3230045158c14838f148428e85150b76071c2ac82a727420bfc0cc42a78a3a07361818301114d071e28e823d0a422d446418c4118f60c0c03d82a7072e15ac58b806f05962f8c0e68c1308fa2ffc03f830f038d16eeab29299299e22c45a88c8318e6217c181929b162e01fc467458d85fe310a2a1cae316122c742238b148a030f64ab94103a6d201a2008c0210022040a265cb0915ee0e3456c44c3853e3d4225cc0470db51236181818c886f022c25c80a2885730e42158c3901162d24126830318be4a0445889590a26316428e8c390606317c402808b18c252dc57894e0885731741f6c0cf24990d961b284f6877b13b400343658a2a518a1adc08b06062d446208bff190631a4a38842a86372d240ab8b9285fb0e0c00342cb80de1d8445942c58986552c1b4429b86aa0ff41ff8a4084eb03ac018425f80de2044265916282cf059c62541fd8ec207f40d1423fab1a2ea2107c20329d507f602b81fd0e5a2054107876723c6028c11382f5253e17442a1420f82861cb421b94eb00de03d416a41fd8ec245ba0e3c2850ed1068e02b890a829305240d1805106823c520d1c33f06863cfa0a4c15d12422712091c07f17c9040e1628102822b00640088092821713cc00340b58602045201ec03d1fa9015e00a875500ae17142e585011a49015e274825f0eaa015c037863e80af015c2f787550e2d015e272805709d213b412f87550bde1e2449381c70c861b2493186110c1e1af41f6880b060216343f1856902ba0a7401e8a1f20da3dc489b90bb054233b202bc1c70eaa2f2c3aa86430eaa071c2e496030b8a139430485ef0daa0fb408580b500ad042e0e38615041d024618094b680db178c7b48f3326fe22fc8cd8f610f3a042c1668f528027004c048806c802716f42df85f10246052418d8977091a004a0a4c5ed0baa067417c82fc812317b417b85bd0b7e54c42ea85db012217b40918c55037609aa048c35b0bda0b9c16a85bf0c2a1a2c2f88123034604fc0a480138122004a0d1c529047e54143dd406d8b7a16fc2f695310baa176c3dd85bb0c2a048c94f88310032006c03682cb06360d9416a81a311d20ef414d877903fa022c13a41a38bda175441885bd0b7e4a7c00d831b00da0d9400786150d16048c11281a30f45176e30a812305ea29a494f8831077a006c03683fd2669004e2f680130042006c94f920705ee03b416a45bf8bda16ec30a850f0ef6280c32143178e5620c217ec64305ee0bf2107c20f062d)) (q (ReplayFast.packedGroup 6 0x22c03391f90261019e0b78063011647e45968127010e340402f809f0c6a0804108861d039a110c03380a11012024c5ed848708a24d341d78bd317ea2fcc2238b7a813f2cb404595ad2b6a045409580870152027c1178431121502a65968087262e242a04fcb2d05ee05bc45c808b0a4a4b8c093806300be3404181861d01021f944fa406381162cb409580871a0208ac25c822f00c618743f2863529b1018e02e809f08d204ac04584b9045e0704596822b06ee38348fc82f7024e340418189950b52018c3f987d505a20d9c1b884eb0a2605ec05483e501a62cdc5a98b5516722cf45a6899906f9034e03a824d03d62ab413980fc81530c7454e90b4813f0174596822b06ee011c049812711fe120c2bb816e810f049c043809f011647e45af4087810e027c5ed808b169247e403a830318be30e470a824d1162217c94d851518b1028604580ab0139027e274805f14c5021e02f84e914c6022c8fc86fd06062f6c5a48c5f18c22b7c61c408193f22bc485a406382561f5c9f3402f80de058c02f924680132b8c2548b9a800b13ac0ae80051f3e00c4236907108ee41d423c907909d241ec01780330be2134c83980090c820a342fd884f207500be0028f9f006211dc83a84eb02ba13a483d847920f21e5c2f0846d20e21934361867109a624cc2db9072800b009479a80bd00ba00bc83c847509d60012017c05d005e00cc05e80251e6a19b415a903b010241c4234806305a902060178033004a3cd415a903b0d8602f4664850b20de10f424484ae805f017427580bd004a3cd40178475000900be02b907b09d6057405e80251e6a41e40178469199241d41068afb0f761e5c577830301162cd4a23819320bd00be02b907b20f21784275815d0be2009479a802f20e2134c20380a10c9a41cc0048641051a113c2fd903b207e09c4a37400980ae41ec3b0833d20bd001657d9075059e3e7c82582d502ba01bc82f81ed013e002483680870242068c002400982ba068c82f819300ea00cc53885dd135200242e6406385ce3e7c9fd8cc900c604f483740638d861764311802f00ea48dc5388063292212242b34063a71e1be43b8403b80c600ec05e828300663cd462f830301023ddc23080a91eaa0b9c65683011ee630e44aa93af161e2fec0f386491d9502a643884ed1ef9020601d8033141a10649d788bf0b5e1934327919b14623dd47aa86770e7219ec4468605027a1e241809611042a0f8a031c0330bb24aec56388bb118a22fc4638881233616d4825813d20de505c244867b0101016601d84130066176405e806325762b1c45d88c5118e22042da904b027a41bc30093b500b2505c0ec84f909121ce4240865f045a02ec23381911aed02068d3907080c7154401d80bd050600cc03182d5056e04f41738f730c0210649d78a31117e192c39c919b1b0619dc916896516323004447811705bd018e2a8803b050600cc20c93af117e16bc327864b0c92466c5188f550cee1c0c91682e713362594180888f05c22fe2029c2e905861a4a019c053006600940d8913880a700cc0298bcf2225014e83b8033004a060c89c4033800a00cc029914b024244e40378a710979014e031805302ba41dc1a285a680c713ac029d0770bca3de489c8945097a22ec45f8a712ae6461c463918b23360204872864f064621443c480d300a6129c054834c80a741dc89c8f7900a63f0cab98a7127e6450c05880e1228210bc2fd81051a9a018c1aa9415229a006ca904105816229c4019800504064aac4dd9147079e4c1c26840e1aae629c4002801523e601c430f8d4d0d16080c42b815f0a92147418640d380b20afc30f9140815306440548355073a032617a829a815341dc87c8d4d065e13b48a64081a27212f47bc90772ae629c43368033000a0b341738fc3060e047414d8b0f21f23534243832f096d00ce83b8f790d7a07b48a585e5006644e44a284bd118a22f445f81e71092238c8cd8677234a43941668fc3023a0204064807d096500ce01984eb1a9900ce0f6914b14b23de483b82f9060200cc7e182cd21ca193c35e8e5f14e255cc70888110e7d00ce18082f920ee07b48a585e514b21af47bc8033017a047416a8ab122861d941dd80d3222602a4ab9873f06aa20441778597074902a605e90772296179405440d383da452c83b85e51ef200cc35e8ab1228602f40f380a980ba126ca5d846926f5018e0ae834520ed00d60f68120800b00147e180e3000a3f0c0188034800b00d40128f7920ee034c8a58853000a439401a8025011629c4ab982e700c6353414d9464800b41dc01a80d3229617940128f79005e044c9dd864f163e410c538957307520b5c60d89cb228243e420280590009018e2758035806a0bfc2154035a272044c01a90c300c63de44fe907680c700d489c8113024e3f0c03182cf0a624394ab4907680c7049c7e18b2d006a44e48a59077149a17aa01ac11300c6450c07080351ef2049c7e1848120ee0b3c09790e4806b018c8a180e1227200d48a582cf21ca195c054891920ed0386244848b087a4502031d139011603847e1806322960b3c87281051ef2014c83b410580de444c1f7818320ed018e89c808b00c63de41f78b2d20ee060c88940e1824e11cc7bc8063229500d603a80630eda00d2031d1390bc62514462884900ea00d4070813d228e) (q (ReplayFast.packedGroup 6 0x4c0c2b1857b10dd0196031808b017a0bfc03280e32a961022032c51d00c902f624680bd00c6044c07180310eb502f624680bd17b6018c52780ff020203bc948954b2b424c0c05e82670116044c28992870aee1f0421d87d519f60d9c3ad8a1102f6134c20f850517a202a205ec0630606063479d40b39e76015c0598f6f09863cfa059d58f047d025e09f820e80b3018c04b4041862e067201dcf35007602f47b8804101663dec02c8f6100ae3df40608f770f2e12647aa832f1eb203d41a740c18076015c7be834509ce057202cc059007502ce01d806f1ec2016602b8462807703047b8803b01863dea01dcf71008200cc90688c51102066c7a386c30cda034c2ef955b016629c41668f0d0076016424340d380663d540608f710082030c7bd86c307e5030e0378a712ab5030601280bd87ea0d1427f40b3855a0a0200bc0b30602005a059c0570165005e00b8579016607b40e8838104f2580c40582130a1e030400b8551017a0c0c061823d23ae03ec61c8517027622d443684911a41030e2c180168167005c2bc80c1060602cc9ee8967018502ce06080170aa202f440583030ae20dec8e487570602071405988a7070209e497b40c383da202c17c80c10606458c19a85c1059a0c0446780e903ae15a4ab940c18b0e005a059c1ed0e2220d200fc0c3003d005e00b81ed0f75005e02b8016814b580c15284668143087408c82d8811f094c1258c410a3e2d0a014c06f1f8a17647cf82d5198a2b347d6813d1f7d00360598b9b011e003401480a5044a098405083df191632d41679230814b0304047802905ea038405280b32b7a2e6c006840119160f7c050872d17ca3224321838922220ffc2e987ae818300a405280b31736023c00680c119160f7c050872d17ca32241c48d5c818330c420040a196a6038405280b32b7a023c00680a105fe2c62014c0e1014a02ccade8b9b011e00346418c7d184e0f4c5f2802906120c2c60a868919120e2488887eb072a2d4a014c08f01c202940598b9b184e0f4c63e8c83239622a4489886d08162d4c3968029191102ce0598c5e817f018c4eb40b3811e096c00680a51906038463e842526320bfc5a98c2716321444645855307aa02868fc81231eed023e05980bf011e317c21a871310ca007a047c08f014a247c6218b9b017e02cc0068699014202f41ec8025090d02fe07080c1138e02f405f8c5e8183322c06080a51906038463e85530166310c12a92c5004a317c336892681830f6c62140b3811e029448f80e10166030405e80eb138d03060528c8301c231f40598c8b0aa6023c58c8c43001a0f6c68440bf814a320c0708c7d1916154c6218255001a2e6c36c8447258a110c33684828167023c0528c831886038405980bf173656f41ec924c817f067c608816304f502860528c831886201c07080a0816702946418c43100e038405e80eb01432e6cade80a12ace322461387110d32199a050c0a51886038463e8b9b2b7a07141c2408f81c20294621808f01162d4c5f2838d0141023e03180a5002a275c05f400d814a023c645800d0116018c5a980b31886034c2c280bf84b2037c6aa40b385fe0036052891f014a320c58c8253011e322c2a880e118fa16145cd800d1886271c36c8447017e4b14059864d0bc212948d388db08950036052808f191616145cd80e118fa071464182f5001a09b45cd808f07be322a006c08f19162c642c28b9b022e030405f80a5190612941298c0104920f9c0708c7d0b0a2e6c0e280a51906023c64587f90aa22a14544890d121e223c47d8795124a4a3c29a8137001a05e40b68c750a2e2d4a006c2bd001a0f5c46e895308961a94171408f8b06161c5cd8551014a320c48f858d01162d4c403808e814b147464480a517360414621851f16a6144c08d8c74814b00540528b1900c6275c62f40a58a3a32240828c430a3e2d4c1c0858119162a1454482b1049a3a7c458895911ea217c45b929b00fe0292070cc5f01c2049c07e8c8a824f038434c81f881fb147c07e81271886034c5a9412781c2041628e82ca81fb038407592cc81c303f40708c8281fb2c6417f8c43020a322c98180fc824311442a68526820b2c640458b5301a607542b7850881fb320c00a856d0ef20bfc62180fd12020e040cc80cf0afa0f645cd40fd85fe310c641801507da15f45cd808b16a6093c40383f9116a21b4458885f0ef215b40318145047602f40db8c7481c3044c76d856b020d034e12687fb0f120fc436c83f9116a244c5cd80d31736144c63a851d02363222069c249190502a65e68b7717d216445f040a1ab7a066204fc08b0606564c1b782fc813b022c513408786923eda040c0191585019e274854080cb022c17f94b680c7019c04591f9165a021c6808075060602840318be5166e2f34402824d07f622c442f806506da2ef2032c0a917b6018e0458d01010e2cb48fc8067014201d418180d30102018c14180652afa027c5788c61169230e4400824d06e9018e0458d01010e2cb48fc80670142018c04e408181a6022c6808087165a47e403380a105ee0c0c9d6851d0101034e59680630116340404391f900ce028417b80a9275a0272054c2f7165a021c05487e52b4a328c4b840a980ce2cb40438d010116027c485804507de2d8497187d50ded028651386552471027e100845e80cf) (ReplayFast.packedGroup 6 0x1c603884eb014902e624080b90a7d0296273851f090e08f2038c52127c6058c0b580d913ee13ac0da808900ae135c273812708fa01c4052938f1a5902ae12880aa807f29f4108403d807e0aec01e4139864e3fd200fc797143d004e0098138802b005400f40098026002201ac01300690a06009854284f3004c3ab4277802622ba139c013051503ce00980f284e3004c17241c7802a071a136c013114909ae00984ca84cf004c20d425980260f3a12ac0150a6d093600985a0849300542c54247802615220cfc013033d08fe00983628477004c1e441078026041a027c015009d08e60098330846b004c9ad423380260c62084c013021101ce0098072845b005441f421d80261c7a109c015052d084600a8708840f0054143418580260612100c0130469016e00a805a83f3004c45341f7802a19620f5c013180d079e00986f483b700543de41d980262efa0eac0130cf1074600a8cce839b005455041c580262e92088c0130221054600a81508387004c34e41c1802a237a0dbc013123d06c600a8b8283430054435419d802633320cdc015134d06660098a048327004c65440d7802a035a0c1c015194d05fe00a87ce82fb004ca9c41798026493a0b7c01515a505b600a89d282bf004c469414d802a20a20a5c01312ad04d60098134828b005425f413f8026576209ec0132bb504ee00993dc826f004c8e4412f80264faa095c0132741049e00a815e824b004c9b54123802a0f2a090c01502fd045e00a817c81db004c076411380260c1a082c01304d500ae00a802a8203004c58340ff80262bca07ec015077103d60098b0881df004c58e40e380262bda070c01315b1037e0098b0281a7004c58a40c380262c3a060c01315fd02fe0098b16817b004c58d40ab80262baa04fc01315c5022e0098ae880c700ec01982af0009004e00983030019004e031801305fe022c1d640998342008a031c01305fe01bc1b5808b0606018c11e95932aa60934402955d116a244c04c84a3013e26741238b95015631944e7841718ce081c41340ab802614546c1409f8606004c17f9553075608f41b580bf299e2e5204cc06300260bfc1b5823d01c60bdc1ad82b700de0b52031c09900c6153c04f80ab00260dac04582ff16663104aae88ad114622d44368b9916a201bc0ab8d83073a1cac05e82070e2231ec33381f7184a14542a891cb1bd60c241689293058902f60318099013e004c04582ff0a9e2e645a8836b16663104aae88b510da4a4464382c118f602f462e40ab97320bfc1ec8c40813f018c04c854f00260bfc04588031b0602ac04f8ab90116004c17f8b4300c6153c5c58c3925220dac05e8c3f0aaa539204fc06301324a442a780131b0602ac04582ff073a0054aa5806f06d6473c45688a3013e2e4c0608b9f10124a2c5cb87110b064bd43338deb0906107c5c282d108a60a648e5830913b90306031854f00260dac9488789017a26e424840bd8ad6048204fc01306d6018c04c854f1b0602aca67809e8157004c17f806f03be02f42b4409f80260dac8e788b510da360c037809f0156004c037808b16ae2d0405ec7b90ccd02ae11d840b0156081c0968c5a815730ac6318c790fce320204fc0632522022c055809f16ad02ae009836b239e22d44558063252201bc045809f062a160c9458483169e110c540409f80260dac8e788b510da070c9aa823b0816154406781210a2a31c204cc09f00260bfc1b580e30131027e0718c5c80270bfc0094069a0c201961a291208027019400980e300d2027662e8099819e567a034cc39062a0e345ed401380ca018c00a801304b202fc6aa4013813a018c17b830300ca003404581130026149432184f9013e026405e875b015603042e3858300d22d12060c0630226052c22e40bd80ba138c34c874e8133018c948954b017a1544181864300ca018c045847f29b2134c05580991e7633b205ec55100ca49ec2e1409f80260c0c321806300ca077c53883d10065004e04e806300ca044c04f80ab0026077c2f484450076417c7db86fd179a2ddc5f48a5110a60eda009c09f00260274181800d011614540bd80bd166e2f34a57840e817b1c4428a806301560c0c79d8b6319d608cc6f7861301a6081c97a801908ca575a04fc01305ee019418180bd0e22202406080c301a61974168869925ea554c275809e81a70c0c11c80150fbe14bc4be40c380ca018c18181130c6a3cec3c040c190621f6a05ec065013a004c03182f72522552c18180c100d202f44ce40c1813a018c032808b03be111451d4013813a018c17b92912a960c0c39585d10182356c25d8057002503062e8830300ca003404581df0a2a02f46438b57173e311c63c88030b6502f604581df050601945998303001a1fdc05e888f01820fec45a89130186087c5ff80070d8210dc18f8c688187019418191d304920fb44dc8125165d03066208b8b16862ae4a7840bd81162ccc181890d115a12c4620824917150276045813080cb1474181864300ca0b4c06f80e305fe022c0068a270f6a45b2032c2f705fe019428e828304ee018c1818a4f01de027400680bd17b62f345dc8729017e2dda05ec2f700ca099c031929111d2147417f95a1017a0534045814b01820cec07c40c185ee01941338063252223a417f80bd029a09dc05f81df14e102f628e808b0aee)))) (q (q (ReplayFast.packedGroup 6 0x4fc0f686bd059a00ec01982af20f241b41f9904a81631d6404cc09901621d2c06a80e5029a18e440882f9020d039605880990e96069402b82b90135035636680b1839202664f581330132139c16680130162022465681ed0d7a035407285e70d3e19dc49d88c3128a44841a0906081cb13b404c40d5802607b435e9069224e0d045c8913500ae44c2058c1ed0d7a32da04cc1331216015c4ad890b00ae03540098301002e026405880eb02f902c600b83010026242c02b80d50132001c55581e703e2167204cc0b10a3e2aac04c89b90b390356272890a81632bd406a80e5022d02561f694a3195501f605880ec80db044c17380eb05a901a602c801280cb004c036803900ae01a44fb80068073004c036803900b2447428f8077223e1b0c0064039a23a41840f6830f223e00e40c3823b008605047dc40399bda3ee401c8ded012a011400381ed090e139403240398072055440c8095008a001c1c7830f172607bcacf406d802601b403e810b08b204dc833834509d6001a09bc04708b21b0c1158059165223b40d981b9084e001c0df800d061e01741c78593047611a413c828903de0ed2085c4e908b244cc36184e9008e11640068b29061e031c11d407d89c6016428f807d008e020e2ba812a80fb13a422c805f061e056c420851701061a7c136406d8026017c22c804700b22ca40c4841080272684003801309d63d8a009c06d1eda004c09b802e8027004c036802f1ed9004e0098f6f1ed201b47b680770b3e1e240858f0b08ae2304483856103e600ea009c0571ed6177403e8f6900da3db42f9813702b23d9c0858f0b271622ec8c582cf1ea64fcc244801280fb01f4085c06d05a63db203ec0571ed61774785938b118a21241de8f0b00da3db40f782cf139a3d4a036c06d00fa00ea036c06d09ce26aa03ec4131e661cdc03e8341016501f6336810b0d7a084c16a82e700fa044a109c6c31ed5042e799803b04261aa48d18f691ede0cfc08542139ec635f449d4211a42e083618081b684030abc86441ff80ba02220fdc85d03a104b635d812d03f607fc0db41fb8e221aeca9881fa83ff1c4435d8c5483f708b41d841ebab322cbc280955283c707b44ed41cf83da296a0e5c6af04bd07260f68254837f151c09a41af83da20d20d4c1ed183106960f6801e833b07b4192419783da12aa0c7c1ed151505ae0b1816a82bf07b4648415983da35020aac1ed0dad052e0f69610826f01bc1bf412583da296208dc1af00ed041e30a821281f30aa430140f38aa210a206ec7dd042d035e05e944681a71c4c67380bd817a147c047830106d6113205ec585011d02ae11a81f9026e297413640a1aae60dca047c1630a3e095c047820d0b2a25d4050839901562ab4072823d05f21abc0e7851f00ee28340d8821b183621d48bb40ab9b8625d402b93e30a561e8a050c3c10ec220440b1851f155a0cd2047c16304ae4d0a03bc1a9005d00d60a585ff015608ca017c035035e00d40f6806f001a049401780770ece1cb427682730872065a017c03503da00bc03ec1fd0c8500be0f6806f121600d40cc82f500be06940098f3b0206226460d879308de2a1c19b802f04b101de037835100b713b408f4035806a016c02b81ed02da003409283db00be01bc538819880b7147401a81ed13a213b4272851f155a01da01ac03500b6147c03bc20103be07b40068077188e2d0c55c87f70a26147461e8a27188a270ca13407783da0034336880500ee23bc5cf8b570a26046c63c407780ee14745aa40778a26147463b85b31739016e0f6800d0cda05b411f880501e6099c28a852104e60e0c02d84a91732342c639405b813e01f405f403583da016c0d2816d006a03bc05f83db0b0a49342a9810701a500d60f6800d00b605b440283e100be069401a806f0cda12a41288a7f190e23bc2c283db04ce041caf280d70a2a31ec45888b504e631cc3b592c510be23d41c180a102e2136c466929b0446054c0ac81550e0a072429683650a06100c132405b83da0034009806f0cda016c28f825d048a289c03b8c47188a03d44e18b430a2615ec0478e5b225e30f42d48c3901ba05c48c6933b12ba257c08c8c3f11ee3a1c3c540778a3e01dc07780bd151a038203bc51f144e09140f18a2d01f222b470588a302be2a4c5478c8d16ae144c63c807709aa57f4601415f8afe094412e851f07b623bc5aa8c7f0a261dac63b88cd09b6514498c8c28824b321c25480ee81af01bc0b18257037e035c4ea405b802607b40378b8910261464291825d16f22b4498281cb00b619540c795de802707b4095851f03da057c092812b03d619b40d7819d00262a34477825101c1057e0f6815e83d707b434c81ea839707b43a58694835f09a4037881b23c506ae148811283531a640d2c1ed036d065e0048b9882db06ac07a41039816040a00ec017003902960e083c110ce114c0b6401f8602072c00f409196ae01c65f4807f01dd007e03889f709d6022400f874b0122012405282f90ca20102052c0490c2a07fc0fd827f0eba14a4318877c8123007c4fb84eb0112139c28e897b090e082411e401f93ee13ac03880570d7a139c052848702fa02443138f6d1ede3d8c00f8f68814b27dc275808900e2124c05181a880e327dc27581b5034a06bc044861500e20824267810f032e302c39a84d92339) (q (ReplayFast.packedGroup 6 0xf0400d80170082040c06d837302aa0884538881904da0f6c0fc4041803e00741e0801b002e00040f68f3b06e61abc1bd822110322cec2e78086805700741e0801f002e0dec40c8b3b0d5e08840818005027a077c0238a4d192d007e00e83c127c6015c59f401d8602007c00e8196804f1e64011cba7060a110200ec01d003607e435887df003e2044011819d04da0f6c01383c70056016408a81110c8d00ae00d83730d621f7c538873f2ae5009e00e801b03f2067413683db06e6007c3588017000207b416a87650cc6120408a8062804704b42908059045e0074355801703da000411280b9003607e41b9801f04da0f6c031401f8d9a08b43a58599029a007c3b080010c5a022431c84eb0c6e05143a580571022005c0f6809b131e1984421401f8b3218e431b801d1022007c17c800103da1704479800f1315007e31b86390b3205143a5814d0ec208b400f898f05f2010200fc74b1022005c00081ed0cc2120200ec81106f61d840008811002e0dec31686390c6e1abc0f6822d0b32076c0a2801d0902022422982090206263c1af882e803b134c408801706f6015c00086390c6e1abc0f6822d003e16640ed81451086108428a845308aa08144c7855d02a2127c15385730135006e28e8017260e005c000801b09a606a200dc51f102e005c00d837b2c06008c227801d146a5812011c017000206a200ec6af051a113c00e82148037147c00d401d8e6a066c1d287268037144c00b93070a3a289c00d96030c46005c97f801d102e00040f681a90aee210c02b828d0fc2134c20f842125921ab4113802703ba4e3c01183a702de1a7c19540278c22110c51380592c06119c13782810592294c65d80f1002605ec08e80270151006e28e801725fe007440b800103da04940af8155260e147c28981a90aee210c02c84d3083e4b24221801b0992089c00c83290b822524663837100260a040bd8119023a2ebc054402780fe279a00dc017024a205c23481cf29a24b2200bc0170a3e01141808c3906d631740678490802f0c04013851d0602005c00d8044804f0e9c0224017834a013c02e851f0602013c01382290a26013c964806b002e03ec6bb9297242a0422013c01700d600040f6804f0436144c94b8027005635dc10e8108805700ac000817d1e2101ae3b08044809f1b340228017047208f40358517018a2bf2022c02b0602011400b80991132125a00bc02b009e07fc65680950412005a04ac05d002e0dec027801700560224656814b0d5e000440888191016127c1188381002605f496c8a42809f005c027836b0602052c04e404f802e00040f6804f03962fba027c05d0daa005c05280d5017a0c0401a8c392c06015c311836b0d5e07b40d2804f01621c6492a8997012902c61ae81290b2e196c066404f802e4f8cb01802b000237dc28385970a7a14e4027844909420d6416e40a58a3e035204cc02b03fd01160be8b5f0025005e33d80168087069c01d402b979e05840158211157500ae0028b93179e0c3c0158045000e010c1808c388087317466883ec8057024c187823d0d5e2084030849e802f000417d400580b202f41c7400180020c3c0028099005608d400b826d060207e4a16800100560c041c781f9002e09b4021823b1bda015c52683dd04f1026613b800080570d840004005800206f405a800181320004311836b002e1d84002824306020e9c06b851f04da08d40fc803503be1fd4aa183f6800b000404c8761000a0c0468140058002001404c8761002e09b411a8afd0c460dac18080d7006a07e43819540800b000436680990ec2069402b81ed08f602c406e83010376039411882cd021a043c00288e90b72184c07480a51b6a00ac0a78a9081cb026406e81bb000202c436a86cd034a015c10d8bd70a2e12d454a400581320374180800101ae064402b8017059a1a2c0ef81ed0bce1af401d80050539037607280b1013200043b080f508e2226410d8db5046e03741808a5281eb039404c80010ec214940c580b10d9a11ec0d2805709ee131c074802a81cb000436a80b101ca07b41a5851708e216aa072c0b1000202643b08172816302c4000809901ab1d8457e40b180021b5404c801703da035c09d82cd05f2170418080d700ae2f6c0c881ed0bce1af44cb803b000a4c2a047c0f5188e311461e879b168500160478cc50009023e84c8ac7217501ee101865103f501ce0be803a80370cd440883a680030264000808f06020e9c408837b00f5000613a80990602023c1d3851d0062036418080b100960b340928477026a0264047801701aa0394000807309be25dc26e87a28003006c1238121024a0e1c33f81e100022edc0838949083e078a083c7390046018c44b8a9881cb012c058803101b2048418082cd024a0e1c04c808f06260f141aa8cbb05da065a06ac301011e026406a86af032e0e9a06ac031024a02c402582cd01b200ac0fa8301002e0dcc0118062816300c409284770132023c00b81ed06020be41d2881106f6298428e83731ba209b2002c00520962b1c83640a180760abc019408f813202f4180801703be026418080a1073e0d1c0da808f03da1af40ae803b006613844418495218e0d1481d40a181320c0400b88110732148c0cb837b01b602f40ef80a0811f02640da80b1013213a42728517007a023c180801703be) (ReplayFast.packedGroup 6 0x1cc026802080e7007c0104015816a003c2738014809b016428e8072802b013400a40738132144c79d813e802b13b4693400f89d602d402c84e709da003c037803f0406179c31384330f7602b400a803b178e00cc039841d090a231433480bb110226342da809101f240ea00ac0ad01720f6c24280450cd202ec4c6400f816a016400a802f09da139c0078b6b0ece04c205cc0ad07b60f5461192d70089003e3dd800f002502d60b181b509ce13b428f80b180ee0cdc3dd806780ce0082057c4151109027603b820d124e13ac57c408f80ee121a022c09d003e2f34289851f0a3a0114047409183ca00a2041c33902b9019e2a8809080970f7c0f3402783fa00aa00fc0270d32007c013c58117264854120826304d22d2461c851d0a2652dc01388b100963162013ce9f2aba009a025c17110be055c74640318062147c018813300960eb2018c04b006211b4016849d0051012e018846d08ee012c9c4802d00ce03ac0418041048622640488f4a80cf0b4c03340ad815a321c057851f16ad02be0388191015e02b4643807106d6485a038c071015a321c9838c6280e301c4077824b015a321c0068c47100a29ec0b340af8e762fa2056c0ef015712a4006400980122e62054c6c30019029600680bf24222ffa036cbc507a62dda000c00100d9020e0008082813b00040b640098002002204cc00103190036000800c812b000413840938002099a048c00104b10236000824c8113000429d408780022f92040c0010b5901f600083d080f30004a8a406b80021efa031c0010195017600081d480b700046a3404f8002224a022c001063901060008198807f0004a23402d800204aa015c0010c8500a60008112804f0004657401d8f3200ca00ccd4f101e0e542cd4011800200440748027036d0046008801909ca0de200cc01109ce00442c38583059a009c00c84e50f45006607680af015a165c123802d03850046000802700ee04b43dd92e90e2a1c3402b801900220e9c1d182f5101e32d41fe81f7003a1c1c0c287310a4900761d183a705ea306c66c40118002006401380770f761c3438a92e914fa00a4166812d0056044c1cf818100220bac0d5828f003a060c103807d08a604aa008c0010226015c166801103a20bcc0ba81ea805700040158019004e01dc3dd805700520b34096878905ea203c1fe8169084a21dc04684e9007e2f946a68d470952038a01fc03d1f120b6cab9864f12e6338419395768057009c03b8adc8033009c03b87bb14fa00a400c95cb09da00043f8851703aa4a4c24f812a804300040db40198052005401380770f760b340158019004221740eb948d023d00ae0148015004e01dc3dd82cd025a00ac276811f011a336460d88e10a8a0bd408281468073193c4b9402b80ee1eec974858f011a016a014c001004e01dc09680931bda0fac3218061036e00043ba85830e2a1c3453e803f101e0752013c2d318aa15e496f85810a3e04b400f812f03265234378811e803f315402b857925be160428f812d0722156c1d38a2700b2007c2b48a70803f0f3464b401d824619ac07e401b8002096443c4017864e01e2007c69f012100160138f888003007400d8005001e00ac01c837b070e20644f692a5037a003c00b80390d5e08841bd881900360074002802b13da007c0ef8033070e4a940c880012ae600ec0ec8028807300ac007801d00360dcc01c805915fa3cea01cc00f024a0e1c0158005002e00040f6818106d20b5401c8221035e063c30582aa807300040f682d50602007c00d83730056003c00b81df2ae6009408a876e803f058c00f402b805600e4020800f002e00040f68483008a0dec40c801d22de33f43d14045800207b40224041807200ac2788017000207b42408041008b0be45ac82d4808307b400785f9002e00042408005003a006c357837b08a620640e383a71a0a06843d140398056003c002801d00722f2c34580410d5e0dec24f88192526467428b83a08083007400780390036005c00081ed046a0dcc1c4826d0082055440c81f907b601142438ac10aa202aa022cb2900c5010600e800f0072354c00b800103da1adc00c84e9158500e602280168057003c00e801700561bbc01c82f9008201160ce82208083005c00081ed17961c5c6a991e70bee020201cc01d002e00040f686af04421c5c2fb8a628057003c0d7800506aa007400d890b195a0c04015823503f250b4136402b83da050c00b86af0362139c026400f801e32b400b81ed00020074007844f0c2649f424084430daa1b3400282d506020be49fd845b005602241d38cd701ae077c01d803906b2077c140811d1f6500e62af88668057003c30980590a2e4f42007c01703da015c3ba83010daa015c00e800f0fc21ab42f8828d08b24f8cb018005003600ac11a837303f209b438183db138900ae00b800103da05fc24f8451046e092416a400f803a015c00b81ed0002580c366800f00b20454561813d02ca24dc485400f86020be4007801d000a005c0f6800109020b5405d82f927f6121c2a880572c062b0c0e6831110f1003e00b81ed0002120416a80bb003a003c5f8929f0112049c1d3401f802e0004a744005803a0f0400d8017000207b400f804100ea0454002802b06020dcc59d82f905aa00e49d68413149a1204243865f1ac2077a020c01f003a))) (q (ReplayFast.packedGroup 6 0x4b4011836b03be02b401d81e7001e1474a67821f02b9004e0099078804b0e9c011c00306d6011401485210a3e01e401a804107f622c4444800700660acc2b483d9050613ec13c40078082001c006401d80061e241fe83a3010e34f41ab8f892aee25cc32782db09ca484c2008bc1077d006e0019573015e052401182a906863f3200bc31b02b9004e36180328017000c847801d2121001e315809280070134001800f000d000e0018bda800f00b46f0802f00ae0abc5654003800600b4003400380060174015803100a1001e007811e8007000c00580130006556c00780068017002c00780248027000c00b400b80160ab41578012802f01ec27a8046800700b4005801b0006015c0138017129a010c048955b054214ca001c053025a02b400d82d5056e002c00182f503ca0b0c9d3803880070dac01680670052020428e8689010e000c60980a500922d441428891064e1e7a029c01b005601460078050807300e401d4051805a018456589af005d006e02e805105aa00b400d82f503ca0b1c1d381c10322175c2fb8cc5002e14ca00dc051003600341b5802d0016019c01486a100a613d456585df055e16d404380e317ce21fc0c881691076021460e8bbd00aa1c741a94053805a014a02ec02d0eb2014e00787a280a300b4005804309ea00ba003c007005a0ecc8774025805a026c02b8024800f0c841968006808f00b4274809a8073003c0168acb03d200b401c833f032900e60168046805f00b4005803b067e0c9c78c4017805a0d0400b402d805a00c401684e900f601bc016801b001613ac20a8935007600cc46b8d8a805b00b4015802d0ec2017a016c02d005e0bd402e80391c2201241a0833f00a1012600580a0807300b401782f500ba01c413e804500de002cab98f8900920cfc05383db00ca1bbc0d6805300720b6a038c06f005e002c1ce83552ae60cfc05380650286123c107863280cb002c032405d810e147c020402d801e00b2017c00f005d012602482a1040101260058cdc805f0124014829b001600bc02b841509fa0574aad8345138900be0248029053601bc005870f00ba0cfc017955b00cb01cc15783c2805f002c0e98fe5005e3c7a02ec00b007655cc043955b0322017202fc05700f50126007804880bb331485d40499216015c016c00b005a001c19f895a805f33140c88086804b0fa45d6400b804a147c0058086804b0104005c08901162f3c005802500b201240d9805f000e0d1402e80c70a3e1394017405d80be0242023c05d02b9002e02c81bd038a0164023862305460ab40d98007068a0cb40388065001642e2032c05900e2071403288452481019602c82f502ed011e02c81b3005a001c19f8027006500b61998082804b2ca401682f5008e016401682610db6071408a801b004a017c209804900ea0b54212808d015a2f3c0328189055a0a7c274879921a5023602f880f01a213bc4c2402d84560164014936900590186030833f01ed018609c815c80bb0cb48514049979e016402e8027023637b4045804880bb37b402c808b05a601740158bcf00930624054804880bb00a46f6896700c2017435c809500b1022e04482ad066600ca038c2f500c5012603a806507d6022485a912515061224016c51f0059000e0018029010e019c00684a90092167c1428093072e037a024c59f011601c42a8804900ce00343508803056e0b8444a89130b49022e03b82d480e3167c0474003801a019c1f38049010e1a8404e84a901c200a41c9809f00e2027c1c984a90c56000c061808b2b7624444ac87030e85022e2cf85510ab2022c04b87e71371022e04680970115027e2cf8077196a353c2a886fd2b7649743a1409d813a00a2001c7ff0e361d14001878f231d027625480870c561ce4015859f0202027401983d3013d025e12d9318810f021c020930717b5021e020851d0082021c289813e810f021c5ed40118746007c03b86750b0e00440ba870d0e2a4ba414981f6810f021c0518b37025a2f9c1d3809716ed028e096827a810f144459b801f010e2dec0ab80770b0632d45e483d3001e0572043c01f00ee1f34288808681330bd40334087810e003ca57815d16ee0f4c25480fe80ff01645a880bf17c601fc1c68012812f055c1c5800f000d01463ac800f00a1019e0338029260e2fea03dc00f121501ce7ec8fe705423c9a033cbff01560302031d5cb001e05a403192a30e5a2f2c485406384c24a943ea91e28093094c12780e0803713ac01f81a2800b0014ab940158c5605e2007c4e7001e01dc00a801b014606d427680490eea019c19b4049801e008200dc015001e01dc27584ed0f76018c024807301b2240c00d407382d6064a031c077005f121c0104015801e01dc27584230041003e00f802f09d6054c9c48073001e121c28f8c391692265c03184db0029003e024800f0a3a13b428f85130146349c949843f0746186c03d407389d6007c017842304ba16a43f98163271214740a98c39169252dc10c8171002b144c62c400f89da139c02687bb013200a40268015001e02d40398247007e0dac2738059015a28ec6e882eb012e024204cc0b5001e013400a8073007e0dac05184e700b20bd40568a3b1ba20a541cb8a8680e7139c28e86f0809b01dc00f802e802b003c27384ed002a485c0584015816a003c00a81930122) (q (ReplayFast.packedGroup 4 0x26400b801900f5004e007802b0a3e001492480070132098400b80131e760102003c381000e000a002c06f007e001200cd521023d005e16b806280270b5c31e40038006419a008c00320bd002e0019068800b2f3c00983ff07fa002c002812d084a0042002c013001602b42128017010e0e5c1ff83fd05ea00dc3ac8004802f004c0058425002e004c043800f09ca006c06487a2802f004c00580ad084a005c0108013012e0ffc1fe8087074603ac16a8dd1041645e407382f1016d005e9c480128017005c00c800b0b060082005c00f002e002c00c80130f7613a401e92130eee04b429283a3003a0bd456a40198016003c00980ad003213943d180c9000a021a00cc013015a002c007801700321d6404387a30192374200cc0ad004e007c4dc94c501e5002e00780130016008c272953100321e8a011c0030016004c1cd8395001e005c1ff83fd242610043dd87792782353402d804f00d60bd42aa887720ea3d2c036400b80260e6c1ca800f002e02b401184e50f46002c0648024804f000c83a804b1e710096002807c8047000c00f877307be27c402789b9211100261ef8008803f000c019907500b6156402740178026007c056800f0a3e4c1c00b83df1725004e0128003001a008c009819f015a0f6c0224025874e034c011c045004a) (ReplayFast.packedGroup 2 0x2800700022dac0014001800e021c02c800500021d9c096851d03fa29c400480ac80070034015808700d2005400140018a3a04b40568045000e021c02c800500ee01fc0078069001600443cc83dd02fa02cc00081e6801f0034254826a800f148428f80130056001400781c5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35899 : (runProg 6 (evenMask 217) (s35899,get4 s35899 0) p35899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h82 h84 h86 h88 h94 h100 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3271 63),Z7110,(R u1 Z3 1)⟩,⟨Z712,Z4180,Z712,Z712⟩,⟨(R Z1655 u94 94),(R (R Z5470 u36 36) u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2597 49),Z6290,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3496,(R Z7256 u82 82),(R Z163 u36 36)⟩,⟨(R Z887 u22 22),(R (R Z4574 u36 36) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1973 u104 104),(R (R Z5782 u36 36) u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u86 Z2783 86),(R Z6531 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3739,Z7604,(R u79 Z331 79)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4827,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2210 u44 44),Z5992,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u26 Z2972 26),Z6711,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z544 79),Z3931,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u26 Z1405 26),(R (R Z5092 u36 36) u100 100),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2390,Z6136,Z2390,Z2390⟩,⟨(R u127 Z3164 127),Z6847,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,Z7144,(R u65 Z28 65)⟩,⟨(R u15 Z739 15),(R Z4242 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 Z1756 106),Z5662,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2645,Z6402,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3579,Z7320,(R u1 Z201 1)⟩,⟨Z973,(R Z4614 u38 38),Z973,Z973⟩,⟨Z2029,(R Z5806 u38 38),Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6567,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3773,Z7651,(R Z374 u24 24)⟩,⟨(R u26 Z1290 26),(R Z4870 u38 38),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6024,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3036 63),Z6739,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z593,Z4026,Z593,Z593⟩,⟨(R Z1443 u90 90),(R Z5157 u38 38),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u40 Z2468 40),(R Z6172 u82 82),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3200,(R Z6907 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R Z7184 u82 82),(R u1 Z45 1)⟩,⟨Z758,Z4458,Z758,Z758⟩,⟨Z1817,(R (R Z5713 u36 36) u100 100),Z1817,Z1817⟩,⟨(R (R Z2697 u84 84) u100 100),Z6448,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z258,Z3637,(R Z7349 u94 94),Z258⟩,⟨(R Z1048 u22 22),Z4704,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2107 u42 42),Z5870,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u40 Z2865 40),Z6608,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3827,(R Z7702 u94 94),(R u65 Z437 65)⟩,⟨(R u26 Z1306 26),(R (R Z4992 u36 36) u100 100),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2338,Z6063,Z2338,Z2338⟩,⟨(R Z3094 u44 44),Z6764,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,⟨Z1493,(R Z5245 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2529 113),(R Z6202 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3233 63),(R Z6988 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R Z7228 u82 82),(R u65 Z115 65)⟩,⟨(R u79 Z790 79),(R (R Z4516 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1919,(R (R (R Z5759 u36 36) u38 38) u100 100),Z1919,Z1919⟩,⟨(R u113 Z2738 113),Z6492,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z288,Z3689,(R Z7436 u94 94),Z288⟩,⟨(R Z1151 u24 24),Z4757,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2172 106),Z5956,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u49 Z2926 49),Z6671,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z492 106),Z3866,Z7851,(R u106 Z492 106)⟩,⟨Z1388,(R Z5026 u38 38),Z1388,Z1388⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6103 u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u108 Z3117 108),(R Z6818 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z669,Z4138,Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6231 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),Z7056,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3291 127),Z7116,(R u1 Z9 1)⟩,⟨(R Z720 u94 94),(R Z4196 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5599 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6307 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3510,(R Z7287 u82 82),(R Z167 u36 36)⟩,⟨Z935,(R (R Z4579 u36 36) u100 100),Z935,Z935⟩,⟨Z1977,(R (R Z5786 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2791,Z6536,Z2791,Z2791⟩⟩,⟨⟨(R u79 Z341 79),Z3747,Z7632,(R u79 Z341 79)⟩,⟨Z1235,(R (R Z4849 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2217 108),Z5999,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2992,Z6715,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),Z3978,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1409 26),Z5137,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2394,Z6148,Z2394,Z2394⟩,⟨Z3177,Z6881,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,Z7162,(R u65 Z32 65)⟩,⟨(R u79 Z744 79),(R (R Z4330 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1785,(R (R Z5670 u36 36) u100 100),Z1785,Z1785⟩,⟨Z2660,Z6410,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z213 1),Z3595,Z7329,(R u1 Z213 1)⟩,⟨Z980,Z4638,Z980,Z980⟩,⟨(R u40 Z2050 40),(R Z5811 u38 38),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z2826 63),Z6579,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3793,Z7664,(R u88 Z393 88)⟩,⟨(R u26 Z1294 26),(R Z4875 u38 38),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2300,Z6030,Z2300,Z2300⟩,⟨(R u127 Z3050 127),Z6746,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4036,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1447,(R Z5163 u38 38),Z1447,Z1447⟩,⟨(R Z2504 u104 104),(R Z6184 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3208,(R Z6916 u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,(R Z7190 u82 82),(R u65 Z66 65)⟩,⟨(R u15 Z762 15),Z4470,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1893 u38 38),(R Z5719 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2701 49),Z6458,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3644,Z7359,(R (R Z271 u22 22) u38 38)⟩,⟨Z1063,Z4714,Z1063,Z1063⟩,⟨(R u106 Z2115 106),(R Z5911 u94 94),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2886,Z6619,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z447 65),Z3832,(R Z7729 u94 94),(R u65 Z447 65)⟩,⟨Z1343,(R (R (R Z5012 u36 36) u38 38) u100 100),Z1343,Z1343⟩,⟨Z2343,Z6079,Z2343,Z2343⟩,⟨Z3099,Z6769,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z633 15),(R Z4088 u38 38),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1497 u94 94),(R Z5254 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2533 113),(R Z6211 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3239 63),Z7035,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,(R Z7236 u82 82),(R u65 Z126 65)⟩,⟨(R u79 Z794 79),Z4534,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1955,(R (R Z5764 u36 36) u100 100),Z1955,Z1955⟩,⟨(R u113 Z2745 113),(R Z6499 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3694,Z7475,(R u86 Z292 86)⟩,⟨(R u88 Z1158 88),Z4762,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5962 u82 82),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u113 Z2940 113),Z6692,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z506 u90 90),Z3875,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1393,Z5050,Z1393,Z1393⟩,⟨Z2378,Z6112,Z2378,Z2378⟩,⟨(R u63 Z3126 63),Z6825,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z684,(R (R Z4150 u36 36) u100 100),Z684,Z684⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6243,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3259 127),Z7067,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3295 127),(R Z7120 u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z727 15),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5611 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z6316,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3539,(R Z7291 u82 82),(R Z189 u100 100)⟩,⟨Z961,(R (R Z4586 u36 36) u100 100),Z961,Z961⟩,⟨Z1989,(R Z5791 u38 38),Z1989,Z1989⟩,⟨(R u86 Z2795 86),Z6548,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z349,Z3760,(R Z7639 u94 94),Z349⟩,⟨Z1273,(R (R Z4860 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2241,Z6014,Z2241,Z2241⟩,⟨(R u106 Z3003 106),Z6727,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z565,Z4000,Z565,Z565⟩,⟨Z1413,Z5147,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6160,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3188,Z6889,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3328,Z7171,(R u1 Z37 1)⟩,⟨(R u79 Z748 79),Z4422,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R Z5678 u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2671 u36 36),Z6420,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3616,Z7335,(R u65 Z227 65)⟩,⟨Z990,Z4680,Z990,Z990⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z5815 u38 38),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u127 Z2841 127),Z6590,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3800,Z7685,(R u1 Z414 1)⟩,⟨(R u26 Z1298 26),Z4916,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2304,(R Z6035 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3061 127),(R Z6751 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z605,Z4050,Z605,Z605⟩,⟨Z1464,Z5169,Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R (R Z6191 u82 82) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,Z6931,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z88,Z3405,(R Z7199 u82 82),Z88⟩,⟨(R u15 Z766 15),Z4490,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1899,(R Z5723 u38 38),Z1899,Z1899⟩,⟨(R u49 Z2712 49),Z6472,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3651,Z7395,(R u86 Z276 86)⟩,⟨(R u86 Z1112 86),Z4730,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5930,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u88 Z2898 88),Z6628,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z455,Z3848,Z7765,Z455⟩,⟨Z1364,(R (R Z5017 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2348,Z6090,Z2348,Z2348⟩,⟨Z3108,Z6778,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),Z4104,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,(R Z5260 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2537 113),(R Z6220 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),(R Z7041 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R (R Z7240 u82 82) u94 94),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4550,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1959,(R (R Z5774 u36 36) u100 100),Z1959,Z1959⟩,⟨(R Z2774 u38 38),(R Z6512 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3703,Z7575,(R u15 Z308 15)⟩,⟨Z1168,(R Z4771 u84 84),Z1168,Z1168⟩,⟨(R u106 Z2180 106),Z5978,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2952 113),Z6700,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3881,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1397 26),Z5056,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2382,Z6122,Z2382,Z2382⟩,⟨(R u63 Z3138 63),(R Z6829 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z690,Z4158,Z690,Z690⟩,⟨Z1606,(R (R Z5284 u38 38) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2570 113),(R Z6252 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3263 127),Z7095,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3299 127),(R Z7127 u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z732 15),(R Z4230 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5621 u38 38),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z6340,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3572,(R Z7296 u94 94),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z966 u84 84),(R Z4600 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2024 u104 104),(R Z5802 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u86 Z2799 86),Z6559,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u40 Z360 40),Z3765,Z7644,(R u40 Z360 40)⟩,⟨(R Z1285 u90 90),(R (R Z4865 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2274 108),Z6019,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4010 u36 36) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1430,(R (R Z5153 u36 36) u100 100),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6166,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3195,Z6900,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,(R Z7176 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z753 79),Z4450,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5708 u36 36) u38 38) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2684,Z6440,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3620,Z7342,(R u65 Z238 65)⟩,⟨Z1037,Z4690,Z1037,Z1037⟩,⟨Z2096,Z5834,Z2096,Z2096⟩,⟨(R u127 Z2852 127),Z6596,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3814,(R Z7694 u94 94),(R u1 Z424 1)⟩,⟨(R u26 Z1302 26),(R (R Z4956 u36 36) u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2326,Z6056,Z2326,Z2326⟩,⟨Z3071,(R Z6760 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z609 108),Z4064,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1471,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z6196 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3227 u94 94),Z6972,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,(R Z7223 u82 82),(R u1 Z92 1)⟩,⟨(R u79 Z786 79),Z4502,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1906,(R (R (R Z5755 u36 36) u38 38) u100 100),Z1906,Z1906⟩,⟨(R u113 Z2727 113),Z6488,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3666,(R Z7423 u94 94),(R u86 Z283 86)⟩,⟨Z1141,(R (R Z4741 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u106 Z2167 106),Z5942,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2912,Z6663,Z2912,Z2912⟩⟩,⟨⟨(R u26 Z473 26),Z3860,Z7793,(R u26 Z473 26)⟩,⟨Z1371,(R Z5021 u38 38),Z1371,Z1371⟩,⟨Z2364,Z6098,Z2364,Z2364⟩,⟨(R u108 Z3113 108),(R Z6807 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4112,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1512 26),(R Z5267 u84 84),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2542 49),(R Z6226 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),(R Z7050 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z147,Z3488,(R (R Z7246 u82 82) u94 94),Z147⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4558 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1969,(R (R Z5778 u36 36) u100 100),Z1969,Z1969⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6523 u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z317 15),Z3724,(R Z7585 u94 94),(R u15 Z317 15)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4775 u38 38) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2189,(R Z5987 u94 94),Z2189,Z2189⟩,⟨(R u113 Z2958 113),Z6706,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3886,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1401,(R (R Z5064 u38 38) u84 84),Z1401,Z1401⟩,⟨(R u106 Z2386 106),(R Z6128 u94 94),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3153 127),(R Z6836 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,Z4170,Z695,Z695⟩,⟨(R Z1630 u24 24),(R (R Z5454 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2593 u82 82),Z6272,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3267 63),Z7106,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3272 63),Z7112,(R u1 Z4 1)⟩,⟨Z715,Z4182,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5472 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6291,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3498,(R Z7261 u82 82),(R Z164 u36 36)⟩,⟨Z917,(R (R Z4576 u36 36) u100 100),Z917,Z917⟩,⟨(R Z1974 u104 104),(R (R Z5783 u36 36) u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,(R Z6532 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z334 79),Z3741,Z7611,(R u79 Z334 79)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4828 u36 36) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2211 u44 44),Z5994,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u26 Z2978 26),Z6712,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z545 79),(R Z3939 u38 38),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u26 Z1406 26),Z5127,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u106 Z2391 106),Z6139,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3165 127),Z6870,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3320,Z7148,(R u65 Z29 65)⟩,⟨(R u15 Z741 15),(R Z4246 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1761 u100 100),(R (R (R Z5663 u36 36) u38 38) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2647,Z6404,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3589,(R Z7321 u94 94),(R u1 Z206 1)⟩,⟨Z974,(R Z4618 u38 38),Z974,Z974⟩,⟨(R u40 Z2038 40),(R Z5807 u38 38),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z2820 63),Z6568,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3774,Z7656,(R u88 Z382 88)⟩,⟨(R u26 Z1291 26),(R Z4872 u38 38),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2287 108),Z6026,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3037 63),Z6740,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z594,Z4028,Z594,Z594⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5160 u38 38),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u40 Z2469 40),(R Z6174 u82 82),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3201,(R Z6913 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,(R Z7185 u82 82),(R u65 Z62 65)⟩,⟨(R u15 Z759 15),Z4460,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R (R Z5714 u36 36) u100 100),Z1871,Z1871⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6450 u94 94),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R Z268 u22 22),Z3639,(R Z7350 u94 94),(R Z268 u22 22)⟩,⟨(R u86 Z1051 86),Z4706,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2108 u42 42),Z5874,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u40 Z2871 40),Z6615,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3828,(R Z7709 u94 94),(R u65 Z440 65)⟩,⟨(R u26 Z1307 26),(R (R Z5002 u36 36) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2339,Z6064,Z2339,Z2339⟩,⟨(R Z3095 u44 44),Z6766,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4082 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),(R Z5247 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6203 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),(R Z6989 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,(R Z7230 u82 82),(R u65 Z116 65)⟩,⟨(R u79 Z791 79),(R Z4518 u38 38),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1920,(R (R (R Z5760 u36 36) u38 38) u100 100),Z1920,Z1920⟩,⟨(R u113 Z2739 113),(R Z6494 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3690,(R Z7440 u94 94),(R u86 Z289 86)⟩,⟨(R Z1153 u24 24),(R (R Z4758 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5958,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u49 Z2927 49),Z6672,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u106 Z498 106),Z3868,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1389,(R Z5028 u38 38),Z1389,Z1389⟩,⟨(R u106 Z2375 106),(R Z6104 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3119,Z6819,Z3119,Z3119⟩⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6232 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),(R Z7057 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3292 127),Z7117,(R u1 Z12 1)⟩,⟨(R Z721 u94 94),(R Z4202 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5606,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6308 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z172,Z3517,(R Z7288 u82 82),Z172⟩,⟨Z940,(R (R Z4580 u36 36) u100 100),Z940,Z940⟩,⟨(R u40 Z1978 40),(R (R Z5787 u36 36) u100 100),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u86 Z2792 86),Z6539,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,(R Z7633 u94 94),(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),Z4855,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2218 108),Z6000,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u106 Z2994 106),Z6719,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z556 79),Z3980,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1410 26),(R (R Z5138 u36 36) u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2398,Z6156,Z2398,Z2398⟩,⟨Z3182,Z6882,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,Z7168,(R u65 Z34 65)⟩,⟨(R u79 Z745 79),(R (R Z4332 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R (R Z5671 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,Z6412,Z2665,Z2665⟩⟩,⟨⟨Z218,Z3613,Z7331,Z218⟩,⟨Z984,Z4674,Z984,Z984⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5812 u38 38),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u127 Z2834 127),Z6580,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3794,Z7682,(R u88 Z396 88)⟩,⟨(R u26 Z1295 26),Z4910,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2301,Z6031,Z2301,Z2301⟩,⟨(R u127 Z3051 127),Z6747,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z602,Z4038,Z602,Z602⟩,⟨Z1452,(R Z5164 u38 38),Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R Z6186 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3211,Z6920,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3393,(R (R Z7191 u82 82) u94 94),(R u65 Z68 65)⟩,⟨(R u15 Z763 15),(R (R Z4474 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1894 u38 38),(R Z5720 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2705 49),Z6460,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3645,Z7361,(R (R Z272 u22 22) u38 38)⟩,⟨Z1075,Z4716,Z1075,Z1075⟩,⟨(R u106 Z2116 106),Z5914,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u88 Z2889 88),Z6620,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3842,(R Z7730 u94 94),(R u65 Z449 65)⟩,⟨Z1356,(R (R Z5013 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2344,Z6080,Z2344,Z2344⟩,⟨(R u108 Z3105 108),Z6775,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4092,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z5257 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R Z6212 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),Z7036,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,(R Z7237 u82 82),(R u65 Z127 65)⟩,⟨Z810,Z4538,Z810,Z810⟩,⟨Z1956,(R (R Z5765 u36 36) u100 100),Z1956,Z1956⟩,⟨Z2750,(R Z6500 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u86 Z293 86),Z3697,Z7487,(R u86 Z293 86)⟩,⟨(R u88 Z1161 88),Z4764,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5963 u82 82),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u113 Z2943 113),Z6695,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,⟨Z1394,Z5051,Z1394,Z1394⟩,⟨(R u106 Z2379 106),Z6118,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3127 63),Z6826,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z686,(R (R Z4152 u36 36) u100 100),Z686,Z686⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5281 u38 38) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6244,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3260 127),Z7070,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3296 127),(R Z7124 u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z728 15),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R (R Z5613 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2623 113),Z6328,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3540,(R Z7292 u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨Z963,(R (R Z4587 u36 36) u100 100),Z963,Z963⟩,⟨Z2003,(R Z5792 u38 38),Z2003,Z2003⟩,⟨Z2796,Z6555,Z2796,Z2796⟩⟩,⟨⟨Z353,Z3762,(R Z7640 u94 94),Z353⟩,⟨Z1274,(R (R Z4862 u36 36) u100 100),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6015,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u106 Z3005 106),Z6728,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z579,Z4002,Z579,Z579⟩,⟨Z1414,(R (R (R Z5148 u36 36) u38 38) u100 100),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6162,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3189,(R Z6890 u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,Z7172,(R u1 Z38 1)⟩,⟨(R u79 Z749 79),Z4426,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z5684,Z1808,Z1808⟩,⟨(R Z2672 u36 36),Z6428,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,Z7339,(R u65 Z232 65)⟩,⟨(R Z992 u24 24),Z4682,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5824,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u127 Z2846 127),Z6592,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3810,Z7686,(R u1 Z415 1)⟩,⟨(R u26 Z1299 26),Z4917,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2314,(R Z6036 u82 82),Z2314,Z2314⟩,⟨(R u127 Z3062 127),(R Z6752 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4052,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1465,Z5184,Z1465,Z1465⟩,⟨(R u49 Z2518 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3224,(R Z6960 u94 94),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3408,(R Z7215 u82 82),(R u1 Z89 1)⟩,⟨(R u15 Z767 15),Z4494,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1900,(R Z5724 u38 38),Z1900,Z1900⟩,⟨(R u49 Z2717 49),Z6480,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z277,Z3661,Z7396,Z277⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4733,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5931,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u88 Z2900 88),Z6659,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z459,Z3854,Z7766,Z459⟩,⟨Z1366,(R (R Z5018 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2351,Z6091,Z2351,Z2351⟩,⟨(R u108 Z3109 108),Z6781,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4106,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1506 26),(R Z5264 u84 84),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2538 113),(R Z6222 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z139,Z3463,(R (R Z7242 u82 82) u94 94),Z139⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4553 u36 36) u38 38) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1960,(R (R Z5775 u36 36) u100 100),Z1960,Z1960⟩,⟨(R Z2775 u22 22),(R Z6519 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3704,Z7577,(R u15 Z309 15)⟩,⟨Z1181,(R Z4772 u84 84),Z1181,Z1181⟩,⟨(R u106 Z2181 106),Z5982,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2953 113),Z6702,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3882,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1398 26),(R Z5061 u84 84),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2383,Z6124,Z2383,Z2383⟩,⟨(R u63 Z3140 63),(R Z6830 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4160,Z691,Z691⟩,⟨(R Z1627 u24 24),(R Z5303 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2572 113),Z6256,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3264,(R Z7096 u94 94),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3300 127),Z7134,(R u65 Z25 65)⟩,⟨(R u15 Z734 15),(R Z4234 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5623 u38 38),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2634 113),Z6343,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3575,Z7299,Z194⟩,⟨(R Z967 u84 84),(R Z4602 u38 38),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2025 u104 104),(R Z5803 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2800,Z6560,Z2800,Z2800⟩⟩,⟨⟨Z364,Z3767,Z7648,Z364⟩,⟨(R Z1286 u90 90),(R (R Z4866 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2275 108),Z6020,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3024 63),Z6736,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4012 u36 36) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1439,(R (R Z5154 u36 36) u100 100),Z1439,Z1439⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6167,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3196,(R Z6901 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,(R (R Z7177 u82 82) u94 94),(R u1 Z42 1)⟩,⟨(R u79 Z754 79),Z4452,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),(R (R Z5709 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2694 u100 100),Z6442,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,(R Z7343 u94 94),(R u65 Z239 65)⟩,⟨Z1038,Z4694,Z1038,Z1038⟩,⟨Z2099,Z5853,Z2099,Z2099⟩,⟨Z2855,Z6599,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3816,(R Z7695 u94 94),(R u1 Z426 1)⟩,⟨(R u26 Z1303 26),Z4980,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2327,(R Z6058 u94 94),Z2327,Z2327⟩,⟨Z3073,(R Z6761 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u108 Z610 108),Z4072,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1490,(R Z5236 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R Z6198 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3228 u94 94),Z6978,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3420,(R Z7224 u82 82),(R u1 Z101 1)⟩,⟨(R u79 Z787 79),Z4506,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,(R (R (R Z5756 u36 36) u38 38) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z6489,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z284,Z3668,Z7424,Z284⟩,⟨Z1142,Z4747,Z1142,Z1142⟩,⟨(R u106 Z2169 106),Z5947,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u49 Z2917 49),Z6664,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u26 Z476 26),Z3861,Z7804,(R u26 Z476 26)⟩,⟨Z1375,(R Z5023 u38 38),Z1375,Z1375⟩,⟨(R (R Z2369 u38 38) u42 42),Z6099,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u108 Z3114 108),Z6808,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4116,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1513 26),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2543 49),(R Z6227 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),(R Z7051 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z152,Z3489,(R (R Z7247 u82 82) u94 94),Z152⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4560 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1970,(R (R Z5779 u36 36) u100 100),Z1970,Z1970⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6524 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3733,(R Z7586 u94 94),(R u15 Z318 15)⟩,⟨(R u88 Z1216 88),(R Z4780 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2203,(R Z5988 u94 94),Z2203,Z2203⟩,⟨Z2961,Z6707,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),Z3895,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1402,(R Z5069 u84 84),Z1402,Z1402⟩,⟨(R u106 Z2387 106),Z6130,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3154 127),(R Z6837 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,Z4174,Z702,Z702⟩,⟨(R Z1631 u24 24),(R (R (R Z5464 u36 36) u38 38) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6280,Z2594,Z2594⟩,⟨(R u63 Z3268 63),(R Z7107 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3273 63),Z7114,(R u1 Z7 1)⟩,⟨(R Z718 u94 94),Z4184,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5477 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2606 49),Z6292,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3505,(R Z7268 u82 82),(R Z165 u36 36)⟩,⟨Z922,(R (R Z4577 u36 36) u100 100),Z922,Z922⟩,⟨Z1975,(R (R Z5784 u36 36) u100 100),Z1975,Z1975⟩,⟨(R u86 Z2788 86),Z6534,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3745,Z7629,(R u79 Z335 79)⟩,⟨(R u88 Z1228 88),Z4836,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2212 u44 44),Z5996,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u26 Z2983 26),Z6713,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z550 79),Z3974,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1407 26),(R (R Z5128 u36 36) u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u106 Z2392 106),Z6140,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3166 127),Z6878,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3321,Z7151,(R u65 Z30 65)⟩,⟨(R u79 Z742 79),(R Z4248 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R (R Z5668 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2654,(R Z6406 u94 94),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z211 1),Z3591,Z7322,(R u1 Z211 1)⟩,⟨Z978,Z4634,Z978,Z978⟩,⟨(R u40 Z2039 40),(R Z5808 u38 38),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z2821 63),Z6571,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3787,Z7657,(R u88 Z385 88)⟩,⟨(R u26 Z1292 26),(R Z4873 u38 38),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6027,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3045 127),Z6744,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4030,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1445 u84 84),(R Z5161 u38 38),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2477 u44 44),(R Z6176 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3202,(R Z6914 u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,(R Z7186 u82 82),(R u65 Z63 65)⟩,⟨(R u15 Z760 15),Z4462,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,(R (R Z5715 u36 36) u100 100),Z1885,Z1885⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6452 u94 94),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R Z269 u38 38),Z3641,(R Z7351 u94 94),(R Z269 u38 38)⟩,⟨(R u86 Z1052 86),Z4710,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2110 106),Z5882,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u40 Z2873 40),Z6616,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R Z7720 u94 94),(R u65 Z441 65)⟩,⟨(R u26 Z1308 26),Z5008,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2341,Z6067,Z2341,Z2341⟩,⟨(R Z3096 u44 44),Z6767,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4084 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),(R Z6204 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),(R Z6990 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3445,(R Z7234 u82 82),(R u65 Z117 65)⟩,⟨(R u79 Z792 79),Z4522,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1922,(R (R Z5762 u36 36) u100 100),Z1922,Z1922⟩,⟨(R u113 Z2743 113),(R Z6495 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3691,(R Z7441 u94 94),(R u86 Z290 86)⟩,⟨(R Z1154 u24 24),(R Z4759 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5959,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u49 Z2929 49),Z6690,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3873,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1390,Z5035,Z1390,Z1390⟩,⟨Z2376,Z6106,Z2376,Z2376⟩,⟨Z3124,Z6820,Z3124,Z3124⟩⟩,⟨⟨Z678,Z4142,Z678,Z678⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6236,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3257 127),Z7058,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3293 127),(R Z7118 u94 94),(R u1 Z18 1)⟩,⟨(R Z722 u94 94),(R Z4206 u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5608 u36 36) u38 38) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2619,Z6312,Z2619,Z2619⟩⟩,⟨⟨Z178,Z3524,(R Z7289 u82 82),Z178⟩,⟨Z941,(R (R Z4584 u36 36) u100 100),Z941,Z941⟩,⟨(R u40 Z1980 40),(R (R Z5788 u36 36) u100 100),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2793,Z6540,Z2793,Z2793⟩⟩,⟨⟨(R u79 Z344 79),Z3758,(R Z7634 u94 94),(R u79 Z344 79)⟩,⟨(R u26 Z1241 26),Z4857,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u108 Z2223 108),Z6007,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u106 Z2997 106),(R Z6720 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3982 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,(R Z5139 u38 38),Z1411,Z1411⟩,⟨Z2401,Z6158,Z2401,Z2401⟩,⟨Z3183,Z6883,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3326,Z7169,Z35⟩,⟨(R u79 Z746 79),Z4356,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R Z5676 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2668 u36 36),Z6414,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,(R Z7332 u94 94),(R u65 Z221 65)⟩,⟨Z985,Z4676,Z985,Z985⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5813 u38 38),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u127 Z2837 127),Z6587,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3795,Z7683,(R Z401 u104 104)⟩,⟨(R u26 Z1296 26),(R (R Z4911 u36 36) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2302,Z6032,Z2302,Z2302⟩,⟨(R u127 Z3056 127),(R Z6748 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z603,Z4042,Z603,Z603⟩,⟨Z1455,Z5166,Z1455,Z1455⟩,⟨(R u49 Z2510 49),(R Z6188 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,(R Z6921 u94 94),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R Z7194 u82 82),(R u65 Z70 65)⟩,⟨(R u15 Z764 15),(R Z4478 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1896 u38 38),(R Z5721 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2706 49),Z6462,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3647,Z7392,(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4718,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2119 106),Z5915,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u88 Z2892 88),Z6623,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3843,(R Z7731 u94 94),(R u65 Z450 65)⟩,⟨Z1362,(R (R Z5015 u36 36) u100 100),Z1362,Z1362⟩,⟨Z2345,Z6087,Z2345,Z2345⟩,⟨Z3106,Z6776,Z3106,Z3106⟩⟩,⟨⟨Z643,Z4098,Z643,Z643⟩,⟨(R u26 Z1501 26),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2535 113),(R Z6218 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3242 63),(R Z7037 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,(R (R Z7238 u82 82) u94 94),(R u65 Z128 65)⟩,⟨Z811,Z4542,Z811,Z811⟩,⟨Z1957,(R (R Z5766 u36 36) u100 100),Z1957,Z1957⟩,⟨Z2753,(R Z6503 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z295,Z3699,(R Z7567 u94 94),Z295⟩,⟨(R u88 Z1162 88),Z4765,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5964 u82 82),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u113 Z2946 113),Z6696,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3879,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1395 26),Z5053,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u106 Z2380 106),Z6120,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3128 63),Z6827,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,(R Z4154 u38 38),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5282 u38 38) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),Z6248,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3261 127),(R Z7071 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3297 127),(R Z7125 u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z730 15),(R (R Z4218 u38 38) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5614 u36 36) u100 100),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2624 113),Z6336,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3542,Z7294,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z964 u84 84),(R (R Z4588 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2015,(R Z5793 u38 38),Z2015,Z2015⟩,⟨(R u86 Z2797 86),Z6556,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z354,Z3763,(R Z7641 u94 94),Z354⟩,⟨(R Z1282 u90 90),(R (R Z4863 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6016,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u106 Z3008 106),(R Z6731 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z586,Z4006,Z586,Z586⟩,⟨Z1426,(R (R Z5149 u36 36) u100 100),Z1426,Z1426⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6163,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3191,Z6891,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R Z7173 u82 82),(R u1 Z39 1)⟩,⟨(R u79 Z750 79),(R (R Z4432 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z5701,Z1809,Z1809⟩,⟨(R Z2673 u36 36),Z6436,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3618,Z7340,(R u65 Z233 65)⟩,⟨(R Z995 u24 24),Z4684,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6594,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3811,Z7687,(R u1 Z420 1)⟩,⟨(R u26 Z1300 26),Z4920,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2318,Z6040,Z2318,Z2318⟩,⟨(R u127 Z3063 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4054 u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1467,Z5187,Z1467,Z1467⟩,⟨(R u49 Z2520 49),(R Z6194 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R Z3225 u94 94),Z6970,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3415,(R (R Z7216 u82 82) u94 94),(R u1 Z90 1)⟩,⟨(R u15 Z768 15),Z4498,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1901,Z5729,Z1901,Z1901⟩,⟨(R u49 Z2718 49),Z6482,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3663,(R Z7412 u94 94),(R u86 Z281 86)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4734 u84 84),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5938,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u88 Z2903 88),Z6660,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u26 Z462 26),Z3858,Z7767,(R u26 Z462 26)⟩,⟨Z1369,(R (R Z5019 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2352,Z6092,Z2352,Z2352⟩,⟨(R u108 Z3111 108),(R Z6782 u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4108,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1507 26),(R Z5265 u84 84),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2540 113),(R Z6223 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3249 127),(R Z7043 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z141,Z3465,(R (R Z7244 u82 82) u94 94),Z141⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4554 u36 36) u38 38) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1967,(R (R Z5776 u36 36) u100 100),Z1967,Z1967⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6520 u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3719,(R Z7578 u94 94),(R u15 Z314 15)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4773 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2182 106),Z5984,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2955 113),Z6703,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3883,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1399,(R Z5062 u84 84),Z1399,Z1399⟩,⟨Z2384,(R Z6126 u94 94),Z2384,Z2384⟩,⟨(R u127 Z3151 127),(R Z6831 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z692,Z4166,Z692,Z692⟩,⟨(R Z1628 u24 24),(R Z5309 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2573 113),Z6260,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3265 63),Z7097,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3316,Z7136,(R u65 Z26 65)⟩,⟨(R u15 Z735 15),(R Z4238 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5653 u36 36) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2635 113),Z6346,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3577,Z7304,(R u1 Z195 1)⟩,⟨Z969,(R Z4606 u38 38),Z969,Z969⟩,⟨(R Z2027 u104 104),(R Z5804 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2806,Z6563,Z2806,Z2806⟩⟩,⟨⟨(R u40 Z366 40),Z3769,Z7649,(R u40 Z366 40)⟩,⟨Z1287,(R (R Z4867 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6022,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3025 63),(R Z6737 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4014 u38 38),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5155 u36 36) u100 100),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6168,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3197,(R Z6905 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R Z7178 u82 82),(R u1 Z43 1)⟩,⟨(R u79 Z755 79),Z4454,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1814 u100 100),(R (R Z5711 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2695 u84 84),Z6444,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z247,Z3633,(R Z7345 u94 94),Z247⟩,⟨(R Z1045 u22 22),Z4696,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2104 u42 42),Z5863,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2859,Z6600,Z2859,Z2859⟩⟩,⟨⟨Z429,Z3817,(R Z7696 u94 94),Z429⟩,⟨(R u26 Z1304 26),(R (R Z4981 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2329,(R Z6059 u94 94),Z2329,Z2329⟩,⟨Z3082,(R Z6762 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u108 Z611 108),Z4074,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1491,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R Z6199 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3229 u94 94),Z6979,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R Z7226 u82 82),(R u1 Z103 1)⟩,⟨(R u79 Z788 79),Z4510,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1912,(R (R (R Z5757 u36 36) u38 38) u100 100),Z1912,Z1912⟩,⟨(R u113 Z2732 113),Z6490,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3670,Z7431,(R u86 Z285 86)⟩,⟨Z1145,(R Z4751 u84 84),Z1145,Z1145⟩,⟨(R u106 Z2170 106),Z5951,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u49 Z2920 49),Z6667,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3863,Z7849,(R Z481 u42 42)⟩,⟨Z1376,(R Z5024 u38 38),Z1376,Z1376⟩,⟨(R (R Z2370 u38 38) u42 42),Z6100,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3115,Z6815,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z659 79),(R Z4122 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2544 49),(R Z6228 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),(R Z7052 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z153,Z3491,(R Z7254 u82 82),Z153⟩,⟨(R u26 Z878 26),(R (R Z4568 u36 36) u100 100),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1971 u104 104),(R (R Z5780 u36 36) u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2781,(R Z6526 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z320 15),Z3735,(R Z7587 u94 94),(R u15 Z320 15)⟩,⟨(R u88 Z1218 88),(R Z4783 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2204,Z5990,Z2204,Z2204⟩,⟨Z2965,Z6708,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z539 79),Z3903,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1403,(R Z5070 u84 84),Z1403,Z1403⟩,⟨Z2388,Z6131,Z2388,Z2388⟩,⟨(R u127 Z3162 127),(R Z6838 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,Z4176,Z706,Z706⟩,⟨(R u88 Z1649 88),(R (R Z5465 u36 36) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2595 49),Z6284,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3269 63),Z7108,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3274 63),Z7115,(R u1 Z8 1)⟩,⟨Z719,Z4186,Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5598 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),Z6300,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3506,(R Z7279 u82 82),(R Z166 u36 36)⟩,⟨Z923,(R (R Z4578 u36 36) u100 100),Z923,Z923⟩,⟨(R Z1976 u104 104),(R (R Z5785 u36 36) u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u86 Z2789 86),Z6535,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3746,Z7631,(R u79 Z340 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4839 u36 36) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2214 u44 44),Z5998,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2986 u42 42),(R Z6714 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),Z3976,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1408 26),Z5134,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u106 Z2393 106),Z6147,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3175,Z6880,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3322,Z7159,(R u65 Z31 65)⟩,⟨(R u79 Z743 79),(R Z4250 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,(R (R Z5669 u36 36) u100 100),Z1782,Z1782⟩,⟨Z2658,(R Z6408 u94 94),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z212 1),Z3593,Z7324,(R u1 Z212 1)⟩,⟨Z979,Z4636,Z979,Z979⟩,⟨(R u40 Z2040 40),(R Z5810 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z2824 63),Z6572,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3791,Z7658,(R u88 Z391 88)⟩,⟨(R u26 Z1293 26),(R Z4874 u38 38),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2295,Z6028,Z2295,Z2295⟩,⟨(R u127 Z3049 127),Z6745,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4034,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5162 u38 38),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2492 108),(R Z6182 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3203,(R Z6915 u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,(R Z7187 u82 82),(R u65 Z65 65)⟩,⟨(R u15 Z761 15),Z4466,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1892 u38 38),(R (R Z5716 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2700,Z6456,Z2700,Z2700⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3642,(R Z7352 u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1053 86),Z4712,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2113 106),Z5883,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2881 u24 24),Z6618,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R Z7727 u94 94),(R u65 Z446 65)⟩,⟨Z1341,Z5010,Z1341,Z1341⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨(R Z3097 u44 44),(R Z6768 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4086 u38 38),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1496 u94 94),(R (R Z5249 u38 38) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6210 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3237 63),(R Z6991 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,(R Z7235 u82 82),(R u65 Z118 65)⟩,⟨(R u79 Z793 79),Z4524,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,(R (R Z5763 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6496 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z291,Z3692,(R Z7443 u94 94),Z291⟩,⟨(R u88 Z1156 88),Z4760,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5960,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u49 Z2932 49),Z6691,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3874,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1392,Z5047,Z1392,Z1392⟩,⟨Z2377,Z6108,Z2377,Z2377⟩,⟨(R u63 Z3125 63),Z6821,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z680,Z4146,Z680,Z680⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6242,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3258 127),Z7065,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3294 127),(R Z7119 u94 94),(R u65 Z19 65)⟩,⟨(R Z723 u94 94),(R Z4210 u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5609 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),Z6314,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3536,(R Z7290 u82 82),(R Z188 u84 84)⟩,⟨Z960,(R (R Z4585 u36 36) u100 100),Z960,Z960⟩,⟨(R u40 Z1983 40),(R Z5790 u38 38),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u86 Z2794 86),Z6547,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3759,(R Z7635 u94 94),(R u79 Z346 79)⟩,⟨(R u26 Z1242 26),(R (R (R Z4859 u36 36) u38 38) u100 100),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 Z2224 108),Z6008,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3002,Z6721,Z3002,Z3002⟩⟩,⟨⟨Z562,Z3998,Z562,Z562⟩,⟨Z1412,Z5144,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6159,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3185,(R Z6884 u82 82),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,Z7170,(R u1 Z36 1)⟩,⟨(R u79 Z747 79),Z4364,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R Z5677 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),Z6416,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3615,Z7333,(R u65 Z225 65)⟩,⟨Z986,Z4678,Z986,Z986⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5814 u38 38),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z2840 127),Z6588,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z3799,Z7684,Z406⟩,⟨(R u26 Z1297 26),(R Z4912 u38 38),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2303,(R Z6034 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3057 127),(R Z6749 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4046,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1456,Z5167,Z1456,Z1456⟩,⟨(R u49 Z2514 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3217,Z6929,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3397,(R Z7198 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z765 15),Z4482,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1897,(R Z5722 u38 38),Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6464,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z275,Z3649,Z7394,Z275⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4726,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2135,Z5922,Z2135,Z2135⟩,⟨Z2896,Z6627,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z452 65),Z3847,(R Z7732 u94 94),(R u65 Z452 65)⟩,⟨Z1363,(R (R Z5016 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2347,Z6088,Z2347,Z2347⟩,⟨(R u108 Z3107 108),Z6777,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4100,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,(R (R Z5259 u38 38) u84 84),Z1503,Z1503⟩,⟨(R u113 Z2536 113),(R Z6219 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3244 63),(R Z7040 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,(R (R Z7239 u82 82) u94 94),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4544,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1958,(R (R Z5767 u36 36) u100 100),Z1958,Z1958⟩,⟨Z2755,(R Z6511 u94 94),Z2755,Z2755⟩⟩,⟨⟨Z300,Z3701,Z7568,Z300⟩,⟨Z1167,Z4767,Z1167,Z1167⟩,⟨(R u106 Z2179 106),Z5968,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2947 113),Z6699,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3880,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1396 26),Z5055,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u106 Z2381 106),Z6121,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3137 63),Z6828,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z689,(R Z4156 u38 38),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5283 u38 38) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6250 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3262 127),Z7081,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3298 127),(R Z7126 u94 94),(R u65 Z23 65)⟩,⟨(R u15 Z731 15),(R Z4222 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5616 u36 36) u100 100),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z6338,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3543,Z7295,(R (R Z192 u84 84) u100 100)⟩,⟨(R Z965 u84 84),(R Z4598 u38 38),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2016,(R Z5795 u38 38),Z2016,Z2016⟩,⟨(R u86 Z2798 86),Z6558,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u40 Z357 40),Z3764,(R Z7642 u94 94),(R u40 Z357 40)⟩,⟨(R Z1283 u90 90),(R (R Z4864 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6018,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3013 u90 90),Z6732,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z587 u44 44),Z4008,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1427,(R (R Z5152 u36 36) u100 100),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6164,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3194,Z6899,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R Z7175 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z751 79),(R Z4434 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1810,Z5704,Z1810,Z1810⟩,⟨Z2678,Z6438,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z237 65),Z3619,Z7341,(R u65 Z237 65)⟩,⟨Z1023,Z4688,Z1023,Z1023⟩,⟨Z2095,Z5829,Z2095,Z2095⟩,⟨(R u127 Z2850 127),Z6595,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3813,(R Z7693 u94 94),(R u1 Z421 1)⟩,⟨(R u26 Z1301 26),(R (R (R Z4927 u36 36) u84 84) u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2319,Z6050,Z2319,Z2319⟩,⟨Z3068,(R Z6754 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z608,(R Z4056 u84 84),Z608,Z608⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨(R u49 Z2524 49),(R Z6195 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3226 u94 94),(R Z6971 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R Z7217 u82 82),(R u1 Z91 1)⟩,⟨(R u79 Z785 79),Z4500,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1905,(R (R (R Z5753 u36 36) u38 38) u100 100),Z1905,Z1905⟩,⟨(R u49 Z2719 49),Z6486,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z282,Z3665,Z7422,Z282⟩,⟨Z1129,Z4740,Z1129,Z1129⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5939,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z2906 u104 104),Z6662,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u26 Z471 26),Z3859,Z7768,(R u26 Z471 26)⟩,⟨Z1370,(R (R Z5020 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2358,Z6095,Z2358,Z2358⟩,⟨Z3112,Z6790,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z656 79),Z4110,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R Z5266 u84 84),Z1510,Z1510⟩,⟨Z2541,(R Z6224 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3250 127),(R Z7049 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z146,Z3467,(R (R Z7245 u82 82) u94 94),Z146⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4556 u36 36) u38 38) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1968,(R (R Z5777 u36 36) u100 100),Z1968,Z1968⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6522 u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3722,(R Z7584 u94 94),(R u15 Z315 15)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2187 106),(R Z5986 u94 94),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2956 113),Z6704,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z529 15),Z3885,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1400,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1400,Z1400⟩,⟨(R u106 Z2385 106),(R Z6127 u94 94),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3152 127),(R Z6835 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,Z4168,Z694,Z694⟩,⟨Z1629,(R Z5311 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6264,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3266 63),Z7104,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z7141,(R u65 Z27 65)⟩,⟨(R u15 Z737 15),(R Z4240 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1755 106),Z5659,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2636 113),Z6348,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3578,Z7306,(R u1 Z200 1)⟩,⟨Z972,(R Z4608 u38 38),Z972,Z972⟩,⟨(R Z2028 u104 104),(R Z5805 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2814 63),Z6566,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u40 Z368 40),Z3771,Z7650,(R u40 Z368 40)⟩,⟨(R u26 Z1289 26),(R Z4868 u38 38),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6023,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3031 63),Z6738,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4018,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5156 u36 36) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,(R Z6170 u82 82),Z2454,Z2454⟩,⟨Z3199,(R (R Z6906 u82 82) u94 94),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3365,(R Z7179 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z757 79),Z4456,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1815 u100 100),(R (R Z5712 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6446,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z249,Z3635,(R Z7347 u94 94),Z249⟩,⟨(R Z1046 u22 22),Z4698,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2105 u42 42),Z5867,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u40 Z2862 40),Z6607,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R Z7701 u94 94),(R u65 Z434 65)⟩,⟨(R u26 Z1305 26),Z4989,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2330,(R Z6060 u94 94),Z2330,Z2330⟩,⟨Z3086,(R Z6763 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z612,Z4076,Z612,Z612⟩,⟨Z1492,(R (R Z5238 u38 38) u84 84),Z1492,Z1492⟩,⟨(R u113 Z2528 113),(R Z6200 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3232 63),(R Z6983 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,(R (R Z7227 u82 82) u94 94),(R u1 Z104 1)⟩,⟨(R u79 Z789 79),(R (R Z4514 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1918,(R (R (R Z5758 u36 36) u38 38) u100 100),Z1918,Z1918⟩,⟨(R u113 Z2733 113),Z6491,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3686,(R Z7435 u94 94),(R u86 Z287 86)⟩,⟨(R Z1150 u24 24),Z4756,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2171 106),Z5954,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2921 49),Z6668,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z489 106),Z3864,Z7850,(R u106 Z489 106)⟩,⟨Z1382,(R Z5025 u38 38),Z1382,Z1382⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6102 u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u108 Z3116 108),Z6817,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4124 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2545 49),(R Z6230 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),Z7055,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z158,Z3495,(R Z7255 u82 82),Z158⟩,⟨(R u26 Z879 26),(R (R Z4573 u36 36) u100 100),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1972 u104 104),(R (R Z5781 u36 36) u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2782,(R Z6527 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R u79 Z328 79),Z3737,Z7596,(R u79 Z328 79)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4803 u36 36) u100 100),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2209,Z5991,Z2209,Z2209⟩,⟨Z2966,Z6710,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z543 79),(R Z3907 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1404,(R Z5072 u84 84),Z1404,Z1404⟩,⟨Z2389,Z6132,Z2389,Z2389⟩,⟨(R u127 Z3163 127),Z6845,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,Z4178,Z708,Z708⟩,⟨(R u88 Z1650 88),(R (R Z5469 u36 36) u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2596 49),Z6288,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3270 63),Z7109,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35899 ok35899)
