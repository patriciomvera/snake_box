import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s15692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 747672310303211528) (lf 57349) (lf 57349)) (lf 11678310534) (lf 7584211023) (lf 783712100156801052)) (node (node (lf 9597722763) (lf 801722102901522452) (lf 9597722763) (lf 9597722763)) (lf 134702322573461) (lf 3326221) (lf 963869282075574316)) (node (node (lf 12147957909) (lf 90165859663908) (lf 12147957909) (lf 12147957909)) (lf 68723839311917) (lf 3277145) (lf 122604942295052)) (node (node (lf 121508719730837) (lf 101160975892536) (lf 121508719730837) (lf 121508719730837)) (lf 5436465169) (lf 7896134284241535614992) (lf 860290895269298232))) (node (node (node (lf 1409359877) (lf 9002839845076273135624) (lf 1409359877) (lf 1409359877)) (lf 11142328850567594819598) (lf 2007221) (lf 864776897878818844)) (node (node (lf 5301739535) (lf 1098959680724140052) (lf 5301739535) (lf 5301739535)) (lf 93696104730989123407855638) (lf 3195173) (lf 119855089664044)) (node (node (lf 14429905047) (lf 828753596270444582) (lf 14429905047) (lf 14429905047)) (lf 516151) (lf 3441009) (lf 1004418175557320724)) (node (node (lf 1826977) (lf 945864778902454340) (lf 1826977) (lf 1826977)) (lf 14765670548) (lf 927825091356852248) (lf 1099000917242314812))) (node (node (node (lf 1543577607) (lf 738667310071709708) (lf 1543577607) (lf 1543577607)) (lf 100067639189650) (lf 14020102025499227619388) (lf 864790088797028392)) (node (node (lf 9731956873) (lf 90165859401764) (lf 9731956873) (lf 9731956873)) (lf 35737953542185) (lf 3440955) (lf 963869284625989684)) (node (node (lf 101715094446217) (lf 846777889042399274) (lf 101715094446217) (lf 101715094446217)) (lf 581699) (lf 3506557) (lf 1004423674189283364)) (node (lf 532513) (lf 999920078253867162) (lf 6715425574329711493144) (lf 14965997642))) (node (node (node (lf 9739988966106397196292) (lf 846753701128798220) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 64325524332597) (lf 8658067521) (lf 981890277923356712)) (node (node (lf 12013756563) (lf 828752497295687716) (lf 12013756563) (lf 12013756563)) (lf 103916399648923) (lf 3211591) (lf 1004400582565707784)) (node (node (lf 12550627467) (lf 8117396152626348228658) (lf 12550627467) (lf 12550627467)) (lf 117661570228358) (lf 819734300642836496) (lf 122608834625578)) (node (lf 88255274414894044026257412) (lf 8657772625) (lf 7600923333064909127704) (lf 630578719186059272)))) (node (node (node (node (lf 90119) (lf 828737101985300488) (lf 90119) (lf 90119)) (lf 22542605918217) (lf 202317723713616) (lf 927827290380140572)) (node (node (lf 24740957921293) (lf 7305739396888977145876) (lf 24740957921293) (lf 24740957921293)) (lf 101716973625493) (lf 3178773) (lf 100063074762796)) (node (node (lf 6641530511650192507012) (lf 945846087607533604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723570810909) (lf 3318163) (lf 122604942458892)) (node (node (lf 8117414157133615939732) (lf 945857082321141816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1728595) (lf 6641530511643681980440) (lf 122607895134264))) (node (node (node (lf 2483134469) (lf 8117414143935113560072) (lf 2483134469) (lf 2483134469)) (lf 12886327440) (lf 2023607) (lf 98959536521256)) (node (node (lf 11745239183) (lf 6936723459416915230756) (lf 11745239183) (lf 11745239183)) (lf 135801968418983) (lf 3309863) (lf 7084369478396991160372)) (node (node (lf 48929945346057) (lf 891803990382641190) (lf 48929945346057) (lf 48929945346057)) (lf 1564855) (lf 3539313) (lf 1099000914557960212)) (node (node (lf 1237135) (lf 5906186308) (lf 1237135) (lf 1237135)) (lf 48934106587207) (lf 83571205537816) (lf 122609640030276))) (node (node (node (lf 9597689991) (lf 76971182997516) (lf 9597689991) (lf 9597689991)) (lf 33538930286643) (lf 1056879) (lf 98964368425000)) (node (node (lf 720655664502898824) (lf 7305712384087305895972) (lf 720655664502898824) (lf 720655664502898824)) (lf 106115288719541) (lf 3408193) (lf 981886980865081402)) (node (node (lf 828750302635278472) (lf 1098979471933243434) (lf 828750302635278472) (lf 828750302635278472)) (lf 178125514752004) (lf 3408255) (lf 1004406082137194534)) (node (lf 10805780625) (lf 8389369947) (lf 8043591147639215128600) (lf 14965997648))) (node (node (node (lf 9740061028098951421956) (lf 6789140490831622602772) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 33538661720085) (lf 2105537) (lf 981897974504865832)) (node (node (lf 29138736029715) (lf 846766895805202468) (lf 29138736029715) (lf 29138736029715)) (lf 1548349) (lf 3342663) (lf 1004411577682149384)) (node (node (lf 33537050976269) (lf 891810587452407858) (lf 33537050976269) (lf 33537050976269)) (lf 1486230763019452426) (lf 981863889644093456) (lf 134155384815658)) (node (lf 12080947332) (lf 1585337443484827680) (lf 7896134288639582126104) (lf 666607514460258312)))) (node (node (node (node (lf 1138821) (lf 6789203534629336137736) (lf 1138821) (lf 1138821)) (lf 1333096278779019272) (lf 7852679251) (lf 85770228826140)) (node (node (lf 10537246859) (lf 846758098370002964) (lf 10537246859) (lf 10537246859)) (lf 134702859460757) (lf 3424537) (lf 963875879145439276)) (node (node (lf 10268893331) (lf 91264028852262) (lf 10268893331) (lf 10268893331)) (lf 103916399665309) (lf 3473761) (lf 1004393986301149204)) (node (node (lf 270351) (lf 1098979471933505592) (lf 270351) (lf 270351)) (lf 14698602707) (lf 7600761203478323494936) (lf 122607895248952))) (node (node (node (lf 4630814725) (lf 1098953083654373384) (lf 4630814725) (lf 4630814725)) (lf 1573008) (lf 2105589) (lf 113254932512808)) (node (node (lf 11745222791) (lf 747687703466000420) (lf 11745222791) (lf 11745222791)) (lf 9076653868811560468630) (lf 3195179) (lf 7896071253637961613364)) (node (node (lf 48930482233353) (lf 1098969576328691750) (lf 48930482233353) (lf 48930482233353)) (lf 96718788228421268288241696) (lf 3342709) (lf 1004403882979688484)) (node (lf 8191210140627507527822) (lf 1108007568553951382) (lf 864774695634173976) (lf 122608834658374))) (node (node (node (lf 11208351879) (lf 801717704452358156) (lf 11208351879) (lf 11208351879)) (lf 33538661834789) (lf 2105567) (lf 100063074762792)) (node (node (lf 5570256915) (lf 8117369123332002562084) (lf 5570256915) (lf 5570256915)) (lf 12953526455) (lf 3522881) (lf 105561438683200)) (node (node (lf 6107144219) (lf 115454224400426) (lf 6107144219) (lf 6107144219)) (lf 1630279) (lf 684626310882066448) (lf 122606687223846)) (node (lf 303139) (lf 1810651) (lf 7600878297068635340824) (lf 1004423677276291154))) (node (node (node (lf 9731907717) (lf 9002749779680795328532) (lf 9731907717) (lf 9731907717)) (lf 103916265447603) (lf 3285391) (lf 117655261069352)) (node (node (lf 10182836931262867980292) (lf 90164920090660) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 68723570860085) (lf 3359055) (lf 1099000913752653832)) (node (node (lf 86322065875085) (lf 1098976173398556722) (lf 86322065875085) (lf 86322065875085)) (lf 1695823) (lf 927820693310373904) (lf 1004411580500721714)) (node (lf 56628003282983) (lf 942183) (lf 83571206127640) (lf 6789140484234552836104)))) (node (node (node (node (lf 1204363) (lf 828737102790721544) (lf 1204363) (lf 1204363)) (lf 24741897609229) (lf 1675407238955417700) (lf 7084387479601361141788)) (node (node (lf 10537246853) (lf 1098959680724041748) (lf 10537246853) (lf 10537246853)) (lf 9002839869819446395028) (lf 3522845) (lf 113257214492716)) (node (node (lf 12282159251) (lf 801731998103519270) (lf 12282159251) (lf 12282159251)) (lf 103916332548252) (lf 3309923) (lf 1004406080929234964)) (node (node (lf 1319067) (lf 990895278289092668) (lf 1319067) (lf 1319067)) (lf 14832787605) (lf 810731499300388888) (lf 1004411581171810364))) (node (node (node (lf 10000375941) (lf 666609716570521612) (lf 10000375941) (lf 10000375941)) (lf 102816619602099) (lf 8389615707) (lf 8321859624)) (node (node (lf 44531361882121) (lf 9002758795676143108132) (lf 44531361882121) (lf 44531361882121)) (lf 31339772813337) (lf 3424567) (lf 7896134304032744914996)) (node (node (lf 84628054252200188107210760) (lf 945847186716442662) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12953559201) (lf 3219847) (lf 122606552956964)) (node (lf 270365) (lf 51133398278219) (lf 83571205570584) (lf 1004423676470984774))) (node (node (node (lf 13356032135) (lf 828739301813977100) (lf 13356032135) (lf 13356032135)) (lf 64324987412517) (lf 140753998954686) (lf 102262098051112)) (node (node (lf 12013707411) (lf 7305739405685070168100) (lf 12013707411) (lf 12013707411)) (lf 12953526425) (lf 3260741) (lf 122607492390962)) (node (node (lf 12550643867) (lf 828760192534904882) (lf 12550643867) (lf 12550643867)) (lf 12027736550504384708614) (lf 7895891089861657165840) (lf 1099000915765919782)) (node (lf 1351717) (lf 1827035) (lf 819738703387082776) (lf 5460866824533992112136))) (node (node (node (lf 1138699) (lf 81369766379540) (lf 1138699) (lf 1138699)) (lf 103915996995733) (lf 3211529) (lf 963865983540641836)) (node (node (lf 12147925139) (lf 1098968476817063972) (lf 12147925139) (lf 12147925139)) (lf 35738221977645) (lf 3293523) (lf 122604942082060)) (node (node (lf 103914654638229) (lf 9002857885863061717048) (lf 103914654638229) (lf 103914654638229)) (lf 12322920481182758518798) (lf 7600869285471334072336) (lf 122607492595762)) (node (lf 88859811120682653817520134) (lf 6778560549) (lf 927827290380107804) (lf 738665111585325064))))) (node (node (node (node (node (lf 155653) (lf 747672310840082440) (lf 155653) (lf 155653)) (lf 12215181446) (lf 7584210991) (lf 810733698323677212)) (node (node (lf 10403029131) (lf 9002812830075578630164) (lf 10403029131) (lf 10403029131)) (lf 103916265447589) (lf 3375377) (lf 98963563118636)) (node (node (lf 10537312389) (lf 945846087204864036) (lf 10537312389) (lf 10537312389)) (lf 68723839311901) (lf 3342681) (lf 1004411577950584844)) (node (node (lf 121508719730829) (lf 891813886658396216) (lf 121508719730829) (lf 121508719730829)) (lf 62127843434513) (lf 963849492611383312) (lf 1004406083345154104))) (node (node (node (lf 2483101701) (lf 846751501300236296) (lf 2483101701) (lf 2483101701)) (lf 11745419407) (lf 2023543) (lf 864776898684125212)) (node (node (lf 5301985295) (lf 1098959680724205588) (lf 5301985295) (lf 5301985295)) (lf 93696104730989123407757334) (lf 3326245) (lf 8322416684)) (node (node (lf 7896026202252887867526) (lf 828753596807315494) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 516143) (lf 3457393) (lf 122605479329812)) (node (node (lf 1269911) (lf 108857557303364) (lf 1269911) (lf 1269911)) (lf 16376283284) (lf 963853888912687128) (lf 122608834625604))) (node (node (node (lf 2617319431) (lf 738667310608580620) (lf 2617319431) (lf 2617319431)) (lf 102266662445202) (lf 114852675792889672658288700) (lf 927840484519739432)) (node (node (lf 9731940489) (lf 6789203550022498926628) (lf 9731940489) (lf 9731940489)) (lf 35737953542169) (lf 3506491) (lf 7600923351756606799930)) (node (node (lf 720660063086346376) (lf 101159633616938) (lf 720660063086346376) (lf 720660063086346376)) (lf 614467) (lf 3539325) (lf 1099000915631702052)) (node (lf 10805813401) (lf 122060556427418) (lf 7084360455804573614104) (lf 122610311200842))) (node (node (node (lf 9740061023700435124228) (lf 846753701665669132) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 31339638464533) (lf 1056881) (lf 105560632983592)) (node (node (lf 14161240211) (lf 8117396144929766834212) (lf 14161240211) (lf 14161240211)) (lf 855787295844221082) (lf 3227975) (lf 1004403881100640264)) (node (node (lf 14698111115) (lf 9002839868166017318962) (lf 14698111115) (lf 14698111115)) (lf 1630345) (lf 864770297587630096) (lf 122609640030250)) (node (lf 12080947332) (lf 1585337443753328720) (lf 7896071238244798824472) (lf 630578720528236552)))) (node (node (node (node (lf 155655) (lf 74771354435592) (lf 155655) (lf 155655)) (lf 31338833174537) (lf 1657395039200723024) (lf 963856087935975452)) (node (node (lf 9887652990688889487364) (lf 828743700263141396) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 134702591025317) (lf 3195157) (lf 927843783054671916)) (node (node (lf 3691192343) (lf 9002956954059747770404) (lf 3691192343) (lf 3691192343)) (lf 68723570745373) (lf 3375457) (lf 1004423672578670604)) (node (node (lf 8117414157133615939724) (lf 101160975990840) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12470512453668972421186) (lf 6715317487938654404632) (lf 122607895183416))) (node (node (node (lf 4630618117) (lf 74772159954952) (lf 4630618117) (lf 4630618117)) (lf 1573038) (lf 16577650871) (lf 100059182366760)) (node (node (lf 13892722831) (lf 747687702660694052) (lf 13892722831) (lf 13892722831)) (lf 9076653869361651925158) (lf 3326247) (lf 7896026217641687826484)) (node (node (lf 31337759285257) (lf 91264834371622) (lf 31337759285257) (lf 31337759285257)) (lf 1564847) (lf 3178869) (lf 1004393987374891044)) (node (node (lf 1826967) (lf 134148203823172) (lf 1826967) (lf 1826967)) (lf 118211661586583) (lf 783709901133545496) (lf 14965997636))) (node (node (node (lf 10134560903) (lf 76971719868428) (lf 10134560903) (lf 10134560903)) (lf 31339638579237) (lf 1007727) (lf 864791188308672552)) (node (node (lf 1204243) (lf 801730898994544676) (lf 1204243) (lf 1204243)) (lf 101717107974297) (lf 3440961) (lf 7896134310629814681664)) (node (node (lf 828750302635262088) (lf 103359462211626) (lf 828750302635262088) (lf 828750302635262088)) (lf 1459221259480481796) (lf 963849490866135056) (lf 122606687125542)) (node (lf 12953329817) (lf 6241869853) (lf 810731503327019032) (lf 122610311200848))) (node (node (node (lf 84122371432583) (lf 6936714443421567451156) (lf 84122371432583) (lf 84122371432583)) (lf 64325524299813) (lf 3162371) (lf 113257214492712)) (node (node (lf 29139004497941) (lf 8117414159328276348964) (lf 29139004497941) (lf 29139004497941)) (lf 35738222026797) (lf 3162443) (lf 1004418174752014344)) (node (node (lf 51129237020685) (lf 1098976173398458418) (lf 51129237020685) (lf 51129237020685)) (lf 1486237360089219082) (lf 79172353720336) (lf 1004403883919212594)) (node (lf 12080947332) (lf 843877) (lf 927825094444171288) (lf 6789068426640514777096)))) (node (node (node (node (lf 1204357) (lf 7748434226463977652232) (lf 1204357) (lf 1204357)) (lf 10994466657705893576714) (lf 7852679219) (lf 7084360458003596869660)) (node (node (lf 86321394720901) (lf 846758099175309332) (lf 86321394720901) (lf 86321394720901)) (lf 134702322458773) (lf 3490073) (lf 105560632983596)) (node (node (lf 10268893319) (lf 91264834158630) (lf 10268893319) (lf 10268893319)) (lf 106115557138589) (lf 3490145) (lf 122605478952980)) (node (node (lf 221207) (lf 9003002001051137835064) (lf 221207) (lf 221207)) (lf 14430134419) (lf 702645112269930520) (lf 1004423675531460664))) (node (node (node (lf 9463472261) (lf 9002956938666584981512) (lf 9463472261) (lf 9463472261)) (lf 1466419) (lf 2007225) (lf 117653515894824)) (node (node (lf 13892706439) (lf 7748380198661611896868) (lf 13892706439) (lf 13892706439)) (lf 1515577) (lf 3359023) (lf 8043645206227906461748)) (node (node (lf 48932092911641) (lf 7748524314949199642662) (lf 48932092911641) (lf 48932092911641)) (lf 11806492703664705601568) (lf 3252619) (lf 1004406082002976804)) (node (lf 1318945) (lf 1108007568553853078) (lf 927825091356885016) (lf 122608834707526))) (node (node (node (lf 13355835527) (lf 801717704855011340) (lf 13355835527) (lf 13355835527)) (lf 33538661834773) (lf 2105535) (lf 864793387331960872)) (node (node (lf 5570453523) (lf 9002812838871671652388) (lf 5570453523) (lf 5570453523)) (lf 12416639129) (lf 3547567) (lf 8043744299713359953998)) (node (node (lf 6107389979) (lf 5906137130) (lf 6107389979) (lf 6107389979)) (lf 47834057990151) (lf 684626311150501904) (lf 1004418176765280294)) (node (lf 319523) (lf 14832853149) (lf 7896026202248525037592) (lf 1099000918718709842))) (node (node (node (lf 10268778629) (lf 6789149498030877360148) (lf 10268778629) (lf 10268778629)) (lf 101716973740197) (lf 3350935) (lf 117656066375720)) (node (node (lf 99516071190675) (lf 90165322743844) (lf 99516071190675) (lf 99516071190675)) (lf 33539064438813) (lf 3211601) (lf 1004384090159480844)) (node (node (lf 103914386186389) (lf 1098976173398622258) (lf 103914386186389) (lf 103914386186389)) (lf 44535523139655) (lf 963849490866208784) (lf 122607492481074)) (node (lf 56628540153895) (lf 13060808270625687224354) (lf 85764860084252) (lf 6936714436824497684488)))) (node (node (node (node (lf 80273610948740) (lf 828737103596027912) (lf 80273610948740) (lf 80273610948740)) (lf 33538124898317) (lf 1675407238955417652) (lf 837755300114546716)) (node (node (lf 702640716170477700) (lf 9002902902068126203924) (lf 702640716170477700) (lf 702640716170477700)) (lf 9002857885867424645268) (lf 3490079) (lf 113258019799084)) (node (node (lf 14429642899) (lf 801731999043043366) (lf 14429642899) (lf 14429642899)) (lf 105565801316508) (lf 3285391) (lf 122605479165972)) (node (node (lf 1319063) (lf 1098981670956695612) (lf 1319063) (lf 1319063)) (lf 16443400341) (lf 819738698689347608) (lf 1004418178241675324))) (node (node (node (lf 11074117765) (lf 6125057699778824273932) (lf 11074117765) (lf 11074117765)) (lf 100617462112403) (lf 8389615675) (lf 810743593928343592)) (node (node (lf 10035389081661512728588) (lf 828752495148089380) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 35737953558569) (lf 3473719) (lf 927840486801653812)) (node (node (lf 84122774184073) (lf 91265371340838) (lf 84122774184073) (lf 84122774184073)) (lf 17248559293) (lf 3375485) (lf 122606553006116)) (node (lf 4362346521) (lf 12765696388745191374874) (lf 6641611576436974796824) (lf 1099000917913403462))) (node (node (node (lf 1122313) (lf 828739302619283468) (lf 1122313) (lf 1122313)) (lf 64324987412501) (lf 2105473) (lf 102262903357480)) (node (node (lf 14161191059) (lf 828752496356163620) (lf 14161191059) (lf 14161191059)) (lf 864792845495992472) (lf 3293509) (lf 1004384089891045384)) (node (node (lf 14698127515) (lf 828760193340211250) (lf 14698127515) (lf 14698127515)) (lf 14430101703) (lf 702640709391581200) (lf 122607492284458)) (node (lf 29140078370853) (lf 1827031) (lf 7084387477402337886232) (lf 6051162634893771505672))) (node (node (node (lf 2885787659) (lf 1098959680723828756) (lf 2885787659) (lf 2885787659)) (lf 134702859460787) (lf 3260681) (lf 819754091852234796)) (node (node (lf 99516339658901) (lf 891802891542118436) (lf 99516339658901) (lf 99516339658901)) (lf 35738221977629) (lf 3342675) (lf 1004400582834143244)) (node (node (lf 103914654638221) (lf 891813885987291192) (lf 103914654638221) (lf 103914654638221)) (lf 14899863694) (lf 7896017190651223769104) (lf 1004423675128807474)) (node (lf 88859811120685952352403462) (lf 7449927751) (lf 963856087935942684) (lf 8117306057544056471560))))) (node (node (node (node (node (lf 286725) (lf 8117315064743311228936) (lf 286725) (lf 286725)) (lf 100067236438150) (lf 7449731119) (lf 819740897712635932)) (node (node (lf 84671925944459) (lf 6936804515414115024916) (lf 84671925944459) (lf 84671925944459)) (lf 103916265447573) (lf 3457297) (lf 98964368425004)) (node (node (lf 12147990677) (lf 90165859713060) (lf 12147990677) (lf 12147990677)) (lf 33538661785629) (lf 3391835) (lf 122604942344204)) (node (node (lf 6936696433977169445004) (lf 891813887195267128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7583965201) (lf 702645107438092312) (lf 122607895085112))) (node (node (node (lf 4630585349) (lf 846751502105542664) (lf 4630585349) (lf 4630585349)) (lf 104465350049934) (lf 7986667575) (lf 7896134290838605381660)) (node (node (lf 9731956875) (lf 6567788577942053109796) (lf 9731956875) (lf 9731956875)) (lf 101717107957927) (lf 3162407) (lf 7896017207143898185774)) (node (node (lf 1253401) (lf 8117396146029278461990) (lf 1253401) (lf 1253401)) (lf 1581247) (lf 3482023) (lf 1004423673115541524)) (node (node (lf 1269903) (lf 1098987168514752580) (lf 1269903) (lf 1269903)) (lf 16376365204) (lf 981868287690604568) (lf 14965882948))) (node (node (node (lf 4764803079) (lf 747674508521160716) (lf 4764803079) (lf 4764803079)) (lf 102266796662930) (lf 14020102025499227422780) (lf 963869282075574312)) (node (node (lf 10805715085) (lf 6936777502612443775012) (lf 10805715085) (lf 10805715085)) (lf 31339638497305) (lf 3350935) (lf 864793390553235514)) (node (node (lf 828750302635278484) (lf 101160438923306) (lf 828750302635278484) (lf 828750302635278484)) (lf 680003) (lf 3359103) (lf 1004400584578973734)) (node (lf 10805813393) (lf 122060489244826) (lf 7600869289869380583448) (lf 134155384815690))) (node (node (node (lf 9740061028098481635332) (lf 76971183210508) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 64325255864357) (lf 8657969217) (lf 105561438289960)) (node (node (lf 14161436819) (lf 9002839860469435924516) (lf 14161436819) (lf 14161436819)) (lf 104466222637210) (lf 3260743) (lf 1004406080123928584)) (node (node (lf 14698373275) (lf 846774591849726002) (lf 14698373275) (lf 14698373275)) (lf 1622152) (lf 927820693310341136) (lf 14965997610)) (node (lf 1474725) (lf 1585337443753328672) (lf 864774698855563288) (lf 9002641686692668473352)))) (node (node (node (node (lf 77978150488493595035746308) (lf 74772696612872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 31338833158153) (lf 1657395039200723024) (lf 981870486713892892)) (node (node (lf 86321394720907) (lf 828743700665794580) (lf 86321394720907) (lf 86321394720907)) (lf 103915996881045) (lf 3277077) (lf 102262098051116)) (node (node (lf 5838675991) (lf 1098968476817227812) (lf 5838675991) (lf 5838675991)) (lf 106115557187765) (lf 3408225) (lf 1099000914021089292)) (node (node (lf 8117414155484147122316) (lf 1098979471933440056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12470512451469747699730) (lf 6862891440528599253016) (lf 1004418177973239864))) (node (node (node (lf 2483200005) (lf 74772696825864) (lf 2483200005) (lf 2483200005)) (lf 1425552) (lf 2023669) (lf 102258474057768)) (node (node (lf 11745222795) (lf 7305658340891777351716) (lf 11745222795) (lf 11745222795)) (lf 9076653869361651925142) (lf 3457321) (lf 819754095744565300)) (node (node (lf 48929945329673) (lf 945847186716393510) (lf 48929945329673) (lf 48929945329673)) (lf 1581121) (lf 3277173) (lf 1004400584444756004)) (node (node (lf 1564815) (lf 5906235460) (lf 1564815) (lf 1564815)) (lf 1108007568553951430) (lf 810731499300421656) (lf 122610311200836))) (node (node (node (lf 11208302727) (lf 6789203536828359393292) (lf 11208302727) (lf 11208302727)) (lf 31339638579221) (lf 14093889000144529899582) (lf 927841584031383592)) (node (node (lf 3422724115) (lf 7748434241857140441124) (lf 3422724115) (lf 3422724115)) (lf 12416639157) (lf 3473729) (lf 927847084676726848)) (node (node (lf 1269787) (lf 103359999082538) (lf 1269787) (lf 1269787)) (lf 1459221259480481796) (lf 963849490866397200) (lf 1004411579695415334)) (node (lf 12953329809) (lf 68725718605853) (lf 810731504132325400) (lf 134155384815696))) (node (node (node (lf 9731907719) (lf 738671708118220820) (lf 9731907719) (lf 9731907719)) (lf 64325524299797) (lf 3187075) (lf 113258019799080)) (node (node (lf 10182728842672787832836) (lf 9002857874867945439268) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35738222026781) (lf 3195211) (lf 122604674023432)) (node (node (lf 85837127663781805736280084) (lf 9002902918560800620594) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1810573) (lf 79173159026704) (lf 1004406082942500914)) (node (lf 1368103) (lf 942181) (lf 8043744270026546003992) (lf 6936642379230459625480)))) (node (node (node (node (lf 1138823) (lf 9002812823478508863496) (lf 1138823) (lf 1138823)) (lf 10994520702000933650442) (lf 7718199347) (lf 7896017197248293535772)) (node (node (lf 9731940485) (lf 846758099712180244) (lf 9731940485) (lf 9731940485)) (lf 9002857885867424759972) (lf 3391773) (lf 105561438289964)) (node (node (lf 12282175639) (lf 801731997700866086) (lf 12282175639) (lf 12282175639)) (lf 105565801365684) (lf 3514795) (lf 1004400583371014164)) (node (node (lf 221199) (lf 103359462277180) (lf 221199) (lf 221199)) (lf 119861130453138) (lf 702645113075236888) (lf 1099000916973879352))) (node (node (node (lf 10000343173) (lf 6051198665889813790732) (lf 10000343173) (lf 10000343173)) (lf 32439284441139) (lf 2105529) (lf 119852807585832)) (node (node (lf 13892968591) (lf 747687704002871332) (lf 13892968591) (lf 13892968591)) (lf 35737953558581) (lf 3162419) (lf 864790092018352180)) (node (node (lf 48932092846089) (lf 891803991590617126) (lf 48932092846089) (lf 48932092846089)) (lf 11806492703664705568800) (lf 3449251) (lf 122606552907812)) (node (lf 2214830105) (lf 5973401625) (lf 963853888912719896) (lf 1004418178912763974))) (node (node (node (lf 11208417415) (lf 9002812825677532119052) (lf 11208417415) (lf 11208417415)) (lf 64325524299827) (lf 2023647) (lf 963872580610506792)) (node (node (lf 10134659219) (lf 6936804524210208047140) (lf 10134659219) (lf 10134659219)) (lf 12953526453) (lf 3178821) (lf 981902374027870294)) (node (node (lf 10537361555) (lf 134148203773994) (lf 10537361555) (lf 10537361555)) (lf 12027664488512300269574) (lf 6641512492847125954576) (lf 122606687289382)) (node (lf 352291) (lf 14832853149) (lf 8043600154838469885976) (lf 134155384815704))) (node (node (node (lf 10268844169) (lf 747678907372978196) (lf 10268844169) (lf 10268844169)) (lf 101716973740181) (lf 3482023) (lf 119854284357672)) (node (node (lf 10268876947) (lf 945846087204765732) (lf 10268876947) (lf 10268876947)) (lf 68723570860077) (lf 3162451) (lf 1004392886252634124)) (node (node (lf 103914386186381) (lf 846777890384609336) (lf 103914386186381) (lf 103914386186381)) (lf 44535523139599) (lf 79172353753104) (lf 122607492530226)) (node (lf 88858040197222780681601030) (lf 7852564549) (lf 837755296490520604) (lf 738665110243147784)))) (node (node (node (node (lf 1089541) (lf 828737104132898824) (lf 1089541) (lf 1089541)) (lf 33538124849165) (lf 1675403390463279156) (lf 837755300919853084)) (node (node (lf 1171471) (lf 1098959680724090900) (lf 1171471) (lf 1171471)) (lf 1499191) (lf 3522847) (lf 117655261069356)) (node (node (lf 12282159239) (lf 9002812839971183280166) (lf 12282159239) (lf 12282159239)) (lf 532543) (lf 3375473) (lf 1004411578487455764)) (node (node (lf 1319055) (lf 1098981670956761148) (lf 1319055) (lf 1319055)) (lf 16443482261) (lf 837753097467265048) (lf 122608163684412))) (node (node (node (lf 11074183301) (lf 6567779557548658819084) (lf 11074183301) (lf 11074183301)) (lf 837769598330101906) (lf 8255135803) (lf 819750793317302312)) (node (node (lf 10035389081661512728584) (lf 90164517224484) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 35737953558553) (lf 3522871) (lf 8043744285419708792884)) (node (node (lf 101715094462613) (lf 1098969576328855590) (lf 101715094462613) (lf 101715094462613)) (lf 9445602264933595545760) (lf 3391869) (lf 1004418176631062564)) (node (lf 270361) (lf 12765696388745191309338) (lf 6715398552731947221016) (lf 14965932106))) (node (node (node (lf 22541666164741) (lf 828739303156154380) (lf 22541666164741) (lf 22541666164741)) (lf 33538930286629) (lf 8658067569) (lf 927847081589604392)) (node (node (lf 12013723795) (lf 828752496758816804) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 3342661) (lf 1004392885984198664)) (node (node (lf 12550627475) (lf 7748461271151486107698) (lf 12550627475) (lf 12550627475)) (lf 13893165191) (lf 702640709660016656) (lf 105015708942378)) (node (lf 88255274378863047984037892) (lf 1827023) (lf 837753101091291160) (lf 6567671468958578475016))) (node (node (node (lf 5033271307) (lf 6789203541226405904404) (lf 5033271307) (lf 5033271307)) (lf 99517816152213) (lf 3326217) (lf 864790088797028396)) (node (node (lf 10537345173) (lf 891802892078989348) (lf 10537345173) (lf 10537345173)) (lf 68723839311925) (lf 3178841) (lf 1004403881369075724)) (node (node (lf 103914386137229) (lf 101160439021624) (lf 103914386137229) (lf 103914386137229)) (lf 122059683840142) (lf 810727105280507920) (lf 1098983324385181746)) (node (lf 100617059360903) (lf 7986798663) (lf 85769423487004) (lf 9002749773083725561864))))) (node (node (node (node (node (lf 548869) (lf 801715503818424328) (lf 548869) (lf 548869)) (lf 31338833174565) (lf 202318730371182) (lf 864776894657429532)) (node (node (lf 24740957888523) (lf 828743699860488212) (lf 24740957888523) (lf 24740957888523)) (lf 134702859493557) (lf 3522833) (lf 963870381587218476)) (node (node (lf 12147925125) (lf 1098968476817162276) (lf 12147925125) (lf 12147925125)) (lf 68723570810925) (lf 3490139) (lf 1004418175020449804)) (node (node (lf 8117288054694580748428) (lf 101160975941688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1513271052884099088) (lf 702645107706527768) (lf 1004411580903374904))) (node (node (node (lf 1409392645) (lf 846751502642413576) (lf 1409392645) (lf 1409392645)) (lf 12953444497) (lf 2023639) (lf 963856089681149980)) (node (node (lf 9731956871) (lf 6789149506826970382372) (lf 9731956871) (lf 9731956871)) (lf 100617327796375) (lf 3211559) (lf 7896026214343152943150)) (node (node (lf 48929945346069) (lf 8117414160427787976742) (lf 48929945346069) (lf 48929945346069)) (lf 1564859) (lf 3506545) (lf 1098983322371915796)) (node (node (lf 1826971) (lf 115454224449604) (lf 1826971) (lf 1826971)) (lf 1761367) (lf 83570400231448) (lf 14965932100))) (node (node (node (lf 4765048839) (lf 747674509326467084) (lf 4765048839) (lf 4765048839)) (lf 1482805) (lf 14020102025498824769596) (lf 98963563118632)) (node (node (lf 10805715081) (lf 801730898189238308) (lf 10805715081) (lf 10805715081)) (lf 35737953443865) (lf 3375425) (lf 864793391358541882)) (node (node (lf 828746454143238280) (lf 101160975794218) (lf 828746454143238280) (lf 828746454143238280)) (lf 178127595151426) (lf 3383707) (lf 1004403883113906214)) (node (lf 12953329821) (lf 1810525) (lf 7896017195049270280216) (lf 122609640030288))) (node (node (node (lf 9740061028098951421958) (lf 6567779561946705330196) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 64325255864341) (lf 1056833) (lf 963883575726948392)) (node (node (lf 1220629) (lf 846766895268331556) (lf 1220629) (lf 1220629)) (lf 104466155454618) (lf 3293511) (lf 122604673859592)) (node (node (lf 8043618171440365453450) (lf 9002857882564526833714) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 50033081278475) (lf 963849490866176016) (lf 122610311200810)) (node (lf 1351812) (lf 1585337443753263136) (lf 864774699660869656) (lf 6051198663690790535176)))) (node (node (node (node (lf 1106053) (lf 1098953083654062088) (lf 1106053) (lf 1106053)) (lf 1333096278779019300) (lf 202318730371152) (lf 85769423519772)) (node (node (lf 9731940491) (lf 828743701202665492) (lf 9731940491) (lf 9731940491)) (lf 134702859460773) (lf 3326229) (lf 927847081589604396)) (node (node (lf 5838921751) (lf 9003001990056021557284) (lf 5838921751) (lf 5838921751)) (lf 106115557187741) (lf 3440993) (lf 1004392886789505044)) (node (node (lf 8117414157133615890572) (lf 945857082723811384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12470512453668770955282) (lf 7084252369413516525592) (lf 105015709204536))) (node (node (node (lf 4630683653) (lf 74772696924168) (lf 4630683653) (lf 4630683653)) (lf 12886327440) (lf 2023609) (lf 105557411594280)) (node (node (lf 13892706443) (lf 747687703063347236) (lf 13892706443) (lf 13892706443)) (lf 9076653869361651826838) (lf 3162411) (lf 7600923348458071916596)) (node (node (lf 48932092846101) (lf 91265371242534) (lf 48932092846101) (lf 48932092846101)) (lf 11806492703664705601592) (lf 3309941) (lf 860288694903832612)) (node (node (lf 1826959) (lf 134148203937860) (lf 1826959) (lf 1826959)) (lf 999917328870719638) (lf 819738698689380376) (lf 134155384815684))) (node (node (node (lf 13355786375) (lf 7305712370893166362636) (lf 13355786375) (lf 13355786375)) (lf 64325255864371) (lf 2105591) (lf 963870381587218472)) (node (node (lf 5570207763) (lf 801730899531415588) (lf 5570207763) (lf 5570207763)) (lf 106115288719513) (lf 3506497) (lf 963875880890449984)) (node (node (lf 3959660571) (lf 5369266218) (lf 3959660571) (lf 3959660571)) (lf 1459221259480481796) (lf 5756068777307456864272) (lf 122606687174694)) (node (lf 864779649611399312) (lf 8389369885) (lf 7084369463003828371480) (lf 122609640079442))) (node (node (node (lf 10268778631) (lf 738671708655091732) (lf 10268778631) (lf 10268778631)) (lf 64324987297813) (lf 3219847) (lf 981902372551442472)) (node (node (lf 10182836929063844724740) (lf 891802890871013412) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 68723839311931) (lf 3244363) (lf 1004423672310235144)) (node (node (lf 85837127663781805736280076) (lf 1098976173398507570) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1802380) (lf 810727101253910544) (lf 122607492431922)) (node (lf 30239724216359) (lf 827427) (lf 963853891463200792) (lf 666607517010395144)))) (node (node (node (node (lf 1204359) (lf 6936804508817045258248) (lf 1204359) (lf 1204359)) (lf 33538124898341) (lf 2007157) (lf 810733703155580956)) (node (node (lf 10537279629) (lf 9002857866071852417044) (lf 10537279629) (lf 10537279629)) (lf 9002857885867424759956) (lf 3490077) (lf 963883575726948396)) (node (node (lf 14429659287) (lf 7305712385186817523750) (lf 14429659287) (lf 14429659287)) (lf 105565801365660) (lf 3539297) (lf 1004403881905946644)) (node (node (lf 10551816850932691550222) (lf 103359999148092) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 16443482323) (lf 83565836828696) (lf 122608163520572))) (node (node (node (lf 11074084997) (lf 6789068428839538032652) (lf 11074084997) (lf 11074084997)) (lf 92487031301390908245950482) (lf 140753999134904) (lf 7516553256)) (node (node (lf 1187857) (lf 8117315080136474017828) (lf 1187857) (lf 1187857)) (lf 31339772813353) (lf 3309875) (lf 864790092823658548)) (node (node (lf 84628054252200188107210772) (lf 9002902911963730853926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12953559225) (lf 3187075) (lf 1004411579561197604)) (node (lf 4362346525) (lf 189121973370904) (lf 83570400264216) (lf 122608834773062))) (node (node (node (lf 13355901063) (lf 6936804511016068513804) (lf 13355901063) (lf 13355901063)) (lf 29140480991253) (lf 2023615) (lf 981886979388424232)) (node (node (lf 10403094675) (lf 828752495953510436) (lf 10403094675) (lf 10403094675)) (lf 12416622745) (lf 3195205) (lf 122606687084582)) (node (node (lf 10537361547) (lf 6936804531906789441586) (lf 10537361547) (lf 10537361547)) (lf 12027736546106338197510) (lf 6715299469142098378768) (lf 1004423674323501094)) (node (lf 417827) (lf 1810589) (lf 819738702581776408) (lf 1099000919389798492))) (node (node (node (lf 684626317392527492) (lf 828743699055067156) (lf 684626317392527492) (lf 684626317392527492)) (lf 103915996995749) (lf 3178761) (lf 8322416680)) (node (node (lf 10537312403) (lf 90165859614756) (lf 10537312403) (lf 10537312403)) (lf 68723570860061) (lf 3277139) (lf 1004393985764278284)) (node (node (lf 88521223348365) (lf 846777890921480248) (lf 88521223348365) (lf 88521223348365)) (lf 43435743043599) (lf 6715425569931664982032) (lf 1004418177570586674)) (node (lf 88859811084653856798556166) (lf 7852564517) (lf 864776894657396764) (lf 738665111048454152)))) (node (node (node (node (lf 872488965) (lf 8117396129536604045320) (lf 872488965) (lf 872488965)) (lf 1433647) (lf 1675407238955302964) (lf 7600923335263932383260)) (node (node (lf 3154255887) (lf 81369766690836) (lf 3154255887) (lf 3154255887)) (lf 31339772796967) (lf 3178789) (lf 119854284357676)) (node (node (lf 14429642887) (lf 828753595465138214) (lf 14429642887) (lf 14429642887)) (lf 516155) (lf 3408241) (lf 122605479264276)) (node (node (lf 1564833) (lf 108857020432452) (lf 1564833) (lf 1564833)) (lf 16376365266) (lf 864774695634141208) (lf 1004423675799896124))) (node (node (node (lf 1105927) (lf 6789140486433576091660) (lf 1105927) (lf 1105927)) (lf 102266796671155) (lf 68727329235005) (lf 819754091852234792)) (node (node (lf 9731956877) (lf 90165322530852) (lf 9731956877) (lf 9731956877)) (lf 31339772715033) (lf 3359035) (lf 963869283820683316)) (node (node (lf 88520954912905) (lf 828760191729549354) (lf 88520954912905) (lf 88520954912905)) (lf 565315) (lf 3416479) (lf 122606553071652)) (node (lf 270353) (lf 122060556427474) (lf 7895990173451506008088) (lf 122609640030282))) (node (node (node (lf 22541666230281) (lf 9002839847275296391180) (lf 22541666230281) (lf 22541666230281)) (lf 33538930286613) (lf 1056893) (lf 963875879145439272)) (node (node (lf 14161207443) (lf 7748461263454904713252) (lf 14161207443) (lf 14161207443)) (lf 94905178124558541550665754) (lf 3162439) (lf 1004393985495842824)) (node (node (lf 14698111123) (lf 828760193877082162) (lf 14698111123) (lf 14698111123)) (lf 14430036103) (lf 810727101253877776) (lf 14965833770)) (node (lf 88255274414891845003001860) (lf 6241853521) (lf 837753101896597528) (lf 6789032397843495747592))) (node (node (node (lf 5033517067) (lf 6936777493816350752788) (lf 5033517067) (lf 5033517067)) (lf 134702322573477) (lf 3178765) (lf 927840484519739436)) (node (node (lf 10268876933) (lf 9002902910864219226148) (lf 10268876933) (lf 10268876933)) (lf 35738221912093) (lf 3211609) (lf 1004406080392364044)) (node (node (lf 121506572181645) (lf 945857082321043512) (lf 121506572181645) (lf 121506572181645)) (lf 7583965263) (lf 7896026197850478526480) (lf 1099000916571226162)) (node (lf 12215238823) (lf 6912794663) (lf 85770228793372) (lf 6936723444023752441864))))))
set_option maxRecDepth 524288 in
private def p15692 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10f211ec0d9047928ee09083b28a7f117c29f4a39884a0a8251bc163078528d600b810894670f0c0d284aa8987125c2614a318072026a517c39109d928b622584449457012403b4a298a920f92513c3890745289608a814481130c2c0444a23892e133a510c16f069d275e04989d682af05540ab801a8317056c0c54a1d83620a9c11249f9838e27e24e6c303143926ee1e7845f07cd26c6230851193621114242c505099106560e089cc82070264081818682df128c26e40bb93760fa2044c3cf03720e1404489eb02de14440ca848501750f161c883c48a870454156440b93da102a24cc4990a85287e0268200943b11844d84a1b82b60f0a50cc1a5019128560a883cd077b10e41de4a11880210320b7c1b902dd283e1a88364889305941e1440f86b60df2204c40f08921022502c4651361275623389b082df27ac4ea816e939b119c4e689b093b7276c20649f5941e0d1a4f6c4d10a51276e20283e88927124c267453f8a7e0f9a4e7c43b0889101628985268443101411046d388e2136233cc43907751526282850c8a8f27ac4dd80bc8a8b136c1f940498092012c0d8453f8a1a14142224487890e14a229ec01500ed14e61fa8a108a6f070c50a453386b60eca296c0a10179078e01b81e28a4b117c1e783e4897f12fc16f452381ca090a28dc0390da5145613289f486970cfc1a54509863a273a283c37f0cf10da618e89ec866b0cfc4ed4215863a0cd20eac1d50429084e0ea821286b30d041ac42a386420a8a0fcc1d303f107de0e981f683eb074c0fa41fb83a607ea110c32304410d0e1a1836883bf07440ef41e183a20782198c31d06610cbe18e832e89a700bc1a4438d868a0e321aac34106a90d5e1a0835687170d141c5431f89a60c7a268c4d309a112f626984bc890f134c24341978a2a065a24bc515092d131628a85068927145424944a3898a128a240c4c5090111f6262847c89f3142427c45198a4a148a256c5250959141629f853c8a0314fc282446b8a8e11aa278c54709e112fe2a384be89ff146c29644f58a361402277c53309dd13ce29c84fe893b14e4279400d8a6e003224dc53709e911362a4844c88d7151422643f38a320fca0cbc49b032d0c7e24e8196801b11ac00642df863e0b7a1b5c34306d50e3e1a2838e9407070450149eb837e27aa4e3c467138d26f619f89bc887b0c7c21e49c586822712112c32b04490efe1ec83be85570ca415542af86520aba158c32905610b9e19382e687670f6c1d943b187b60ec2156c32905590eb61ed83ac875f0f6c1d7433d864a0cf21e2c3d907890f061ec83c087870f641e1453585a62812276c3db09d913ae19484ea8a17142c1f344918a6a124250bc3df11b9285607e814293e7033c1a644b593e612d225cc5350971284e507841c942310741a78a0f89b614ba506c0cd0699282e0288a070401282602c8360940f02c4056801a940b0ca421481150559280e23383e49403079c007820293ff06e428b816d0933134c24c49fd838227f21a6c33f005e03bc4f8834c93fb119c1f289cb13610b8e19382e293f7005c03b44e1809a080a11bc1d7046d12ce0e48148813f027c190840308c60e144e8840d09c212ca172c32705c927e60ac818a90730ea41db4837907204d409688369073217409588389013202443b812d128d136e28484da93ef06640d1814893eb0fdc27a89f38a6e14ac20e403b807607aa4f8c4dd091f131424749ef880611d2199c45f063a0704180833293db118419849eb88c60e141f349e9852607a24f3c3dd07b60d824f2c42f086a11624f1c53709690a2614481e9807a07a24f0c0ab0191052e0a5820d041622aa0a5c91f0412235a0a3c1470336052a4efc0e507290a8619082a0869700941a5806113bb11e426b49c7863a271a4edc0250695276602980b506c1275e1ed811f003605540d841ad8a8e12ca0cfc19f035a03224eac50d092b14fc24a49d38396045c0a4467988c610041bc840d09c213c22b9c573044e19e24e8c40303de08821bdc3dd016a0dea4e7c1c1138e27361f389cb899e144e28a8512939300ec0f349c783820cd2167c11503960b3c0a4443d887a054c16f418f81ca09020c6c18d0332063a4e2c3ff008e0d624e1c8351383018c250c4a108f314e423c49bf88da13521a3c33f068d0d3e19f834e89d710ac09082ac83bb13ac29b84d4827f00ac0ea821907f2077209dc13f027606c24dec3f5005e0d3a276c42b02420ec2246c51b09190156216843108b1001602a82028007001400184ec8da7042400c80d5018a026a06ac0d701aa06c21bec3dd06f913de140895689db104c11b44ab87ba0dea239c4730955139e28484e689c3151c28e44df8a6e13aa236c46d09bd12be29b84ae88df11bc27644b187720ea4369447188e213da237c46f09c1129e25385390961129629b84a4800f001c001838c93771444242c5250909047e08d811f003526e608e8119003526de0898111003526d604f80bc9367016410149b1863a0cca23ac51108ea148c205495781b2090241ac1d103b909261248835136223b412589668493255c130824904ba234a4d8c24f04ca231241ac83512af255c12a826b1185255e472825112c520d646a895704b225e21a4c33f0691009e01389b1003e008c41a49b1804e1f9c01487d8804f0084013802d0fb5) (q (ReplayFast.packedGroup 6 0xc8e051832293db27b459046cf876a1b3a58cc02b0a7118c61bf863093db27b458c494d80fe0d0a431c86311d208644a64b2d804a14e2595c4110a711516208854490271044209881283bb07741a14b29903a2384104892288eb118c23a4b27964e200659488010fed2ca6105820d11612c9e49088dd0412206a400c20710012c96437812b11c1270601189c103bd2c8e0178538962b0fd4031461b962a183c175861a95bf05441e58ade9643119410a4b1f87f205ba1f1c3e3080b10142044b1d8382119c1f489cb13a92c6e1b680c8963311942034b17825a2212502c465080e27b45024b1585fe0bb43464b13811e02544dc4b11833606a4064444581ca0e8a0a7c43b029e05b21ddc43902a20f341dd416d82da11120fcc04703f10636082818c961f09a44504ac783820fa21f2c23907ca0b8a417c3d1158d1b1641786c51315061e11a8186939f0f3c4e74b0d92e20944483496591ce259412c899a9387008c4e14935808a010c49a439387260ec244fc1c1037206f42c746c58256227a310c6d10c420bdc362450d810602040d84495846a28e21f2c1a305590efe1e883be85bf0d841b242ab855a0aac08e8200826f117c07583cf026d064e01c8108831b0f5c0c64137836a0f94287850d092212540c98136830f0b7c17b814f030d2c2e30783030d4528a608a82d30965126621c8151088605b624c816c939f28a44e749ff847213aa1f3c9ff07cd15c61c2837f0ae12c261bf81bd13b50f8e23183e293b7118c4ed46bb81c206c22bec0cf071913e609082ae86d30ffc27c41b7836e0c0c1b443c38a0213220b2c1650785064e0c9816c8a930f3c4dd8549088d15ae35d83810af9060e0c1831a8acb15ac1bf8564960f0a7c4634b058b4e198c15e865095eb020c57a4b0380b208020b2c16502b60c62580c3d107220e7a57fc00f15392bf6483824f11952bee161862e95f326cc1b24af582ea026a253c03915e907de25381f695ef03540844af582fa042400c809a8c67165c1da863295e70e0434c4af193ba0cd2577c37f0d1d2bb633b83010cc514fe1e4853e888f11742234a3d818628f2567c02d159d2746015834e82070f5c08143238646274216fc2f705bd0f561ea8a1a939b06dc4e649bb837226ea575c031069d2ba618a831b15cf05641734ae587ea0d3a51dc42b14750f4e1e983c18722056c1e0405380a606c2571c1c5014e06c2284c4670a112b860e2809713c1189e0e3833c8c4b100452b45838c4a0dfc31345818b020dfc2c14adf837205b256ec1bf0702293256dc51709a2271a56cc413046d2b5e137825b0e592a1e1d4841501a62a1a56ac49b07192b4e1d48a6495a30a3c0f24acf84c6077a565c03315952b36566872d04d21db2566c25704a61cca565c04d15792b2600c801301352a4619b8a90955b0f6c1ee8aac95570f6c1ee8aaa946305f45184a63819e298a563c39507452b1600b8202958711e42454ac187b60f743748a090dbd2afe1ed83dd0f0e28243a34abd818601da250c04309412aee152823e95731c844ef8714956f11b44e24ab587521c22198c2c3026e124c1984ab381b20422558c37315452abe19b828506352ab63958a090e6d280e0e08467042a272c50140bd866e08c205dc381014206fc05d80bc95571d2c50487a28eab0f6c1ee875514121eda549c3db07b22a4a554c75714121ee2140c0d90502090a553c9e90e7907861fc81e093f7004c4fd4aa5852600ea551c04707fe0d5a550c1810635013e02789e6953f13641a44229816e08a2544ca8909b92a7600a809a95370f6c1ec89de95330824529447588ea0f9a54bc4f309ad2a56205821494af118c1c2847513d512160e0846708720f2417e8a57090a110a549c0db07292a4615282da951f0a0c0f24037806e079a0f4c28d03d12a3603a82308bb70594172452f86060bdc2ed400387ea14ac29789e309b6000c1a7451188c210e42884a198332286227cc04703ed12de27c84b695170a941014a89891e03ba0f0c03103c11b4e369834e896b034c25a4a878da60e32542c41108392a0e021806295030dcc1a1446f88de0d0a53fc0cf01dd018e012834f13ba018a53ec46d09aa0d3a53dc47d00c9296e1958325045118fe52d863e94f301140324a21806228840ef4a7780f6022a53ac38d14e711c4272420586520cac02c820494e30fe40188a2103c129be1068a6d826a01921b5c07f06d529ae072824494d300f40f34a6780621a82532c41501a60e32531c12f01dd12d625a823694c3104c20e4a5f864a2976195822a94b7296c15d82bf0b85296e2cc82bd0c81296616b81010289295e17e836882df00c41a3816f10692956446898d04de2372250c0650942077a529c043004a0194528c9dd0691293e05280a700350b7e0a7843b05bd293622f83c907cd1096212810f0545130625c84c094970dfc2d946a187f20d3a11dc9b9003608ec156460d8c1a1a841e586108c1b0f241e7860c8a7f10e429f4139837a04e2071c10b021a1a1a06fc0e301be06c2364c43b08721b22524c15906220612523c1bb05fa11841618330948b0c9c0ac81b094870564172415587ae040c0aa801a9483118c21c83c9088928fe05a837c9473043c51c49d58382275207fc0f501fe006a51ec0330135130e1c883b0830f130c0b6415582aa03dc0c3443d846a) (ReplayFast.packedGroup 6 0x2b0a5a6c73f04c61c8a5a4c9df0f692d1e01a810895e32bc43d082510efd11861e3842108c12cd62198ad8961301e400d49f18e92082437240f1805e03c44f883488dbf1bb436f86eb15e70ea44e24ab787522ada578c25904d61db256dc3dd0ad516361ec83db0a5e277c2c6872095b30f1c2304ac78822104c563873c95af0f6c1ec877313be1efa563ca9b0e5926f64de802f15112b0e3c786ed02561c8a554c12d025e1b8a54bc7730eea0dcc3b84a1387ea284c5754a798eee0ea43b84a2b841a01923e7c79d0e7e09ac3ea43b987361f041dc87ce8b1b1f4c137873c8a5f14bc394870f04b21c52297cad70efe095c3a1446188c20e92227c41108261ea454d876e87cb14bc2c682ef0b1d0b26164844f07c928962348a79009d23b6189822a816700cc51540af815e02cc07f48c581b20a321dec3bd02360eba43ec26f10f91036231840c879b256c46e825711190f0e1e683c280af079c14c405380ae014a33cc8ed04b623122a3c2cb144914060e181a3030a023404989b68787054433c83c3036d11361c281bf0a8d0ef651d824086ab10e41ac835507f60dcc226850107790006000800b01dd0e3e067838e89630f64556873f0e721cec39e83730961284619b82da939f06e44e7466b85d219aa3a0c4690e81272e0e089ca8eaf0b343ab44f981c213e2035c11300d51b4623386d0905f20bc1d24383870628420a7c2f7029d273e22f89ce826f0c2409b4a9588022c222a4c30b0a9102ae05584aa94f3066c19e418b838e062a53bc20b116927be08b806893d7232c46e824d10d9259e1bf88e692930f5c08283a490672cd4430479182020a62227c44f061a1e4417140038826000c20e446583820dfc20084649027204c40a8415106511962328a94921f0b64118486f88ce21ba468c32d0461228e21482ae912f0c3c31346ef804a1bba43fc0eb15bd21be56d8ac690bf251c41ac21910b91f5e1e789fc8933066417243cb879606e424c47d1952e0d223e5c37f080211d23e1c429086d1ee647289490432217a24cc45f093112d61fa841309690d4e4af82591321034e069834909aa137c24d800d06860d4c53241f7805207da3d6c3f7135d1e7e1328b328f27096429c46ef95e201920fcc3ff03f11aee37786ba8f23066419e477b921e234412788e28ecf067411247578472013a3a0c2d108520ca415681ab08b10b4e1698a248d9f0b344ff466b8cd609ac35d466b8cd621c412a88668cd7094c13688d287cf06e41e583e68c970b0c15c864a8c43099412e899c8c370dec07444c18c36188223fcaf30ae90e4e36785e487030e0433540e581ca13b2149c42707250a3e2138360851b05f40c9408b81160a3c451828d13390a3e149828f1129022e48688e9052221ba03dc02b00f6022c5a6847e8763109c1d8443d94120d92178c2f1046a10f42608a388e4b04d453c470b80861c2a074c0e914111c2e1058a6c8ddf0964135826f10fd1aee35d825704d2259a35dc89704a2220a22bc469168d114e22b8453086d14a610e8a7089f30b8412244bd8156103a190c03515b10c7e190810b063d127e25e852889030e1420289ea888311a45a4440b895a12ea19ac46307660e144f7411981a61e42074c4ed136502f651d8b0309f1021e19481190d76013e21482ac807b1f2c02787410f5a02f4385802b08821bbc05c833509ba123c240849f03ce079401e82470e4a102c074808701e1110602780370e810cd63d680bd0e1609fe015834881d3091c19f80e90fae0fd42208a13137903a62058247009e1d0413f828f0ef61e7c0eb816901e2122400680e9006e1bba0b7c0ef1586019205ec04f13921d02027c7ad0eae1bbc07483f906de013c19a816f09ba0834251879303c2091c21987d704de09ac12c87250f3e1dec01c817d017a036405b8109024a0d2a3abc7c30f960d8c3e887b8893f29dc3b3446195260e7a074c3db07ba010c0228aa8809f1f0c02786ef0f5a0fe4018833f03a20f6c1ee8767042e086403f879f0e161f2c24f833506e6135426e87b908fa28243ab846100862ccc0318065001a091c05b812501d2129c392404f906a013c3dc48358f5a1f2c3e187d186e6299c26a84df129a1d9a24fc1dd14cd118610482070dde1e4c06180bc8817033c066840a8883104c208840b8ef62a6c3e8421388c2110420541f780f6127c1f581f70425127e41a849f169b12bc1094b4b8b4e17f4075864693970ecc4e58b2082c7109c1d6415f82c6057a519c3d114652d261688626968f0b640e5833c82bf057c00d4b4585ae051a5a1c4f509c92d0604084aa95b3036c00d4a8384122a0a3c8c415046d01ae03584b2896f0ca421484588443104c0698ad9096e0e32051c0a304411e3e3c8878f03611106225844089270b1c24946cd88d20b543664533884e0d6c29981a906f9124e02f81390926271a366c3130c4d0ece23183b287d30d6c51f43b3837e0e141f44069884e0eca033c0690002019a01dc28f00751b0e1ca83a088171194205832e8beb0bbc2fa461f8c3e1b0c17b86cc8ca717dc33282f70ca51b46231845f0da12cfe010834e967b009457244f9885613e250ec32b14392cee08083a4967324bc10388f6966f0d6c51d4b358432252a55bcab709a92cce1fc8a208c6318c431b4b3187ea0d1a597c02f006221b20fdc04703f5))) (q (ReplayFast.packedGroup 6 0xb1415981ab07b6068422a806503da0abc1b581450ba50196239841703f20b0416282b3000e06ac1ed81a107b20f742578065028a0ba42f685e90bc617bc21c845f0886150429d8513035a2b740518559044e16fa257c36b08e512a639e83a9155907e60fc8473856609762288455086d07e60fc8007007a0e5c15981ab07b6068412e80e704c6051439f873d155a04bc239425d800e00f412e83cb873a1c3a12ec3db07ba0acc22a81ab09520abc5048007007a0e5c20b83d904ba0e7439187210e3a0ea4339866f07960f5c2fd44a983f2001c01e8397056606ac1ed81a107ba0dac0a284611412138425487230e421c7436d83a9026a168a254c1f906d611842708007007a0acc0d081ab028a0e5c1ed82630e7e1cf45568aa908e70ea42d144618e22098c39541f98566091c003803d035611540f682af03f211841cb847304c6092c39187210e2a090400b871b13ce0fe4018871d14fa2bca239c2b308aa06ac0f682af03f2001c01e8461072e091c39f873d0e1e04bc126872d0482005c4f384730e6d1186230874304ce1c3a230c26304ca1ca20fcc2b308aa06ac0f682af06d611841b581f90e5a11de123895688e72bcc5a1883888c309943b4839b07432c7c3d7439b800e00f410c836d0e190dae003839d00790b7635983c90d6d0a0612d8a0c84bf02e439d416b806e1cd2076c0ed005e009436d40ed8e360084373406580ca03b438b825d0e3103b613182690f050196398870f04be1cca01dc73d14fe1c3a003cb3503560f6c22a83dd16a2001c01d80ed14120d8c4f382af007e05ac56c839b13d20a041b580650062299c26a89e307421bac37082dd15810ee614f8118874308345368a2080cb1eac55586e7040e04d4011806486d711dc23e89e309ba299c555876f0f520b7614f824b02310a0639f8735155a1b740eac1350416294a0b5c3c707b60f6453940ed8076001c5a88b35078e06ac1ed845507b21edc3d1816b007e03b44ef839f13d213dc39b82af0062299c02684dd0dd211f453740ed800e1e8c01d8b51166a06ac22a82ad0ee20754076873713d21eec1fa8413077105ae01d800716a20dac0b5877103ab093c12587bb13d21cda0b5c36b048e001c3d1816b00762d4459a83c703560f6c0d0845507b2277c1cf89e909ee0a0439b82af05ba299c12e84d509ba1e6425784a30ec207540a486e9118a083409f870283ab00d4100801b043e01e40ea436b800e1e8c0b5803b16a22cd41e381ab07b611541ec836b0ee2277c1cf89e909ee0a0439b82af05ba299c59984d5041a12bc10086e9043e00d43b08b0903a90dae00387a300762d4459a81ab08aa08cc15680ed0e6e27a410187bb0e9a000e1fa829f000505ae01d800716a22cd41e381ab08aa005c06c80db13ce0ab41cf87a30ee227a439b824b01db2ccc103820d0e9a1384374403b800e2d441e383db07b21b0c1d080cb002e2a6c4f387a30e3a1dc412684fb0f6d001e5a88b35078e06ac1ed81a108aa0f640038a9b055a0dac0a286c3002e11cc01d871b0ede04bc1268461053e080c3a5403b88e60f6c1e383d906d61b0c06583a5000e2a6c5a884a90e2a04bc01784d309f6098c12f84dd0e5a1db4247803b01da05ac37d44a9878e0dac1d28b510952091c126824b169e1c3a254c47307b60f1c1ec836b0d86005c0658b35034206ac0a28455000e2a6c1568b51095213ec38782030e220a7c2308135006e1b6a230c4610b8113ee09784e9805e12c654484d2895311cc1ed83c707b20dac36180cb03562cd422a800715360ab45a883f91666081c10684a90e22138436d44a9825e0d32239c3db078e0f641b586c3002e032c0098b35034206ac0a2800715362d443d587790e46093401780f1069205ac26e8709091e03bc55e8ac2877327d420e436b9526001a0fcc24f04961d0a003c3c707420e7c4f480070e7e1eac53384d509be0f1c1cf83a10f820ee41b58764800f12a400387a914ce135426f87bf0f8e0dcc4a68762800f12a41e383a1073e2d440038b3513d207e40d5845508e60ab414080d906a20ea41b282dd078e013401a801b040201e410f836f159604941db84fd09ea12bc26c81d514ce1d7a254c3c707420e7c5a8800713d20f6c1ee84b088e70f1c1d0839f16a2001c4f481f909ee1384239873d0e6a1cb436e8ad3004a11c454f447388e61ea43bb86eb04960834599447388e61dbc3738ad3026a0114106802314f613ea239c03114ce135426e849b08fa2b4c3708135008a28aa0fccb350356115415787530e561d2c27b8a67150e1d12003c3c7073e0e841a88b35035611540f682af09ee001c4e2847315e629e43d4829f154e07e425484db14ce09fc39e8aa50e0d11ce1e383a1073e2cd422a81ab03da0abc27b87ab0ef20a7c274834709aa12940fc820708e513a63d583c7073e0e841fc847393d21cfa003c3c7073e0e8423684d5000e1eac533827f0e7e2a94384400788da13542728471166a11540d581ed055e13dc1a8847314f21dbc3bb834706920fb4003447389ca11c42748473053e2b4c0fc8aa7840e2a9a5a8cb35034e06bc0d581a10f1e0f7c3c54a7393be13dc1cf4a6587522bcc5398a6494432cd40d781ab0342069c3c78a210e7d2d3e1e383db07b227a40f580130d85288627b87ab0ef20fe41258a20958706bc0d581a1034e) (q (ReplayFast.packedGroup 6 0x1c1c3cd818502d210842c4400d800e00f41ce80ed01e2007c098800d0086082c0ea87231586033c0b7400d81e2001c01e839d01da04c40a08345003e1c8c5618755019e0d3402280ef07de0fb41f5848908da126c0068357071e0d9c3e04141834206ac003803d073a0514098801f07b60f7409a81410e22282438e83a90842171a0a0c01f027f033c27d4131800e00f41ce801f0e361eac0958a63091611e4279870b10722aaa078c1e50506068414481a71392061416a82d704e60b8c14582b303b203b4078876d0f42104c09840f181da007c07883ed027e0d3c26c84ff02821dfc15786f10faa0334096834c82830fb400f8413083e1c543708779025a0f9209fc7af08261dba078c0ed07ba042407887ab0e361c0409681690b1e1644232859281e3007c29c877f055e1c34066816901e104c600f87970a721e82084c01f0dce14e437840d195361d6a032cabb054a0c3c16d401f83f2007a014c3db07b21b844ef86ea803f007c0f5817f0745007e06881410052091c003803d030213dc00f89e70e6d007e08480d1005205041238007007a060427b823d01a200a40a08247000e00f40c084f702fe019400f89e70ee21eec3d188c515162cf4381874d09ba0824251813f0ec103460a0810903d605fc0148065003e091c003803d04a203443bb858d0dd6060427b88c500461ea438386a109ba2a2c2518753041204fc3b140d1821208a40a0825104a607ac0688029000e00f412f81810261097e129822915e607ac084814104a20344032801f048e097c27b876f15161d2a12fc253045207ac084814104a20344098c17f0f5e09bc38d40d182fe0e8c579802900ca007c1238007007a060427b825f01a21b8454586de81a30ea401886a109aa126c208838d001603441c584d909ea13fc57983f900ca007c41c813106aa2a2c36c835907fa0fec003826886ab0d641fe83fb000e1b5c134c4190872117c23583550a15097e0bf8065003e1dfc545875884a709440a0846d09aa094c533825e84a7139427a822904a20504084817f0a5e094c39486f1025a20e2129c02900ca091c13783f70822094c548871084a7139c0e8834104a5097e27381d1068205fc0148065003e091c003803d030213dc3d7876f07ee1044545874b04a70ffc1f942518e6a08a408486dd03d61cf41d4801f0e5a05fc3a18ac7028200a40328247000e00f459e84d508da126c579857d0e561c3c545818109ed050608481ab034205040a1423d93ce1ba2114c2290e4605060148007007a06045578064821308f40f5817f074607ac0bf802900ca007c1238007007a060401a814102122acc065877f0e5a1ddc3b7841107ee00c4369838c847b07ac0148065003e091c003803d047a060401a814115661de41b18a78847b08f4391817f0b1a0ea41b1871c847b07ac0bf80e7074508a60bf87d504de1cfa0fac39d0db500a6014817f88660192014c02903f21d0c3d081f50faa007c3bf825100ca1ebc01883a102fe1bc41b187bb0d4213542368af3009a1d620fac2170ed105fe01481f90e861e841348729003e1dfc0328247034e082411e87588053094c3ce8253003e1db40fc873304de1c641288065048e001c01e81f5006a0d8c0a08ab30f3205fc37f879700521a8426a846d15e61d24026c04d151507d6129879704a607e439986e5167a135425283f7003e1db4032825f053a0a943a489f1008607d4031821f05a208a212fc25303f21ccc1378719003e11dc3b6425383f209ac39a826d0e1e007c396806507961354236825f0e560a9454584e1001e094a1e5c3f5003e1cb40328247000e00f459e86dd006a0504559817f13a21bd212fc1f904d61cfc12883cb04a60d8c12f43cb801e279c12fcaf30e6d094e13581f904a21cd4136870f003e1cb41238007007a1f3c12983d7156508f615282e50479094e36e8b3d09b213d426e847d09aa11b401281ab024a14dc129804315e6097c03087370dea02dc54e89e684a720e4556425183f207ac39e87d304d61e6a0f5c007007a0e241cb83990b19019612e806507b20f6c00f876b13be1e341b58717034e06bc0d581a10f1e001c01e83dd0f0a00bc0fc873103d60d8c3c383a90d42136427a883901d61e2c1eb858283d70fe43718aa9167e136427a883915322afa00fc065048e007c12a825304a207ac157c4af0e5107ae0f28007079600f200fc233048e007c0f581e5159907ae00f825704b608cc0328247035e06ac0d081a708aa0abc15687950e621e3c230874703d6080a230c065000e00f41cb878d08c229943c34461848e279c0f5c00f03d50abe00f8a8f01ce08cc230401f84660194157801f0e2e2a3c230c4330a5d007e0328461003e07a4398401f80ca001c01e839d08c212bc0c08399048e0a2439e873f08861bd400f873507ea00ac27b89e708e61cda27bc00f1469007e14486f5000e00f41cc873d024a050436e801f0e6a2cf426a84dd093611f45698aad04bf010c12f8060895f1e54144874288e71b4c569446184b2001c01e839d0302019455787948887001c1b6803c855f01943c18719055e2bc41448732855f0dac38c406580ca07e612381e480cb12bc5a6847306d6001c01e8473072e01940fc82af0952098c1ed83dd08c2282439083a90e390abe10582070e7a1b741d483630e6d019623981f9056e) (ReplayFast.packedGroup 6 0x6be0c2886c8247048c00f41ab92f209bc442417f82fe266a0d3c0c5017e007a0d0c167003d06161318267120d05fe137889282df148c22489de819f0ea4067841114ea2bca0b5c16b04c6092c440416b911a095c4ad415d908e081c42d414182c2057400d4049838a012209fc1c90152007a09dc6bb0cf221aa084c037053503c611c830d059103b61c883be81bf045c0a240d5849e0ee2066c0350199014e02980d181a204d4096886881a31fc409787e680a72c943fc4007800e014a059c007016503360038af6810f001c043407d800e1432032c007096d0156003813a809b001c5714049800e2912022c00701bd00f60038a1c8077001c0244033800e2792017c00700a900a600380d48047001c28d4021800e116200fc007036100360198abc8013233c14f88b4800f001c006802f06c60084011802b00521cdc39c834900fa0dcc0ee4007801200bc010802b003e0fe4003834f09ba128c0f082190e25001e010802f003e29c410c836b00560fe41a784d909fe001c01e83990ec62a143b4402f88860024006801f000e00f40d584550de60e64383802f0dea0a240f183630dfa27a413e87030e1a0ab437d84e10dee0a7c55a8220805f008c010800d07f21c141b1870315d60dcc26a84df129a1be2004c03b001a0d8c01787c50f7600243ea402f804201140068363005e007c1a484d509ba11b424d848f00ca1f043d88a6315e62b4c3c4874f009a1dca032c01f004200bc022834909ba123c006836300ca298c00484330f0d00260108045005e0d2426a849b09be11b401183a906e600242be4065804200bc1a484d509be00341b180230f6e0dcc4a68764808b00ec003803d008a00ec01080d10fa62a6c3bf806509aa134a032c0cd004600ec00683630f760dcc00f846d13c6137c55880090eb2019411b40d1801a0d8c0118007007a0e5c3da837301e2135423684df00120344076877680130fc400440f189a60082076c0cd001a0d8c3da8023003e11b44f18ab1046e1d4c032c29d09c101163e283970f7d00ee02284170075011601083f5005e0d3c26a84df001a0d8c0328021003e0112068c4df001a0d8c119806580ca008c1ed83d915ae253454b8373169100261a1800906ad019606887628077039c51340238f9200ec01183a90f8e008400f8007007a0e5c1cc8a9b0f9a1dd438f804588262c8a01dc00d06c61eca011c03b00461ef201dc01f000e11441ed845507ba1ae4210843705660b5428486ca80470ddc006801f07b600ec032804500ea15ec01186be80cb0084006801f000e00f422883db08aa01942e383d7037a185436081511376145c268831f0d5603b421b84170d7e078c2a48a710e7503b600f83db05660b440db86b080cb00342288455084210dc16684e100421f343a883f5138a26fc1a3403b803e0f6c1ec86bd008a00ec2f640458356068452c403b87b60f6400381bd0f961b52010c0210f5500a601b800c80430084006845108aa10dc1b187a30f4e00ec014800d08a2008422a83630f4610dc3d7844f003e011416684e10e962a8c27284ff083a0fdc0b54045803e0f6c1ee85c5076a1ae201dc00d003e0f7416b807500522b6c1c2857880530dcc3d24023801a016c00380a1089900863d584210f4a001c01e83970f52003400f83db07ba0d8c3d183a90d720dcc3d3400d80421b9c0108007007a00343788023073200a2006c00d0062008403286ed003e001c01e83970dd61a8426e848f14c607d2011c0210de21bac20881088043115403282b308a210dc032800d041a007c59987ab000e00f41cb8065001a0834011801f06d62ccc00f87a900421c6c23d848d14c500863858725155500360068007007a0084387839d001a03c436e4021801a1b7439f8007007a039c0108397153601143a14021801a1b74032873f026a1cd401080e7003e1cf401d80cf13e6075424483ed09522b52032c0650f561bb4006873f003e0d941a8875504122cca032c0ed00ca04fa084c00d0dba1b9c0188108827f003436e8007007a04fc20b86e7006200a41cc86eb08220422014c00d0dba105c373803107460e240148413021104fe21986f080cb0194076413182a20f9a077c3a904410116396870f0e6a04b40224065801a007c0d38065059a04fc09883ed158e104c208814102de04b4077817f0eee1d4c1388a8b002e0b94122417f87b60f6454d8395158a1d120b7c3db07b22ae20a0c007007a0e6413a8776827f0034219813f0e8504c6006801f165a1cd401183f70281019600f84330262008c09f83f700ca113c0a0c41d0a62128c0ef8209141e2aaa032c433027e0fdc011801f000e00f43508a710a721364209841109fe107c0328337028214a410b836d0df1019600f8007007a08ac032814106020c2c1eb861282831e6c54d876c80cb001c01e81af035606840d383150636060411282e70286019209fc01f0f5e29c41cd876882630034078c01f0e862b1c596873481df008c10484a081db003439886e3003e0f6c1ee87851666082421e8746808b0fd4140400d801a03c412e400d800e00f41cb80f1003e0e7400686e30db61b9c375813f0dd90036003803d073a03b41cb80f1003e06bc0d581a1034e00343c687850f1e1c5c55480cf09610036003803d073a03c40d081ab028a0e5c00f81a7001a1c8409589c915a2)))) (q (q (ReplayFast.packedGroup 6 0xbb411580a903ca114c090825b0092039c22c836d0749102e11580a9025a096c176c225051b26cc002806884b7046c11580a9024213ac024824305ca290c50c8023110a085c43b41f185161ac436081d3938e0c0426689ed03071464225840907be26c202ec1e501b623940f8843700ca108c213828b00ba060c2e085c7021e102c17681ef078e16ec11384810aa9060e21b842700ca1fc4068805f07e2089c0e6846b03fe074a02ec0db03ca23940f88437084e0a2c115805d0b8611941bd85c480bb07943f8805d01b6060c47241f188d208c40f885cb0b86119405585c483e307943f8805d0307079406888dd07be238c1cc88d71656237a06dc4b1051a076c0f287f111ca036c116823108d2019412d81e511ca114c2348021084e0194176839911ae237c59e84d909ea20e446c89d91366089206dc1db03ca114c146818308d2089c0e6846b00ca00840ff8427114e07c447280db04b721a412d88c3075209020f8c1f303e216f20c1c1db03ca239411580a9142e238c3f88183083221a20c1c26d11aa01240c18b108833106401288d6851b076c258845303ca1fc406888e50252017c250823108d201940108423084e0ed42a5857f0a9a102c0f982ed0732235c14688de8817083c20582a28943076c25881e501a2114c2508469044e07342358065004207fc21381d3914e0ed406d81f303e21a9a06dc1d311ca1fc406d839911ae237c19f828d87ea151459e40db873e0d9406d828d046d12860ed81e5009a0c6c0d788d488330e6446b88df07ea2b9420884d909fe106418384a08963297c01744af912e1612254c99106a60194137824101b2223a250caa111a90ebe27689b3000a0eba24ac81f04122492246c42d0041122e2188020891311a41184473847e11a4032847308f711ec16282b70b5d11ee2cb82b90c5511e653b87f888ef169c2d0859f0382100450244738b5a18a41f7c2bf0cf5098631088e904c224320d5c249035e2acc0d588d487bb23844bb826b132108fe11f83ef07b911be234862688d70734234833c88c31f8c413821b101911663f88817043a1f7a22aca5d00651146066844f87ae0dba222c26b161d05fe0bf88e6888725544d5893100fe269221ec4e1044904ee335813a88770dec1b042b1882a284a0bdc429056105d621083a4803f05ec0ba801e887310844a4442b8c362c0a15ac59b056a167a1fec2c50c950fee1da869c87e315541da857a8517172c1da86be847f19f42d682c70c51038612080e101ba0a2c11f43ef858a0b042d843eb858a0b0415b85ce80f7216c4be807b12890f9e1bf85e487cb15ac1c2837f0af10f7657d859684ab095413588ca87b7190c1bf864687b30ed432243cb80ca080a1dfc5a30b3a12542cd43bd8bc20ed436542ff86160bfc35b43b981560a3a1d4c0d908890e861da8580873b1a4c2db82c70c6d094e14d825305310bb646e83df11c509c613882ec87371f2c30f4397932e29c4474438f8826284a1c6c5f30c720bdc31643818bfa19dc17b8658866315941c083850ac90c264ca886100f6252a17dc681076a16b20fbc21903ed06be0d78308827f0be417d408d811a04fa0dcc1b90a490a4e1688a248237046c14942138602084a0ddc1bb06610e2e1bd8b0286ef004429e436b92a626a449789a300fe26b2139c8c104e624121b3c8f1115623bc479807f11790d6614c8a6b074506160c28a5486af0a6427c829a86070b0416285e684e30b1c1f2827081e703cc0a242ed85da0d5a138c2c704e2177a176c65306060bb432d43578bfe17d42fb427185da09c21aac9ef022e0d8c0a4434d8d0a0d3433e430985f60c2217bc2f7139d024e046809300350d1e1a385b080930c6c02483148613181c1848694869b0c0c30140fb81f62d121a3c5b90606161a17ec1c5012e032217dc2fd05f618421a2c345041a082c45443458fe6081c3ff40a7841a081c40140a5814a029c07f4343834602144dc432b835e184c1808616864f2d041b0431f8f021d7410b872e860b215c46a821912810ac619489b90036007c07082b0833f218c0cf884b042e210a0cfc21b043a23020aac97710ba086c4a3404d812e07140cf8b1114320324026815485eb090457442379432067c4f0823685e719cc1da85a885d7219410c894e824700ec09141f986360c5c11c81f885c72c4c58842cb9362144421d86568593213410c893e855f251c41a88e08553104c208895c854b250c42c821911ad0a2e193801e850705f4141831a808b00a402283a285130c5c18d823905cd08a613b8228850709e4114428187f22a0a139c8b511fa240403fc07f06e611bc558426984d209cc30c82f50c4509f60128a5100c109d613b8283055909ce17583010c3909c61f2859484d30bfc18582f30d8d06be17c8305060e188a0c2c1af030a099445041eb835206740a241e183d6078212fca8f04bd098e51d84e084bf00dc0f4814684bb167c1da865e84a708e418b4155814a0552072c0e509d5094604689d6847b0374120423b8ac20ae42a84237800e0d82114c2e7062d088647288c304b621a209fc175012604fa0fcc2cb0a8507d60c783bc83d720dc3ec812f0fc5078641b87de827f0cac4db813e83bf04d4095889483bb205c58b897683ab297c1548020836f10ac090807d047506c60558a0880cf04b426989dd00cd) (q (ReplayFast.packedGroup 6 0x167c58e8385009a154202ec26106360b0c1fe8663152a197457483d7166e05bc1cf4053800a012400f810b08d20794032826100a6169c2d4808707c60f1c1e481650b49014e15c8651152a1934055837b04760cd431e401f8092007c0f2800511c2014c599898080a723840298469086226441ee826f0636223c0be885e80a7238452f848d0951012600f81e5000a0124029805d0b3218fc1da81350c8a2cdc1ed87f7166620aa02ec05d01260ff4194802e80bb0174049c5a70b3e0be44ea84c90a0a16a423b8a411466169202ec3fd026a0b0c12e8663166e19741bf882b10621e7c3fb4053800a0c9423480530b320ed432284270041014e23483250092007c002848d08d210dc032842705e60c1c02985a7010e1024293851f0a2614144dd8a410b0a0f542d2405385720ed43274049803e00140248417085a10c402986470c92036c051864080a7014c0248417003e001402e85a70b3e036c2d4405d80a601242168417000a0ed402e86630cee19c424286750986068c1e2405d80a6012420b801f000a0174218842d03ca0194010811b05ea0c7a02ec25d01b60bca029c325005e0126002804908d210dc032842700a616642d3808700ba16a2043c38506fe154405585a080bb102429085270972144c1df89bb095d014e0248469086e109c00283d903ca01242348065030604a421b8005084e108c17983b50ce2193c029838506fe159c055866680a7102429085270972144c15089bb046a17ec44b8654809f263412c88dc8093007c00280490b32169c2cf846705f2070402085a88093001402486470c820ed423286450a66190a024c01f000a06f41da804f0cc62bb433b8671138e133c28984970092014c5268b010ce9014e198804d169617f45808adf0ce9013e027825d0cca0c1c299865d06fe1f2c29f83cf0cc20f4c2fb404f8da20be4232804105e619b4024c4bd046101064e384cd0a321324282840913da0f7c516401f800a18a400f823f08f611a4214810b086d007e00285970c6e079400f881d11c212c4314899106a609bc44780d9008218bc23480650481010613783f704d6118c4e581bb0082270a00fc0050b2e18a43198427003e043c317401f8c7206f452384cf0a26007c20b848501da18d200fc639160218d452685330c61001602781e500ba0014053801f03fe012411380870126155402985ca812704cc0244087858a0afc2bb86ad00a70e14028c405076501261f580490b860aec2e04049858e0afc354401f94be10a404f8429009e079402e800514be08c424580a7045607f4111811d04c2067c06280870126064c00f85c30b9a162418087d6803f0b1c02986b70c2608341858826800b079452f8b2911c2038c10181ff000a01444a38217043225dc42e801f15fe089c02440e383ca238421480e301d310c452f802081c710a421b8469045608c41118947023a085c4bb405d81d2017407481e5009e297c40e8b29040607fc0028223002e00bc47080e3044e09041a985ad00be15ba071c2310092038a074c04f085203a411f810f88d212c421b40a7814e11e2074c42903ca297c594848b085210dc234822b0462088c08e80e393220f744bb867d0d0a10fc501405d88f60fbc2d6404f80ba10b40bd804e813f11a4010405d809e11a40f2805d086e11cc0328423084e0bec0c180e30b6e16bc2dc85b501d2154c1c2825b013e16ac2318425097614641c1837b0b6503a62d7810f044e03a42d540e3876a038c1fd805f0d0e118c0e9857283071fc4410825904de20444ab87ea81d311740e9404f8962017411f804f05f61a0c33e8465046212f433f404f809e017407485b7047e16c40e08b21099612e423285b30b5e079429985b50462013451c831b04660922074c04f00ba08fc0c183fb076a03a20c1c231051a08ac081c0a9044903a6081822a809f017411f8a5f085203a4245804e81d30bec341867d166e119433f404f80ba08fc0f2823106ca0b8c055804d009e228c074831b0356148c17280951431040e348846506f61a5a02ec05d085a040c0bdc46901470c94010405d820611a402e843700ca109c099817b0516118c23480650b9a028c1f88089090216241e383c908de05942e440a38b82089c2dd840303de101c28e81ad0156028c2e2417b857e0ed43554133856e11a403282c50bae07942ec83070266155c0df83850112120429f858b078e17540b2846e8267175c11381ff100202ac1bf85d0823b2ba4153804882070174081811d0b96170c0e085cd06020ccc0c18a04823b0b1c15f81330d6a1aa41da86b1166e28bc35782dd0f95040e0f2805d03b60b0415b82c50b9e179418183070462040c05e8121166e02a42f0804912cd040e02e82c1058a0adc2e78303060e08c40f281b1068a228c18d81a3033606a408e8097020602140bd41b183620d92085c46914be123206dc9c709921414180821307be111a02ec4b101b60174234843700ca108c213828b021617042e3810f03e1096e0f68b2683e3118c2e681d30b76089c2aa8089090216241e483d50b91042e2348437084e0a2c2118065076a1aac360810b08c60ed40e986a5044e0fc42408089078e0f2430a8a1b0d79074e20181ef080e127c151405d81b601742e585c30b9a07040e941838306133202ec231045602a402e845301b606f41da81f10816) (ReplayFast.packedGroup 6 0x8e1a380230611018603d8631041e016625684cd042a0146577869280830afc1da86868017029c59440018002297c0028247005e009c020805103ce280453480e3001e019411c8277040211a42308061044608c417e80b704d2265c4ce8895137a0fd4005834a80a30014020800114be009c0cf808904f2028a020c0050002009c52f802f023a0ba4033810308d20ce4186843700ca109c024804114d2043a020c247055e029c1c0835901ce010404e4049846e0d92020c22d044a276405a893506620144045402794be00bc4e48041004e08c405f80c501560d9450489b300b209440db803904a501064e48a5f005e091c04d80a7023a0ba403380e908d20c341b2843700ca010421380e7009202dc1dc803f011602763fc8b331059022e123808b16661eb44e0408b91ee2c54045409b9392091c4c08b2916662382030c15508c207840ef812b043621e2024c10514622bfc193404185320d5c1228013003203740d3809a804f11a43668065040607fc1138afe804b1f441db401d820609dc500842904ea1d0404981a30511000601380250002272452f8005005e007414d82950072036402e836d06ca0104581805906f6006c1b0809100ad00760028a5f005e27241b68365008226cc0328469003a0e92020c80107be01043fd820710090106106820b116d00760be803905060c5c0d180d70eae0342000c0050092009c52f802f0216079c5348013052e017404e8a69052e079c00e8041031a0e9c1db850309ea123c23e84d90692079c00e8a69048e040c1188a01016e08e4134882311220004030409d826a04bc04e81e08217001414d829501b201740818087075e0e641b7405d88d20cf403284990489012652f80050092043c52f802f06ca010421c842706be10dc06d8469020501260028025004e297c017824704f20d94534804906de0e64215805d0fea1f6c3fe881316310176105814b116622e42088b2c8093083402482191016203c1c7880680931f843f2838f0fb9009e01384210009009e013805d000a0a6c14b8049004a042c08ec10308d211ac19e87670459040e11581030461042e0f3800f03b207b450082010796083c11c8469095a021c26683e90126271c2f0826907ce25d2074c22b046202fc11240db8796036c101402780ba297c002810f004d038e0858a00804f009402e8005004e038c1b6809e81c7297c044c02f00ce038a013ca5f00ba01240028027005e1ee41528ae509b213d41db83a70081019e18988ed011208c202eca6900ba01240128a5f000a00bc14a80d900ce00e41b6809f06ca282c02c84ab00360f2c049836108d2015a033c24708b21ee4152830501262cf426c84ff00ce0c0421f830b0b26163c240846b0a9d01760128005048e07a4148827900b9028e1b2810b1365012607480a31392078402480a301d2297c002810f805e024c4e48041084e00842348229143208c2085c74109d6021a074ca69014503461158a0715f20892051c02514be001405180d1101200bc049821903c20db404f80e386ca26cc03280db88d2094a051ca5f005e0014123802500ba09e406c8a5f0872041c051824500ca11a41348305010e08c41b68a3b1602048402b8a4f018a0682051c5db05ca068c0b0801b01460d7c03440a3834a0e541cf836d08b22864255805300be0e8202ec05d06da0d9404f89b316060164275843a813f2c9c1ef849511c501763dc805d054a0fd426c84ff14c20b24461409d8fd2086c3f6404980922022049c6cd046208ac044c0a905f9021e118822b015602a41b28a090449019e20f83ed083501761528b310f71015e1cf836f0756023c0e7807c80a70d94593838b1411010641780130752015a012c005004a01042d38421076a114c3388427004219dc2348b050cc62bb43678a2f09d60ccc32c86c90cea08cc2638153097d010602980410b520d9405583510b42141c1bf8401013a064423a82fd079e1612020c053004a06f41da8135025e001402083df0156024a029c025000a017402985a9011210e42c24053870a04d40978041848e1fbc41581071666079c3fb40258082001412380530b4e0e1440d897d010e027c01284e909ba002c53d4041800a017412380410b4e02ac2d0837f103625f40338086813f25f4269808680830d94002805d048e06f41da809f01ce04b440d881907be2ccc269881f0fe2135c0f389c9093a003c58881e100820d84147844f0842024c1e883b1086e17f433b8675071211a41e1866280830f841b884bd15c227841c385fb039a05a412e80410ce5027e1da81bd000a091c04383df07c202ac2108949012619c42fe8427160210dc33b867508d20c2c56f866314460cba049c42112920dfc33385f9084e2c0421b866d0cd211a418585110cb9021e4be8b33010d01762a881bd076a159c2138421129210dc580855b0ada11a42b4830b079e14442b14053816e0174029881a80bb0d9405b8005048e04b402e8b33010e0cc405c835d012603444e481e08127041c07c81e700362d0441f408791ba29a4446405d816e25f4029c33106f608b2024c21b03b9008e1bf836506b616ca00fc0bf004500160028049003e191c2cc8a950c86191c055837b0abe0cd431d401f803e00140298087085203a4002801f00a601240f2805c810f0ff415a405d84c20ba418d805d0b4e))) (q (q (ReplayFast.packedGroup 6 0x183430584f10722109c1bc835107590076113801b8c1e180420185f3037a00742ae838500be1034243801a803b183c0de8601080617cc00789db081a0ed428e860b035a007425e860506461822007c60f06fe003c304401d85a202f200dc9b50c01003e055855d070a183a004c05b00010016192803280070d8c52f802f018e030c52f8003018201c40228085105d000e52f8035004602b401e831301860dbc1cc83d104f20a4414282e9044e287c0f3824701ce029c00d801d000629c40048005040e2454496893112522b4c20a8514800b18dc31a85f30c620012004cb390c6226b2001c01d000601844848009119e12d447b4003801e000c41d88a5116622b4543827e801f231c04788f511f203bc4774003801e000c466400f801e2bcc272846d08e21354569827f1079007600e8a7111c2236441f88a711be2adc13f401d9302256448f897b14ca25fa00dc035018e03040148023015a00f4061836f073209e41488285044e287c0f38247003a01b4139836b0036074419f8b3307f2299c03c84d509b6278c015895f131e0234491402b96660144103804f127a0ac448d401d806a031c0608029007e008c056803d01860dbc1cc833b04f20a441428227143e079c123801d005601940b1806d0246006c02888f31162240c03588fa80a30bac599815d040e0864489402b818600fc05682470182008c113803503ce287c01e8285052209e4063802906de0e6400e833b00ca058c0368123003601e4028805900ce00ac035800f9192003c47f406b95e61394271846d08e213bc26a8ad304fe020a015c8af10762294456802b03ae027a033cb3307f2299c10384d509b2137c24d84ff00ce2b4c540891880cf245c530893680b30d9c062844307ee104420e852b08da278c57980d512d101460288367018a25444d0807f134d014602788cd1166000e001890a809f2ccc533820709aa24e449984df150100763dc82a5003a0aa4509403d804602b4033846a8047115406380c1005202b401a80a703ce08ac011806d009e10f401e802f0529013e11580350036079c01f8455048e039c06080c300b605340ab816102be227c112836f073207b427083af078e019422d804f012609a40cf830500a20bcc165825c80a300fc44f8051007e227c04a82c700f901461bf83bd140a0b1c22585eb02da1642027c03f113e0164027839700d60144319404f809e1f2c260405180f60b1c0284059807e022c04c863300b20842011c22b006a115406080ad018609e4011843c815b00fc06380c10186297c22840a781820df204ac03f0bba17c40a78592810701e4041884f10a62a04428408f814e235a046c415023207cc1f9401f807e007a043cb0b0d2501f601f839280f700fc03d4075822203ca01fc03f018601d201fc03f01fa021c29b808d028d00fe03a80c3145201d4061800105b2023c080803f035e02b201fc0b7024a036c03a81c914be023c09e807d01fe00fc07280e306ca26cc0928075139202fc0e483df16360252047c0750392023c0a140e5904e09f44cb40e3932a09f4412409591d6249c4cc8a991051023e0478095136d036e03a80c300020cdc03a831b050e0db459d40ad815a0d3206bc16b13d501d603a808681a726dc07f8144811b140404680c9866e08aa054c0c9015208aa068ca3b03e903164228219122102b617f832a804310bc21a8a5b004102160428068804710a401140a7960e22aa052c30f13f1028e0568224813f0d04069409d8ae211fa042c1a30352021204dcac90325026646e8a7112f9008e01182ac8127024c419821d042e2122049c841117e086c473408982f205cc01d400782ee001a043cb1103920324052814280af015c4b24085810a047a035c8e714e22652033c2d508a901864868a71135d015e12a8b0c80a705fc222890704da21b2027c69b0d1e0bbc3454049861a115a020c099012226da013c0d90485008e0d48342800f03dc0b880070035007646c88bb11ba229c03f88da801f0a7c25a400b809e256a002c46302610006000800b000a01ac11840058002003c08b800b000a08aa007c00b000212cc118400b8002072c0a4811313a6002c11680ab05bd002e0e5814902260b3c10181a90449001621d8364800300140078001008202dc055800b0456040c10f81ed004e07644e48a691402038c03282770472116c04980870046227c1c686c500c200741ce40278082002c11580a9000a003c08180010156091c0138365143203244d98a09036607144ff828901360e341b7808b072e0f1c1ce82c70735002e02080050002003c52f808908d60734366846900420c34213838d00162724024404194be08c4234809d004100761638aee801f01040f3800f14d227240ec80050002028c52f80ab016e0d9450c828f06c2008422d8469012600741158103113e019a020c041000a028c08180ab06ca015c5044023804616da020c0050002028c52f80ab01120734234802100ca109c3198053009201ec1b68041013d028e1188a5f005e11a421b809d884e08b41bd836514122764112409b80f616c41a38b1c811723845388980811311a4113846b03fe10a4155827b086d01ee52585b680af109c210843708d20ebc14680e5040a0d7c21c80db020e0e6402b801a80cf087c17281ed00c20e740118135025e1fb43f7827115dd) (ReplayFast.packedGroup 6 0xe8a003c03308d2126419e400594d212c400282d5052a036402e4005800a115c2348015006611bc19e8199033a007c013836f09560f1c1f28093000d0016002846a802b00540198469067a066c4ab81d51145005601982488023005400880588017020449d4007800e15c4005856f0c4a19fa00ec001003a13840518001003a13840378073044a0674069401b806a016403384f6801f000c02440078d46001c007803f007a1a7400d85b7076a0bdc01e869d003616dc1da81b90a1e1244234810d0d1a010434182d5061a03c401786890aea18dc15f805f0271010601e869d003616dc1da806b026d001e01f8041000e1a32020c03f0d9a1a0c00d85b7008201ac00d85b7007a1a741da800880831a8c01f86cd0d0600f434e82b305a21a24178833707ae018434f400787ae01d400380a4807f1a4c01e869d003616dc1da803f021a01442ba84930c6d00fe007803f079e1a8a01fc693007a1a7400d85b7076a021c4fe401b8036010401f801d05b207ac0a3843d0459010602581010d0603f400780f501ce00fc2ba81bf007a1a7435183cf05b2010c0208689030e090434680850001010e00480430c6d012e08080fd007e1a4c341813f13aa133c289800f0d4626ec02a822e807b1a8c01e83c7079e0f2400783c10d3d00f601e85b7007e012c02782b3009a1a4c0438195013a0224207404f801e1a8c0388693009b00f403e85b6809700f42db804b0566013416c8692809700f42db81c3009d00f602d81250c6e00e403686cd0d06010c047803d06c60ddc034816301a208b402580050642022c1e6403d811e016c03686cd0d0600e4092800105a22844116808b08661b3402b803d00a5023e028805a80db01b4118407b88d201de02480030461016e00786a300ee1a4c02d8689057a01c61e7804c80b71a8c00780770d26273426784c50242016c27680710d3d01de03b8427084211a416a843680ef003c092868301d6046c035800501062d1c000406b858a18da02ac37b01390136501804d0d3a0ed402a85b6809b0704233832d042a142426784970a66027401f807b000601340358001001e04fc12382db10fe28bc34f406b8d060704233832d042a142426786a300d610e4043406b8d0610842db831d00d6000c02684bd001e2c0434c80770d3d01ae196808b045d01061da804080870adc1628689008300742db400b8016010457e402180d60084132804280c3071c0ad818b000e062201ec44112ad001e048817702e203f4030800706c900e601c803c8087093c13388668043010c010824d00d5021604282e6811b02144fb40778a2606e44dd84c5092e06d456f8151142a049c1ba8196807700ec02c40418082002a018c03100ed022e1f4809c80a710cc0294089815e07aa042c06f00e60502018c2b300821dea004c9811316002440e8363130a00dc47083f900620204491834f09aa11b4558898680c3030c030404184ca0102041c001010221cc01b886906c6221c44483f9006222341a784d508da2ac4445408180061384244806480eb071c03a407f882600c43c9407d83960b641aa4055807e2342022c035008a030c5188af50102015203cc3ff03f501de4c988e304b2258203ac159061e0622038c389077501b60e28003012e02a2035c22100d6010c12b802080d7096443e406794be0222022ca5f0089001e52f800680c7297c066406194be02ca02aca5f00a900ee52f803a803b007422b801a803b00742348064803b10a4030801d03f1018618a81150036072c52c405b884e130a013c2e5004d00ce52f8032807300e40f24059800601da01cc2d5059a2804081401f94be007a003c039000d012652f804880a3000c026404f81fa037a011c3130045010e02180010e4e00ca024c0330001010e021803710e1010e44c83f9006222841b1889b113a0dcc1a784d509be253443d40418496008200ec1c301fa010400e81448083010407e81c30085010602080fd062203ec16b8108808303f40e18433028a01240208a48809303f40e18433028a010e16981a901c22b9a017c1cd067900b623482d10f8500ae13389bc8043008405b896b005e234c024891d005a0a0440a4021809224740168815008600bc4698209005625c43be896b07f2018c59986ef0172091c0928855008a0084124402d92d625c4024891d005e234c53384d508da0d8c4b68ab112dd00ae0158815005a25aa015c363005500b6024891d005e234c4418a99025a25ca015c96d12d600bc4698883005a012448e83f9069e1374251804f12c60144104802b1029014601683f9069e135425283691666087c064813a809f081c56740498efa00cc004881509c2000c3a08230803f007c04d404582fa007c253402f805e00f601b8000805f1df4019402b80060082011c30d02cd006e01f8230801f006c2c3803f0462183c00d858708ae00a418c82d900020c9401f822d0046100430480b5001e015417085350879003e00d858705b2000401481e3001e180c0e5814505a608f406b402988ae0b640e580490842040403a8547048a097c3c840238036161c22b803f0aba295c1e3860d08920c640808174803b00fc487401b8be6006c30382c7001e21bc28483b50c1a03b4305401b8be6006c00e855d00be008c1bd86088047183c1c2861108be06f40508401017614b422683b50906)) (q (ReplayFast.packedGroup 4 0x1ec21b4001800e012403b8029000a000408380f900060ce400880230075001603b8029003212c44174001800e0f4403b8005146e00cc0008313147a0dba002c00500ed001e0198001001200cc1b1801700ee28fc0078007000a007400d400983ca12c4004803304920084005803103020c6418d82e70672069404680630001002e019800909620794010824900160114000400b878e0dba004c01f0482036406e8033001200640004009806605140a381cb1519001e2588033000e003400a80091666081c0058013024a04bc00c887506c6098c4174013802a00340048b33000e081c0058a6709b213d41db83a7002500260068007006e2cbc483886d120a04bc01580cb004a0e9c4174007806e003446e8017043e299c26a84a500ee020c4c6800901020d8c490898300f20a740678989000e063c03f895a802b091c0f18184802701dc0028339105e004c00a8018801f003c1f24019801e27ea00bc00f0459000e00180050461005600c801701a500364a7803312fa007c00a803911e60124040800306c624ac116899f043e0894058801d008e07dc0068864803f01ec0324015807223cc106820710561384495400785360a641868a6a800b00cc235822d000a0a4c2348033067a067421e8000800b12c40038005005a29aa002c4b1000a) (ReplayFast.packedGroup 0 0x401984b1084e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15692 : (runProg 6 (evenMask 217) (s15692,get4 s15692 0) p15692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  intro h48 h84 h86 h88 h104 h106 h108 h116 h118 h126
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u116 (R u88 Z2898 88) 116) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u117 := (R (R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120) u126 126)
  have u102 := (R (R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120) u126 126)
  have u38 := (R u102 Z1924 102)
  have u115 := (R u117 (R u113 Z2530 113) 117)
  have u121 := (R u117 (R u113 Z2534 113) 117)
  have u97 := (R u117 (R u113 Z2535 113) 117)
  have u81 := (R u117 (R u113 Z2536 113) 117)
  have u124 := (R (R u116 (R (R (R Z2695 u84 84) u114 114) u115 115) 116) u120 120)
  have u100 := (R (R u116 (R (R (R Z2696 u84 84) u114 114) u115 115) 116) u120 120)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u118 (R u117 (R u113 Z2727 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2731 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2732 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2733 113) 117) 118)
  have u60 := (R u124 Z3071 124)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s15692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6772 u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z966 u81 81) u84 84) u115 115),(R u63 Z2814 63),(R Z5073 u86 86)⟩,⟨⟨(R u65 Z221 65),(R Z7100 u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1324,Z3380,(R Z5334 u86 86)⟩,⟨⟨(R u106 Z501 106),(R (R Z7267 u101 101) u108 108),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1515,Z3729,(R Z6064 u98 98)⟩,⟨⟨Z716,(R (R Z7647 u98 98) u108 108),Z716,Z716⟩,(R u48 Z2039 48),Z4877,Z6450⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6828,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1154 u24 24),(R u124 (R u106 Z3007 106) 124),(R Z5145 u120 120)⟩,⟨⟨(R u15 Z309 15),(R Z7157 u104 104),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1364,Z3489,(R (R Z5411 u86 86) u126 126)⟩,⟨⟨(R u79 Z557 79),(R Z7336 u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u63 (R u15 Z1572 15) 63),Z3828,Z6148⟩,⟨⟨(R u79 Z746 79),(R Z7735 u98 98),(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z4929 u84 84),Z6532⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6910 u104 104),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1285 u81 81) u121 121),(R Z3199 u54 54),(R Z5224 u84 84)⟩,⟨⟨(R u88 Z385 88),(R (R Z7197 u85 85) u108 108),(R u88 Z385 88),(R u88 Z385 88)⟩,Z1405,Z3593,(R Z5576 u126 126)⟩,⟨⟨Z605,(R Z7423 u85 85),Z605,Z605⟩,(R u49 (R u1 Z1675 1) 49),Z3878,Z6220⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z2344 u125 125),Z4966,(R (R Z6612 u101 101) u108 108)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z6985 u104 104),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1301,(R u63 Z3268 63),(R Z5263 u84 84)⟩,⟨⟨(R u65 Z449 65),(R Z7233 u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1479,Z3644,Z5980⟩,⟨⟨(R u79 Z658 79),Z7574,(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z1817 u97 97) u115 115),(R Z4771 u84 84),(R Z6316 u85 85)⟩,⟨Z889,(R u48 Z2471 48),Z5004,(R Z6721 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z6781 u85 85),(R u1 Z8 1),(R u1 Z8 1)⟩,Z973,(R (R (R Z2882 u24 24) u52 52) u54 54),(R Z5080 u86 86)⟩,⟨⟨Z261,Z7109,Z261,Z261⟩,Z1328,Z3412,(R (R Z5349 u86 86) u120 120)⟩,⟨⟨Z506,(R Z7278 u108 108),Z506,Z506⟩,Z1519,Z3756,(R Z6084 u108 108)⟩,⟨⟨Z720,(R Z7667 u104 104),Z720,Z720⟩,Z2083,Z4907,(R Z6464 u101 101)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6835,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u127 (R u124 Z3051 124) 127),(R (R Z5194 u84 84) u86 86)⟩,⟨⟨(R u79 Z334 79),Z7177,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1382,Z3505,Z5510⟩,⟨⟨Z574,(R Z7353 u98 98),Z574,Z574⟩,(R u127 (R u79 Z1598 79) 127),Z3832,Z6168⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7743 u98 98) u101 101) u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2191,(R (R Z4936 u84 84) u126 126),(R Z6548 u98 98)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6939 u85 85) u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1289,(R u63 Z3234 63),(R (R Z5234 u84 84) u126 126)⟩,⟨⟨(R Z401 u104 104),Z7218,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1421,Z3615,(R Z5699 u120 120)⟩,⟨⟨(R Z616 u108 108),(R Z7433 u85 85),(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R (R Z1734 u36 36) u38 38) u42 42),Z3882,Z6252⟩,⟨(R u79 Z789 79),(R u48 Z2351 48),Z4974,(R (R Z6636 u104 104) u108 108)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z7041,(R Z167 u36 36),(R Z167 u36 36)⟩,Z1305,(R u127 (R u124 Z3297 124) 127),(R Z5287 u84 84)⟩,⟨⟨Z462,(R Z7243 u108 108),Z462,Z462⟩,Z1500,Z3651,Z5996⟩,⟨⟨Z688,(R Z7588 u98 98),Z688,Z688⟩,(R (R Z1894 u38 38) u53 53),(R Z4779 u84 84),(R Z6348 u85 85)⟩,⟨(R (R (R Z914 u81 81) u84 84) u114 114),(R u48 (R Z2479 u47 47) 48),Z5030,(R Z6733 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6806,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z995 u24 24) u52 52),(R u49 Z2920 49),(R (R Z5087 u86 86) u126 126)⟩,⟨⟨(R u102 Z282 102),(R Z7118 u98 98),(R u102 Z282 102),(R u102 Z282 102)⟩,Z1333,Z3434,(R Z5367 u86 86)⟩,⟨⟨(R u79 Z539 79),(R (R Z7297 u85 85) u98 98),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1532,Z3761,Z6108⟩,⟨⟨(R u15 Z728 15),(R Z7681 u108 108),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u106 Z2110 106),Z4913,(R Z6476 u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6868 u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R u124 (R u116 Z3108 116) 124),(R (R Z5200 u84 84) u86 86)⟩,⟨⟨(R u79 Z343 79),(R Z7181 u104 104),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1393,Z3519,Z5536⟩,⟨⟨Z583,(R Z7361 u98 98),Z583,Z583⟩,Z1629,Z3849,Z6188⟩,⟨(R u79 Z757 79),(R Z2238 u108 108),(R Z4941 u86 86),(R Z6572 u101 101)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6963 u101 101),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1293,(R u127 Z3251 127),(R (R Z5244 u84 84) u120 120)⟩,⟨⟨(R u1 Z424 1),Z7223,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u124 Z1427 124),Z3619,(R (R Z5751 u120 120) u126 126)⟩,⟨⟨(R u15 Z622 15),(R (R Z7447 u85 85) u98 98),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1765,(R Z4734 u84 84),(R Z6268 u104 104)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u106 (R u102 Z2379 102) 106),Z4983,Z6660⟩⟩,⟨⟨⟨(R u100 Z180 100),Z7052,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1315,Z3324,(R (R Z5300 u84 84) u120 120)⟩,⟨⟨(R Z484 u42 42),(R (R Z7249 u98 98) u101 101),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1507,Z3680,Z6028⟩,⟨⟨Z702,(R Z7617 u104 104),Z702,Z702⟩,Z1977,(R Z4791 u86 86),Z6416⟩,⟨Z924,(R u49 Z2515 49),(R (R Z5055 u120 120) u126 126),Z6752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6819 u98 98),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1082,(R (R Z2986 u42 42) u60 60),Z5127⟩,⟨⟨(R u102 Z291 102),(R Z7136 u98 98),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1338,Z3458,(R (R Z5394 u86 86) u120 120)⟩,⟨⟨(R u79 Z550 79),(R Z7324 u101 101),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1551 u86 86) u126 126),Z3773,Z6128⟩,⟨⟨(R u79 Z742 79),(R Z7693 u98 98),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u106 Z2169 106),(R Z4923 u84 84),Z6500⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6896 u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1262,(R u63 Z3127 63),(R (R (R Z5207 u84 84) u86 86) u126 126)⟩,⟨⟨Z366,Z7187,Z366,Z366⟩,Z1397,Z3575,Z5560⟩,⟨⟨Z590,(R Z7371 u101 101),Z590,Z590⟩,(R u88 Z1646 88),Z3868,(R Z6204 u101 101)⟩,⟨(R u48 (R u15 Z762 15) 48),Z2300,(R (R Z4951 u86 86) u126 126),Z6588⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6972 u98 98),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1297,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R (R Z5255 u84 84) u120 120)⟩,⟨⟨(R u65 Z440 65),Z7229,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u124 Z1439 124),Z3637,Z5902⟩,⟨⟨(R u79 Z647 79),(R Z7568 u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1789 u36 36),Z4745,Z6292⟩,⟨Z864,(R u127 (R u79 Z2443 79) 127),(R Z4990 u126 126),Z6713⟩⟩,⟨⟨⟨Z194,(R (R Z7077 u85 85) u108 108),Z194,Z194⟩,Z1320,Z3352,(R Z5321 u86 86)⟩,⟨⟨(R u106 Z495 106),(R Z7256 u98 98),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1511,Z3704,(R Z6044 u85 85)⟩,⟨⟨Z709,Z7642,Z709,Z709⟩,(R Z2002 u47 47),Z4818,(R Z6432 u108 108)⟩,⟨Z941,(R u49 Z2551 49),(R Z5065 u84 84),(R Z6759 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6774 u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z967 u81 81) u84 84) u115 115),(R u63 Z2815 63),(R Z5074 u86 86)⟩,⟨⟨(R u65 Z225 65),Z7106,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1325,Z3392,(R (R Z5337 u86 86) u120 120)⟩,⟨⟨(R u106 Z503 106),(R Z7272 u104 104),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1516,Z3732,Z6068⟩,⟨⟨Z717,(R Z7653 u104 104),Z717,Z717⟩,Z2040,(R Z4891 u120 120),Z6452⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6829 u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u88 Z1161 88),Z3018,(R Z5147 u126 126)⟩,⟨⟨(R u15 Z320 15),(R Z7166 u108 108),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1366,Z3496,(R (R (R Z5416 u86 86) u120 120) u126 126)⟩,⟨⟨Z562,(R Z7338 u108 108),Z562,Z562⟩,(R u63 (R u15 Z1573 15) 63),Z3829,(R Z6152 u108 108)⟩,⟨⟨(R u79 Z747 79),(R (R Z7736 u98 98) u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z4931 u84 84),(R Z6536 u98 98)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6912 u108 108),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1286 u81 81) u121 121),Z3200,(R Z5227 u84 84)⟩,⟨⟨(R u88 Z391 88),Z7215,(R u88 Z391 88),(R u88 Z391 88)⟩,Z1406,Z3595,Z5655⟩,⟨⟨(R Z613 u108 108),(R (R Z7424 u85 85) u98 98),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u49 (R u1 Z1678 1) 49),Z3879,Z6232⟩,⟨(R u79 Z785 79),(R (R Z2345 u101 101) u125 125),Z4968,(R Z6616 u101 101)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6987 u108 108),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1302,(R u63 (R u48 Z3272 48) 63),(R (R Z5265 u84 84) u120 120)⟩,⟨⟨(R u65 Z450 65),Z7234,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1496 u125 125),Z3645,Z5984⟩,⟨⟨(R u79 Z659 79),Z7577,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u116 (R u100 Z1854 100) 116),(R Z4773 u84 84),(R Z6328 u85 85)⟩,⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R u48 (R Z2475 u47 47) 48),Z5006,(R Z6726 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6783 u85 85) u98 98),(R u1 Z9 1),(R u1 Z9 1)⟩,Z978,(R (R Z2883 u24 24) u54 54),(R Z5082 u86 86)⟩,⟨⟨(R Z270 u38 38),(R Z7110 u101 101),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1329,Z3413,(R Z5355 u86 86)⟩,⟨⟨(R u15 Z518 15),Z7282,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1520,Z3758,Z6088⟩,⟨⟨Z721,(R (R Z7668 u104 104) u108 108),Z721,Z721⟩,(R Z2104 u42 42),Z4908,(R Z6468 u104 104)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6841 u98 98) u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R u127 Z3063 127),(R (R Z5195 u84 84) u86 86)⟩,⟨⟨(R u79 Z335 79),(R Z7178 u98 98),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1389,Z3506,Z5515⟩,⟨⟨Z579,(R (R Z7355 u98 98) u104 104),Z579,Z579⟩,(R u127 (R u79 Z1599 79) 127),Z3842,Z6172⟩,⟨⟨(R u79 Z753 79),(R (R Z7747 u98 98) u101 101),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2230,(R Z4937 u86 86),(R (R Z6552 u98 98) u108 108)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6941 u85 85) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1290,(R u63 Z3238 63),(R Z5236 u84 84)⟩,⟨⟨Z406,(R Z7220 u104 104),Z406,Z406⟩,Z1423,Z3616,Z5726⟩,⟨⟨(R Z617 u108 108),(R (R Z7437 u85 85) u104 104),(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R Z1735 u36 36) u38 38),Z4025,(R Z6256 u98 98)⟩,⟨(R u79 Z790 79),(R u48 Z2352 48),(R Z4976 u120 120),(R Z6640 u104 104)⟩⟩,⟨⟨⟨Z172,Z7042,Z172,Z172⟩,Z1306,Z3317,(R (R Z5289 u84 84) u120 120)⟩,⟨⟨Z471,Z7244,Z471,Z471⟩,Z1502,Z3661,Z6008⟩,⟨⟨Z689,(R Z7596 u98 98),Z689,Z689⟩,(R (R Z1896 u38 38) u53 53),(R (R Z4781 u84 84) u120 120),Z6404⟩,⟨(R (R (R Z915 u81 81) u86 86) u114 114),(R u49 Z2509 49),(R Z5035 u126 126),Z6736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6812,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1046 u53 53),(R u49 Z2921 49),Z5104⟩,⟨⟨Z284,(R Z7121 u104 104),Z284,Z284⟩,Z1334,Z3437,(R (R Z5370 u86 86) u120 120)⟩,⟨⟨(R u79 Z543 79),(R (R Z7300 u85 85) u104 104),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1538,Z3762,(R Z6112 u85 85)⟩,⟨⟨(R u15 Z731 15),Z7684,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u106 Z2113 106),(R Z4918 u120 120),Z6480⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6873,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1235,(R u124 (R u116 Z3112 116) 124),(R (R Z5202 u84 84) u86 86)⟩,⟨⟨(R u79 Z344 79),Z7182,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1394,Z3536,Z5537⟩,⟨⟨Z584,Z7364,Z584,Z584⟩,(R Z1630 u24 24),Z3854,Z6192⟩,⟨Z758,(R Z2240 u108 108),(R Z4944 u86 86),(R Z6576 u104 104)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6964 u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1294,(R u127 Z3252 127),(R Z5247 u84 84)⟩,⟨⟨(R u1 Z426 1),Z7226,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u124 Z1430 124),Z3620,Z5823⟩,⟨⟨(R u15 Z634 15),(R (R (R Z7448 u85 85) u98 98) u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1783,(R Z4735 u86 86),Z6272⟩,⟨(R u49 (R u1 Z827 1) 49),(R u106 Z2381 106),Z4985,Z6672⟩⟩,⟨⟨⟨(R u100 Z182 100),Z7056,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1316,Z3328,(R (R Z5302 u84 84) u126 126)⟩,⟨⟨Z488,(R (R Z7250 u98 98) u104 104),Z488,Z488⟩,Z1508,Z3690,Z6032⟩,⟨⟨Z703,(R Z7626 u108 108),Z703,Z703⟩,Z1978,(R Z4793 u86 86),(R Z6420 u101 101)⟩,⟨Z926,(R (R u49 Z2524 49) u53 53),(R (R Z5057 u84 84) u86 86),Z6753⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6822 u104 104),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1084,(R (R Z2988 u42 42) u60 60),(R Z5135 u120 120)⟩,⟨⟨(R Z294 u86 86),Z7144,(R Z294 u86 86),(R Z294 u86 86)⟩,Z1340,Z3465,(R (R Z5396 u86 86) u126 126)⟩,⟨⟨(R u79 Z551 79),(R Z7327 u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1552 u86 86) u126 126),Z3823,(R Z6132 u98 98)⟩,⟨⟨(R u79 Z743 79),(R Z7717 u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u106 Z2172 106),(R Z4924 u84 84),Z6512⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6901,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1264,(R u63 Z3128 63),(R Z5208 u84 84)⟩,⟨⟨(R Z377 u24 24),(R Z7190 u85 85),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1399,Z3577,(R Z5563 u120 120)⟩,⟨⟨Z593,(R (R Z7378 u104 104) u108 108),Z593,Z593⟩,(R u88 Z1647 88),Z3873,(R Z6208 u104 104)⟩,⟨(R u15 Z764 15),(R Z2318 u47 47),Z4952,Z6600⟩⟩,⟨⟨⟨Z141,(R Z6975 u104 104),Z141,Z141⟩,Z1298,Z3264,(R (R Z5257 u84 84) u126 126)⟩,⟨⟨(R u65 Z441 65),(R Z7230 u101 101),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1441 u84 84),Z3639,Z5960⟩,⟨⟨(R u79 Z648 79),(R Z7571 u104 104),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u100 Z1796 100),(R Z4751 u84 84),(R Z6300 u85 85)⟩,⟨Z875,(R u127 (R u79 Z2446 79) 127),Z4991,Z6714⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7081 u85 85),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1321,Z3355,(R Z5327 u86 86)⟩,⟨⟨Z497,(R Z7258 u104 104),Z497,Z497⟩,Z1512,Z3706,Z6052⟩,⟨⟨Z711,(R Z7643 u98 98),Z711,Z711⟩,(R (R (R Z2027 u101 101) u104 104) u119 119),Z4820,Z6436⟩,⟨Z943,(R u49 Z2606 49),(R Z5067 u84 84),Z6760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6775,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z969 u81 81) u115 115),(R u63 Z2826 63),(R Z5075 u86 86)⟩,⟨⟨(R (R Z244 u85 85) u101 101),Z7107,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,Z1326,Z3395,(R (R Z5339 u86 86) u126 126)⟩,⟨⟨(R u106 Z504 106),(R (R Z7273 u104 104) u108 108),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1517,Z3735,(R Z6072 u101 101)⟩,⟨⟨Z718,(R Z7655 u108 108),Z718,Z718⟩,(R u48 Z2050 48),(R Z4904 u84 84),(R Z6456 u98 98)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6832 u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1181 u85 85) u119 119),(R u63 Z3037 63),Z5166⟩,⟨⟨(R u79 Z328 79),Z7175,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1369,Z3498,Z5425⟩,⟨⟨Z565,Z7339,Z565,Z565⟩,(R u127 (R u79 Z1589 79) 127),Z3830,Z6156⟩,⟨⟨(R u79 Z748 79),(R Z7740 u98 98),(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z4932 u84 84),(R (R Z6540 u98 98) u101 101)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6922 u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1287 u81 81) u121 121),(R Z3201 u54 54),(R Z5229 u84 84)⟩,⟨⟨(R u88 Z393 88),Z7216,(R u88 Z393 88),(R u88 Z393 88)⟩,Z1408,Z3613,(R Z5660 u120 120)⟩,⟨⟨(R Z614 u108 108),(R (R Z7427 u85 85) u104 104),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u49 (R u1 Z1679 1) 49),Z3880,Z6244⟩,⟨(R u79 Z786 79),(R (R Z2347 u101 101) u125 125),Z4971,(R Z6628 u101 101)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z6994 u98 98) u104 104),(R Z165 u36 36),(R Z165 u36 36)⟩,Z1303,(R u63 Z3273 63),(R (R Z5267 u84 84) u126 126)⟩,⟨⟨(R u65 Z452 65),Z7237,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1497 u85 85) u125 125),Z3647,Z5988⟩,⟨⟨(R u79 Z660 79),(R Z7581 u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R Z4776 u84 84),(R (R Z6332 u85 85) u108 108)⟩,⟨(R (R (R (R Z912 u81 81) u84 84) u86 86) u114 114),(R u48 (R Z2477 u47 47) 48),(R Z5009 u120 120),Z6730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6788 u85 85) u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,Z984,(R (R Z2884 u24 24) u52 52),(R Z5083 u86 86)⟩,⟨⟨Z275,(R Z7111 u104 104),Z275,Z275⟩,Z1331,Z3417,(R (R Z5360 u86 86) u120 120)⟩,⟨⟨(R u15 Z519 15),(R Z7286 u108 108),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1527,Z3759,Z6100⟩,⟨⟨Z722,(R Z7672 u104 104),Z722,Z722⟩,(R Z2107 u42 42),Z4909,Z6472⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6843 u98 98) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R u124 (R u116 Z3099 116) 124),(R (R Z5196 u84 84) u86 86)⟩,⟨⟨(R u79 Z340 79),Z7179,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1390,Z3512,(R Z5518 u120 120)⟩,⟨⟨Z580,(R Z7356 u98 98),Z580,Z580⟩,Z1606,Z3847,Z6184⟩,⟨⟨(R u79 Z754 79),(R (R (R Z7749 u98 98) u104 104) u108 108),(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z2236 u108 108),(R Z4938 u86 86),(R Z6556 u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6959,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1291,(R u63 (R Z3247 u47 47) 63),(R Z5239 u84 84)⟩,⟨⟨(R u1 Z414 1),Z7221,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u124 Z1424 124),Z3617,(R Z5731 u126 126)⟩,⟨⟨Z618,(R (R Z7439 u85 85) u108 108),Z618,Z618⟩,(R (R Z1736 u36 36) u42 42),Z4027,Z6260⟩,⟨(R u79 Z792 79),Z2358,(R Z4978 u126 126),(R Z6652 u104 104)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z7046 u104 104),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1307,Z3318,(R (R Z5291 u84 84) u126 126)⟩,⟨⟨(R Z481 u42 42),Z7247,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1503,Z3663,(R Z6012 u108 108)⟩,⟨⟨Z694,Z7604,Z694,Z694⟩,(R u118 (R u102 Z1970 102) 118),(R (R Z4783 u84 84) u126 126),Z6408⟩,⟨Z917,(R u49 Z2511 49),Z5042,Z6737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6817,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1049 u53 53),(R u49 Z2932 49),Z5109⟩,⟨⟨(R u102 Z286 102),(R Z7123 u108 108),(R u102 Z286 102),(R u102 Z286 102)⟩,Z1336,Z3452,(R (R Z5372 u86 86) u126 126)⟩,⟨⟨(R u79 Z544 79),(R Z7322 u98 98),(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1548 u86 86) u126 126),Z3763,Z6120⟩,⟨⟨(R u15 Z732 15),(R (R Z7690 u98 98) u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R Z2135 u97 97) u121 121),(R Z4920 u126 126),Z6492⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6884,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1236,(R u124 (R u116 Z3115 116) 124),(R (R Z5203 u84 84) u86 86)⟩,⟨⟨(R u79 Z346 79),(R Z7183 u108 108),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1395,Z3553,(R Z5539 u120 120)⟩,⟨⟨Z585,(R Z7365 u108 108),Z585,Z585⟩,(R Z1631 u24 24),Z3861,(R Z6196 u98 98)⟩,⟨(R u15 Z759 15),(R u48 Z2249 48),(R Z4946 u86 86),Z6580⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6970,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1295,(R u127 Z3258 127),(R Z5252 u84 84)⟩,⟨⟨(R u65 Z434 65),Z7227,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u124 Z1433 124),Z3632,(R Z5854 u120 120)⟩,⟨⟨(R u79 Z645 79),(R (R Z7452 u85 85) u98 98),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1787 u36 36),Z4737,(R Z6276 u108 108)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u102 Z2383 102),Z4986,(R Z6688 u108 108)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z7061 u104 104),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1317,Z3335,(R (R Z5304 u84 84) u120 120)⟩,⟨⟨(R u106 Z489 106),(R Z7251 u98 98),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1509,Z3697,Z6036⟩,⟨⟨Z705,(R Z7636 u104 104),Z705,Z705⟩,Z1981,(R (R Z4796 u86 86) u120 120),(R Z6424 u104 104)⟩,⟨Z938,(R u49 Z2549 49),(R Z5061 u84 84),(R Z6754 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6824 u108 108),Z35,Z35⟩,Z1093,(R (R Z2989 u42 42) u60 60),(R Z5137 u126 126)⟩,⟨⟨Z300,(R Z7151 u101 101),Z300,Z300⟩,Z1341,Z3467,(R (R Z5405 u86 86) u120 120)⟩,⟨⟨(R u79 Z555 79),Z7331,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u63 (R u15 Z1563 15) 63),Z3826,Z6136⟩,⟨⟨(R u79 Z744 79),(R Z7726 u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u106 Z2181 106),(R Z4925 u84 84),(R Z6516 u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6904,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1282 u81 81),(R u63 Z3140 63),(R Z5209 u84 84)⟩,⟨⟨(R Z378 u24 24),(R (R Z7192 u85 85) u98 98),(R Z378 u24 24),(R Z378 u24 24)⟩,Z1400,Z3579,Z5572⟩,⟨⟨Z594,(R Z7391 u108 108),Z594,Z594⟩,Z1655,Z3874,Z6212⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z2319 u47 47),Z4953,(R (R Z6604 u101 101) u104 104)⟩⟩,⟨⟨⟨Z155,(R Z6977 u108 108),Z155,Z155⟩,Z1299,(R u63 Z3266 63),(R Z5260 u84 84)⟩,⟨⟨(R u65 Z446 65),(R Z7231 u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1447,Z3641,Z5964⟩,⟨⟨(R u79 Z656 79),Z7572,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u100 Z1798 100),(R Z4752 u86 86),(R Z6302 u85 85)⟩,⟨Z887,(R u127 (R u79 Z2447 79) 127),(R Z4999 u120 120),Z6718⟩⟩,⟨⟨⟨(R u1 Z201 1),Z7095,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1322,Z3359,(R Z5329 u86 86)⟩,⟨⟨(R u106 Z498 106),(R Z7260 u108 108),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1513,Z3725,Z6056⟩,⟨⟨Z714,(R (R Z7645 u98 98) u104 104),Z714,Z714⟩,(R (R Z2029 u101 101) u119 119),(R Z4823 u120 120),Z6446⟩,⟨Z960,(R u49 Z2608 49),(R (R Z5070 u84 84) u120 120),Z6763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6780 u85 85),(R u1 Z7 1),(R u1 Z7 1)⟩,Z972,(R (R (R Z2881 u24 24) u52 52) u54 54),(R Z5077 u86 86)⟩,⟨⟨Z255,(R Z7108 u98 98),Z255,Z255⟩,Z1327,Z3399,(R Z5346 u86 86)⟩,⟨⟨(R u106 Z505 106),(R Z7277 u104 104),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1518,Z3739,Z6080⟩,⟨⟨Z719,(R (R Z7662 u101 101) u108 108),Z719,Z719⟩,(R (R Z2053 u36 36) u38 38),(R Z4905 u86 86),Z6460⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6834 u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u88 Z1216 88),(R u127 (R u124 Z3050 124) 127),(R Z5180 u120 120)⟩,⟨⟨(R u79 Z331 79),Z7176,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1381,Z3500,Z5437⟩,⟨⟨Z569,Z7349,Z569,Z569⟩,(R u127 (R u79 Z1595 79) 127),Z3831,Z6166⟩,⟨⟨(R u79 Z750 79),(R (R Z7742 u98 98) u101 101),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2189,(R (R Z4934 u84 84) u120 120),(R (R Z6544 u98 98) u104 104)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6925 u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1288,(R Z3203 u54 54),(R (R Z5232 u84 84) u120 120)⟩,⟨⟨(R u88 Z396 88),(R Z7217 u98 98),(R u88 Z396 88),(R u88 Z396 88)⟩,Z1411,Z3614,(R Z5662 u126 126)⟩,⟨⟨(R Z615 u108 108),(R (R Z7429 u85 85) u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R (R Z1733 u36 36) u38 38) u42 42),Z3881,Z6248⟩,⟨(R u79 Z787 79),Z2348,Z4973,(R Z6632 u104 104)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z7040,(R Z166 u36 36),(R Z166 u36 36)⟩,Z1304,(R u63 (R u48 Z3274 48) 63),(R Z5286 u84 84)⟩,⟨⟨Z459,(R Z7241 u104 104),Z459,Z459⟩,(R (R Z1499 u85 85) u125 125),Z3649,(R Z5992 u98 98)⟩,⟨⟨Z669,Z7587,Z669,Z669⟩,Z1886,(R Z4778 u84 84),(R Z6336 u85 85)⟩,⟨(R (R (R (R Z913 u81 81) u84 84) u86 86) u114 114),(R u48 (R Z2478 u47 47) 48),(R Z5011 u126 126),Z6731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6792 u85 85),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z992 u24 24) u52 52),(R (R (R Z2885 u24 24) u52 52) u54 54),(R (R Z5085 u86 86) u120 120)⟩,⟨⟨(R u102 Z277 102),(R Z7113 u108 108),(R u102 Z277 102),(R u102 Z277 102)⟩,Z1332,Z3420,(R Z5365 u86 86)⟩,⟨⟨(R u15 Z531 15),Z7289,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1529,Z3760,Z6104⟩,⟨⟨Z723,(R Z7673 u108 108),Z723,Z723⟩,(R Z2108 u42 42),Z4910,(R Z6474 u108 108)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6864 u104 104) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R u124 (R u116 Z3106 116) 124),(R (R Z5197 u84 84) u86 86)⟩,⟨⟨(R u79 Z341 79),(R Z7180 u101 101),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1392,Z3517,Z5534⟩,⟨⟨Z581,(R (R Z7357 u98 98) u108 108),Z581,Z581⟩,(R Z1628 u24 24),Z3848,Z6186⟩,⟨⟨(R u79 Z755 79),(R (R Z7762 u98 98) u108 108),(R u79 Z755 79),(R u79 Z755 79)⟩,(R Z2237 u108 108),(R Z4939 u86 86),(R Z6568 u98 98)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6962,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1292,(R u127 Z3249 127),(R Z5241 u84 84)⟩,⟨⟨(R u1 Z415 1),(R Z7222 u108 108),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1426,Z3618,(R Z5740 u120 120)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z7446 u85 85) u98 98) u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z1737 u38 38) u42 42),Z4733,(R Z6264 u101 101)⟩,⟨(R Z810 u112 112),(R u48 Z2364 48),Z4980,(R Z6656 u108 108)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z7048 u108 108),(R u100 Z176 100),(R u100 Z176 100)⟩,Z1308,Z3320,(R Z5298 u84 84)⟩,⟨⟨(R Z483 u42 42),(R Z7248 u98 98),(R Z483 u42 42),(R Z483 u42 42)⟩,Z1504,Z3665,Z6016⟩,⟨⟨Z695,(R Z7611 u101 101),Z695,Z695⟩,(R (R u102 (R (R Z1972 u98 98) u101 101) 102) u104 104),(R Z4785 u86 86),(R Z6412 u98 98)⟩,⟨Z922,(R u49 Z2513 49),(R Z5046 u126 126),(R Z6741 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6818,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1081,Z2965,(R Z5114 u126 126)⟩,⟨⟨(R u102 Z288 102),Z7127,(R u102 Z288 102),(R u102 Z288 102)⟩,Z1337,Z3456,(R Z5391 u86 86)⟩,⟨⟨(R u79 Z545 79),Z7323,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1550 u86 86) u126 126),Z3764,Z6124⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z7692 u98 98) u108 108),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R u106 Z2168 106),(R (R Z4921 u84 84) u86 86),(R Z6496 u98 98)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6889,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1259,(R u124 (R Z3120 u108 108) 124),(R (R (R Z5205 u84 84) u86 86) u120 120)⟩,⟨⟨Z353,Z7184,Z353,Z353⟩,Z1396,Z3560,(R Z5541 u126 126)⟩,⟨⟨Z588,Z7369,Z588,Z588⟩,(R u88 Z1643 88),Z3866,Z6200⟩,⟨(R u15 Z761 15),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R Z4949 u86 86) u120 120),(R Z6584 u108 108)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6971,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1296,(R u127 Z3259 127),(R Z5253 u84 84)⟩,⟨⟨(R u65 Z437 65),(R Z7228 u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u124 Z1436 124),Z3633,Z5890⟩,⟨⟨(R u79 Z646 79),Z7567,(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1788 u36 36),Z4738,Z6280⟩,⟨(R u49 (R u1 Z831 1) 49),(R u106 (R u102 Z2392 102) 106),(R Z4988 u120 120),Z6700⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z7070 u85 85),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1319,Z3351,(R (R (R Z5311 u84 84) u120 120) u126 126)⟩,⟨⟨(R u106 Z492 106),(R (R Z7252 u98 98) u108 108),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1510,Z3703,Z6040⟩,⟨⟨Z708,(R Z7638 u108 108),Z708,Z708⟩,Z1990,Z4813,Z6428⟩,⟨Z940,(R u49 Z2550 49),(R Z5062 u84 84),(R Z6757 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6825,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1129,(R (R Z2991 u42 42) u60 60),Z5140⟩,⟨⟨(R u15 Z308 15),(R (R Z7153 u104 104) u108 108),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1343,Z3488,(R (R Z5409 u86 86) u120 120)⟩,⟨⟨(R u79 Z556 79),(R Z7333 u98 98),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u63 (R u15 Z1569 15) 63),Z3827,(R Z6144 u104 104)⟩,⟨⟨(R u79 Z745 79),(R (R Z7734 u98 98) u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z4926 u84 84),Z6520⟩⟩,⟨⟨⟨Z88,Z6905,Z88,Z88⟩,(R (R Z1283 u81 81) u121 121),Z3196,(R Z5222 u84 84)⟩,⟨⟨(R u88 Z382 88),(R (R Z7195 u85 85) u104 104),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1402,Z3589,(R Z5574 u120 120)⟩,⟨⟨Z602,(R Z7411 u85 85),Z602,Z602⟩,(R u49 (R u1 Z1669 1) 49),Z3875,(R Z6216 u108 108)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R Z2342 u101 101) u125 125),Z4960,(R Z6608 u101 101)⟩⟩,⟨⟨⟨Z158,Z6981,Z158,Z158⟩,Z1300,(R u63 (R u48 Z3267 48) 63),(R Z5262 u84 84)⟩,⟨⟨(R u65 Z447 65),Z7232,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1470,Z3642,Z5968⟩,⟨⟨(R u79 Z657 79),(R Z7573 u108 108),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u100 Z1800 100),(R Z4770 u84 84),(R (R Z6312 u85 85) u98 98)⟩,⟨Z888,(R u48 Z2465 48),(R Z5001 u126 126),Z6719⟩⟩,⟨⟨⟨(R u1 Z213 1),Z7096,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1323,Z3372,(R Z5332 u86 86)⟩,⟨⟨(R u106 Z500 106),Z7264,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1514,Z3726,Z6060⟩,⟨⟨Z715,(R Z7646 u98 98),Z715,Z715⟩,(R u48 Z2038 48),Z4832,Z6448⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R u49 Z2610 49),(R (R Z5072 u84 84) u126 126),Z6768⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15692 ok15692)
