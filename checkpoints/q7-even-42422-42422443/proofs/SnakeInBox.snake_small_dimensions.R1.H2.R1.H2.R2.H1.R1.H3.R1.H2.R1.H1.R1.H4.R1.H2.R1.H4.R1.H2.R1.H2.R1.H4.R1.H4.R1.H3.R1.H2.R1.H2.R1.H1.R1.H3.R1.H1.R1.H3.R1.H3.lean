import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s21630 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963872585778118714) (lf 155653) (lf 155653)) (node (lf 90068884532266470469812234) (lf 119852807913524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1777879) (lf 8117540285406610391122) (lf 1777879) (lf 1777879)) (lf 139105067245757)) (node (node (lf 7453250302387237781643) (lf 774698304234946576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11585104750433446281242) (lf 9298167932724164952142) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1990891) (lf 3490077)) (node (node (lf 12013723795) (lf 1008892084880932892) (lf 12013723795) (lf 12013723795)) (node (lf 11953940565910645915652) (lf 7748515297854340235284) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13429788191944845590572) (lf 3359067)) (node (node (lf 121506572230797) (lf 11543167020) (lf 121506572230797) (lf 121506572230797)) (node (lf 53331750412305) (lf 108862791794726) (lf 53331750412305) (lf 53331750412305)) (lf 2007157) (lf 89620667072540))) (node (node (node (lf 1597587) (lf 138546787147840) (lf 1597587) (lf 1597587)) (node (lf 1351139265865949226) (lf 1008908577555349562) (lf 1351139265865949226) (lf 1351139265865949226)) (lf 1126020317460381850) (lf 9445872513899808129212)) (node (node (lf 10537279629) (lf 9664200720) (lf 10537279629) (lf 10537279629)) (node (lf 1126002723126591642) (lf 103363220307976) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16443547845) (lf 3408175)) (node (node (lf 1237015) (lf 837764092583575592) (lf 1237015) (lf 1237015)) (node (lf 15772278987) (lf 134151559610406) (lf 15772278987) (lf 15772278987)) (lf 7584211023) (lf 3342691)) (node (node (lf 8117414155484147122316) (lf 117659287601196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 102158438002440724053245970) (lf 111063291478076) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2023655) (lf 102265520603176))) (node (node (node (lf 2617319431) (lf 1008919577168183374) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 16912449600) (lf 96218744414351) (lf 96218744414351)) (lf 16980386013) (lf 8658067553)) (node (node (lf 13892706443) (lf 1080943082922999824) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311917) (lf 93467883945996) (lf 68723839311917) (lf 68723839311917)) (lf 1908841) (lf 3440961)) (node (node (lf 1777801) (lf 123151745187880) (lf 1777801) (lf 1777801)) (node (lf 14027366541) (lf 107764085456946) (lf 14027366541) (lf 14027366541)) (lf 13577380161132323242088) (lf 3309941)) (node (node (lf 4362346525) (lf 9298167914032467279916) (lf 4362346525) (lf 4362346525)) (node (lf 64327135158341) (lf 118761215164496) (lf 64327135158341) (lf 64327135158341)) (lf 17248887001) (lf 963864889196724268))) (node (node (node (lf 1188959098322862084) (lf 1080987066810892384) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133052920774802) (lf 14362001492) (lf 133052920774802) (lf 133052920774802)) (lf 1153045214162190496) (lf 3318163)) (node (node (lf 114909770817673) (lf 85766202359836) (lf 114909770817673) (lf 114909770817673)) (node (lf 175926223011872) (lf 7231871355800711905300) (lf 175926223011872) (lf 175926223011872)) (lf 16040960235) (lf 3195211)) (node (node (lf 14698111115) (lf 131948912214056) (lf 14698111115) (lf 14698111115)) (node (lf 12322920481182758551566) (lf 134153572876356) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1153054011597586640) (lf 119857706909763)) (node (node (lf 1466531) (lf 102260219002932) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788998) (lf 7969876248729490063420) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16846315707) (lf 131952334995508)))) (node (node (node (node (lf 1106053) (lf 1135009371618508858) (lf 1106053) (lf 1106053)) (node (lf 102815948431499) (lf 1080987063388209204) (lf 102815948431499) (lf 102815948431499)) (lf 12765561280206010400794) (lf 141304224719085)) (node (node (lf 9887580933094851559428) (lf 774698306382430224) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 138001394393267) (lf 1135030259721961556) (lf 138001394393267) (lf 138001394393267)) (lf 8929278100447367282850) (lf 3473695)) (node (node (lf 14161436819) (lf 119857237147676) (lf 14161436819) (lf 14161436819)) (node (lf 12027736546106338197510) (lf 7969939277134040809492) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906726061) (lf 3318163)) (node (node (lf 121506840682645) (lf 102266124582956) (lf 121506840682645) (lf 121506840682645)) (node (lf 1513271052884099088) (lf 8117414160427787976742) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 13724936101522781798484) (lf 10940022812))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884109) (lf 123157785346106) (lf 130304812884109) (lf 130304812884109)) (lf 53332555816989) (lf 1056879)) (node (node (lf 11611119757) (lf 1134986279256588304) (lf 11611119757) (lf 11611119757)) (node (lf 35738222026781) (lf 134149546344456) (lf 35738222026781) (lf 35738222026781)) (lf 7986798663) (lf 3424565)) (node (node (lf 1237127) (lf 963864884028997672) (lf 1237127) (lf 1237127)) (node (lf 14027415749) (lf 1540156) (lf 14027415749) (lf 14027415749)) (lf 16175194343) (lf 3195245)) (node (node (lf 221207) (lf 927836086876094508) (lf 221207) (lf 221207)) (node (lf 1089990970954113218) (lf 120958896275516) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16577896681) (lf 10939433000))) (node (node (node (lf 10134560903) (lf 117660831105108) (lf 10134560903) (lf 10134560903)) (node (lf 96218677297294) (lf 119852807913536) (lf 96218677297294) (lf 96218677297294)) (lf 1135030266232520860) (lf 8657838145)) (node (node (lf 7600842263877932630150) (lf 9298167898639304491024) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570810909) (lf 127552744914956) (lf 68723570810909) (lf 68723570810909)) (lf 1621353597059760168) (lf 3547567)) (node (node (lf 3959660571) (lf 131948912050216) (lf 3959660571) (lf 3959660571)) (node (lf 15906611397) (lf 120958225186866) (lf 15906611397) (lf 15906611397)) (lf 13577380161132188991568) (lf 3219847)) (node (node (lf 6510092321) (lf 1135002771930906670) (lf 6510092321) (lf 6510092321)) (node (lf 64327672078421) (lf 118761349382226) (lf 64327672078421) (lf 64327672078421)) (lf 1153056760913527000) (lf 11678277678))) (node (node (node (lf 79174032212100) (lf 702640711002193936) (lf 79174032212100) (lf 79174032212100)) (node (lf 64324987412501) (lf 16912449620) (lf 64324987412501) (lf 64324987412501)) (lf 942183) (lf 3195149)) (node (node (lf 936836693155233932) (lf 1134992876326256668) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 175930450911264) (lf 103364025614356) (lf 175930450911264) (lf 175930450911264)) (lf 16040943819) (lf 3457359)) (node (node (lf 33537050976269) (lf 95669054717996) (lf 33537050976269) (lf 33537050976269)) (node (lf 131405666967695) (lf 134154378182736) (lf 131405666967695) (lf 131405666967695)) (lf 7718199347) (lf 837759150552727568)) (node (node (lf 88859811120682653817520134) (lf 5637668916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135804116164807) (lf 9002956967253887303740) (lf 135804116164807) (lf 135804116164807)) (lf 9298289549712696230074) (lf 1335350)))) (node (node (node (node (lf 1597573) (lf 5637668899) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 13825065014) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 138003542139091) (lf 141304224522429)) (node (node (lf 95117487743115) (lf 927820693310439440) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816351084699) (lf 76974940848136) (lf 102816351084699) (lf 102816351084699)) (lf 7852630117) (lf 3424553)) (node (node (lf 10182981046450943836164) (lf 927827290783072284) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 963883583311200390) (lf 9003001981259928535060) (lf 963883583311200390) (lf 963883583311200390)) (lf 16980517101) (lf 3473761)) (node (node (lf 103914386137229) (lf 9297996777246626889772) (lf 103914386137229) (lf 103914386137229)) (node (lf 132505178595473) (lf 103365502009386) (lf 132505178595473) (lf 132505178595473)) (lf 13724936101521842143284) (lf 85767544659996))) (node (node (node (lf 4630683653) (lf 16107724912) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674252) (lf 1135009369000935482) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 68725987057749) (lf 2105595)) (node (node (lf 3154255887) (lf 123154966773776) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860085) (lf 7748515291257270468616) (lf 68723570860085) (lf 68723570860085)) (lf 15638257863) (lf 3359035)) (node (node (lf 1237141) (lf 1135001672419213352) (lf 1237141) (lf 1237141)) (node (lf 14832722117) (lf 1704016) (lf 14832722117) (lf 14832722117)) (lf 16040943791) (lf 3375473)) (node (node (lf 1319067) (lf 1008900880974118956) (lf 1319067) (lf 1319067)) (node (lf 8929206034056095482002) (lf 114362363281476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023657) (lf 94568939159596))) (node (node (node (lf 13355835527) (lf 138549404860500) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 1135026961187029056) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 12987084341976316444704) (lf 2105585)) (node (node (lf 10035389081661512728588) (lf 94568469331996) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 139100906021021) (lf 103364025614356) (lf 139100906021021) (lf 139100906021021)) (lf 16175145189) (lf 3260741)) (node (node (lf 6107389979) (lf 14630469672) (lf 6107389979) (lf 6107389979)) (node (lf 1062970472298791108) (lf 118759872987196) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 141303419347177) (lf 3506557)) (node (node (lf 1319057) (lf 138550143057966) (lf 1319057) (lf 1319057)) (node (lf 64327403610133) (lf 134154915053656) (lf 64327403610133) (lf 64327403610133)) (lf 8389615675) (lf 1335348))) (node (node (node (lf 9597722763) (lf 774698303698042896) (lf 9597722763) (lf 9597722763)) (node (lf 11363716799950764785684) (lf 131956025983066) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1925349) (lf 3490065)) (node (node (lf 1812111379) (lf 837755296893321244) (lf 1812111379) (lf 1812111379)) (node (lf 680003) (lf 118757188632596) (lf 680003) (lf 680003)) (lf 15772246187) (lf 3244369)) (node (node (lf 85837127663781805736280084) (lf 94562295382060) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 131405532684431) (lf 134154915053656) (lf 131405532684431) (lf 131405532684431)) (lf 16443662547) (lf 89619862028304)) (node (node (lf 126455045701766) (lf 14362001460) (lf 126455045701766) (lf 126455045701766)) (node (lf 1108004270018969750) (lf 9003002003250161090620) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 68727329366077) (lf 119857706909750)))) (node (node (node (node (lf 1597575) (lf 119857706909760) (lf 1597575) (lf 1597575)) (node (lf 33538124898317) (lf 119852807913526) (lf 33538124898317) (lf 33538124898317)) (lf 138003407790235) (lf 139104127525053)) (node (node (lf 11610988683) (lf 9664118800) (lf 11610988683) (lf 11610988683)) (node (lf 846779546229620890) (lf 7748299118475156291592) (lf 846779546229620890) (lf 846779546229620890)) (lf 16443580645) (lf 3309867)) (node (node (lf 10182981059645553156100) (lf 1134992876326518812) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1663051) (lf 108862791794726) (lf 1663051) (lf 1663051)) (lf 15906676909) (lf 3162467)) (node (node (lf 6936696433977169445004) (lf 1008900880973955116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 132506252353681) (lf 103366038880306) (lf 132506252353681) (lf 132506252353681)) (lf 7986896983) (lf 1008913529384468508))) (node (node (node (lf 10000375941) (lf 16913031292) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810471) (lf 14362001472) (lf 61026049810471) (lf 61026049810471)) (lf 15101305051) (lf 2056431)) (node (node (lf 9731956871) (lf 9298086833846011674640) (lf 9731956871) (lf 9731956871)) (node (lf 35738221977645) (lf 81373255860236) (lf 35738221977645) (lf 35738221977645)) (lf 16577781959) (lf 3522875)) (node (node (lf 1220745) (lf 102258474123304) (lf 1220745) (lf 1220745)) (node (lf 14832722061) (lf 1900648) (lf 14832722061) (lf 14832722061)) (lf 8855513644349823500462) (lf 3539313)) (node (node (lf 1269903) (lf 9298122878036193493036) (lf 1269903) (lf 1269903)) (node (lf 48933972369429) (lf 127556503011396) (lf 48933972369429) (lf 48933972369429)) (lf 2105589) (lf 11544059948))) (node (node (node (lf 7305658333200028598407) (lf 1135024764781297750) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031319405306755432466) (lf 119860592590926) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1153045214430691536) (lf 3219847)) (node (node (lf 114908697059469) (lf 9297933718055750565916) (lf 114908697059469) (lf 114908697059469)) (node (lf 138551150198940) (lf 118757188632596) (lf 138551150198940) (lf 138551150198940)) (lf 7315742795) (lf 3211591)) (node (node (lf 14698127515) (lf 113255335444520) (lf 14698127515) (lf 14698127515)) (node (lf 1062970471896088716) (lf 115461874925636) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1153054011731837160) (lf 3408255)) (node (node (lf 352291) (lf 442420) (lf 352291) (lf 352291)) (node (lf 64327135043605) (lf 134156257230956) (lf 64327135043605) (lf 64327135043605)) (lf 16980599019) (lf 13086916660))) (node (node (node (lf 13624270987) (lf 927820693310341136) (lf 13624270987) (lf 13624270987)) (node (lf 1396180759362191382) (lf 138554572243056) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 1925351) (lf 3293461)) (node (node (lf 10134659219) (lf 9297996768450533867548) (lf 10134659219) (lf 10134659219)) (node (lf 1728707) (lf 7231970434992514236436) (lf 1728707) (lf 1728707)) (lf 68727060930661) (lf 3424599)) (node (node (lf 86322065875085) (lf 981879282806980652) (lf 86322065875085) (lf 86322065875085)) (node (lf 1071971074416623758) (lf 134156257230956) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16846315731) (lf 1080953530431176720)) (node (node (lf 162734700568584) (lf 16912449588) (lf 162734700568584) (lf 162734700568584)) (node (lf 189121973370964) (lf 9002956971651933814852) (lf 189121973370964) (lf 189121973370964)) (lf 114852675792889672121417788) (lf 102265520652346))))) (node (node (node (node (node (lf 90119) (lf 981886984287633466) (lf 90119) (lf 90119)) (node (lf 102816082665643) (lf 123151745450036) (lf 102816082665643) (lf 102816082665643)) (node (lf 1843417) (lf 9002984000946279481426) (lf 1843417) (lf 1843417)) (lf 139105067180253)) (node (node (lf 1155085) (lf 774698305040252944) (lf 1155085) (lf 1155085)) (node (lf 11585104750433446215706) (lf 9298239990318203011150) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1925283) (lf 3522845)) (node (node (lf 14161207443) (lf 1134992876326354972) (lf 14161207443) (lf 14161207443)) (node (lf 11953940565910645915652) (lf 7969876226739257507860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104396091627) (lf 3391835)) (node (node (lf 121508719730843) (lf 94563637575724) (lf 121508719730843) (lf 121508719730843)) (node (lf 62127843434513) (lf 111061815083046) (lf 62127843434513) (lf 62127843434513)) (lf 68727329415253) (lf 89620667088924))) (node (node (node (lf 7158066364012550996100) (lf 13826023502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 1135009369000771642) (lf 103915460059277) (lf 103915460059277)) (lf 1810525) (lf 9335178535360133824700)) (node (node (lf 11611021453) (lf 79170474868752) (lf 11611021453) (lf 11611021453)) (node (lf 1548349) (lf 107761266884616) (lf 1548349) (lf 1548349)) (lf 1099008067021611204) (lf 3440943)) (node (node (lf 3691175955) (lf 94562295316520) (lf 3691175955) (lf 3691175955)) (node (lf 15772377291) (lf 1392682) (lf 15772377291) (lf 15772377291)) (lf 7584210991) (lf 3211625)) (node (node (lf 8117414157133615890572) (lf 123156845821996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 102158438020455122562727954) (lf 114361826410556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2023639) (lf 10939269160))) (node (node (node (lf 4764803079) (lf 1080977171206242382) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 113255335444544) (lf 131403384971431) (lf 131403384971431)) (lf 15101304989) (lf 8658067521)) (node (node (lf 11745222791) (lf 1134986279256752144) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311901) (lf 103363488743436) (lf 68723839311901) (lf 68723839311901)) (lf 62129454243881) (lf 3473729)) (node (node (lf 972865490509791368) (lf 131948911951912) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 15906611409) (lf 108863597101106) (lf 15906611409) (lf 15906611409)) (lf 13577312605488510992464) (lf 3252619)) (node (node (lf 6509830173) (lf 95661807009838) (lf 6509830173) (lf 6509830173)) (node (lf 46734814781461) (lf 120960238452816) (lf 46734814781461) (lf 46734814781461)) (lf 2105577) (lf 981879287706239020))) (node (node (node (lf 1188972292462395396) (lf 1135030262339436640) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1089973376418857106) (lf 14630469716) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 843877) (lf 3211529)) (node (node (lf 720655664502898824) (lf 10469408796) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 175930450911292) (lf 7748380189865518874644) (lf 175930450911292) (lf 175930450911292)) (lf 16846266603) (lf 3244363)) (node (node (lf 14698373275) (lf 138546787287080) (lf 14698373275) (lf 14698373275)) (node (lf 12322920481182758518798) (lf 129755660517446) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 1990771) (lf 89619861667856)) (node (node (lf 1368103) (lf 1008908577555300404) (lf 1368103) (lf 1368103)) (node (lf 12617969311018801217558) (lf 9002893916859104002108) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 16846250203) (lf 138549404860468)))) (node (node (node (node (lf 1138821) (lf 524323) (lf 1138821) (lf 1138821)) (node (lf 129205167038635) (lf 1135030259721961524) (lf 129205167038635) (lf 129205167038635)) (lf 12765696388745191374874) (lf 141304224719069)) (node (node (lf 9887652990688889487364) (lf 8264916043329066860560) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916399583387) (lf 1135039055815114836) (lf 103916399583387) (lf 103916399583387)) (lf 7315726437) (lf 3490079)) (node (node (lf 7748434236364146507923) (lf 123155772080156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12027736550504384708614) (lf 8117513229723985657876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104396091621) (lf 3375457)) (node (node (lf 103914654638221) (lf 837764094328520748) (lf 103914654638221) (lf 103914654638221)) (node (lf 15101206735) (lf 7748515307749944885286) (lf 15101206735) (lf 15101206735)) (lf 13724936101522781667380) (lf 13087506460))) (node (node (node (lf 4630585349) (lf 14631067738) (lf 4630585349) (lf 4630585349)) (node (lf 103365704237196) (lf 131953878499386) (lf 103365704237196) (lf 103365704237196)) (lf 68725718605909) (lf 1007735)) (node (node (lf 6346382602072256233604) (lf 113259361976336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 68723839311931) (lf 93467615510536) (lf 68723839311931) (lf 68723839311931)) (lf 6912794663) (lf 3359031)) (node (node (lf 1761431) (lf 981879282806915112) (lf 1761431) (lf 1761431)) (node (lf 14832771275) (lf 1605700) (lf 14832771275) (lf 14832771275)) (lf 16175194319) (lf 3244397)) (node (node (lf 221199) (lf 8265069181109560524844) (lf 221199) (lf 221199)) (node (lf 981902380672499858) (lf 127555966140476) (lf 981902380672499858) (lf 981902380672499858)) (lf 16577896665) (lf 119857706909736))) (node (node (node (lf 11208302727) (lf 119857706909780) (lf 11208302727) (lf 11208302727)) (node (lf 130853629149350) (lf 123151745450048) (lf 130853629149350) (lf 130853629149350)) (lf 1843297) (lf 2105597)) (node (node (lf 1187857) (lf 9298239956233342550032) (lf 1187857) (lf 1187857)) (node (lf 68723570745373) (lf 91269397528596) (lf 68723570745373) (lf 68723570745373)) (lf 1621357445551800360) (lf 3178821)) (node (node (lf 6107144219) (lf 13825065000) (lf 6107144219) (lf 6107144219)) (node (lf 14832672909) (lf 127555295051826) (lf 14832672909) (lf 14832672909)) (lf 132507192107241) (lf 3375485)) (node (node (lf 1319069) (lf 11677466670) (lf 1319069) (lf 1319069)) (node (lf 51133264076821) (lf 120960372670546) (lf 51133264076821) (lf 51133264076821)) (lf 2056315) (lf 13087653934))) (node (node (node (lf 2885787659) (lf 85771570872336) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299797) (lf 131955757547606) (lf 64325524299797) (lf 64325524299797)) (lf 942187) (lf 3244301)) (node (node (lf 936836693155233928) (lf 85766202376220) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 565315) (lf 107762072190996) (lf 565315) (lf 565315)) (lf 16040943787) (lf 3490127)) (node (node (lf 51129237020685) (lf 783720898799976492) (lf 51129237020685) (lf 51129237020685)) (node (lf 131405532717255) (lf 118761349382226) (lf 131405532717255) (lf 131405532717255)) (lf 111830139851395719213236274) (lf 10939924496)) (node (node (lf 95668720124038) (lf 123151745286196) (lf 95668720124038) (lf 95668720124038)) (node (lf 1108004270019068102) (lf 8117540273311982485564) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2072701) (lf 1597494)))) (node (node (node (node (lf 1138823) (lf 10939433024) (lf 1138823) (lf 1138823)) (node (lf 8633913990596238000266) (lf 688182) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 138003542139083) (lf 139104664527069)) (node (node (lf 9731940491) (lf 79170474770448) (lf 9731940491) (lf 9731940491)) (node (lf 138001260109995) (lf 81372987424776) (lf 138001260109995) (lf 138001260109995)) (lf 7315693637) (lf 3457321)) (node (node (lf 10182981059645553156114) (lf 981870486714220572) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1035941177349128326) (lf 1359910) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 139104396091565) (lf 3490145)) (node (node (lf 121506572181645) (lf 11543248940) (lf 121506572181645) (lf 121506572181645)) (node (lf 16175079633) (lf 111062083518506) (lf 16175079633) (lf 16175079633)) (lf 16980549875) (lf 107212853379100))) (node (node (node (lf 9463472261) (lf 16912449571) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674252) (lf 9298167921729048674362) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 53332555767837) (lf 2105591)) (node (node (lf 5301739535) (lf 131951059927056) (lf 5301739535) (lf 5301739535)) (node (lf 33539064438813) (lf 9002893888271801679880) (lf 33539064438813) (lf 33539064438813)) (lf 15638257831) (lf 3391803)) (node (node (lf 1237129) (lf 95661001654312) (lf 1237129) (lf 1237129)) (node (lf 15906463941) (lf 1720402) (lf 15906463941) (lf 15906463941)) (lf 16040911055) (lf 3457393)) (node (node (lf 1319063) (lf 1080958476085788716) (lf 1319063) (lf 1319063)) (node (lf 51133264076883) (lf 115461874925636) (lf 51133264076883) (lf 51133264076883)) (lf 2023641) (lf 94568939175980))) (node (node (node (lf 11208417415) (lf 138551552344148) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 1135030259721961536) (lf 1466419) (lf 1466419)) (lf 12987084341976316379168) (lf 2105569)) (node (node (lf 10035389081661512728584) (lf 774704903452196892) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 139100905906333) (lf 107762072190996) (lf 139100905906333) (lf 139100905906333)) (lf 131957033582820) (lf 3293509)) (node (node (lf 10537361555) (lf 15033172008) (lf 10537361555) (lf 10537361555)) (node (lf 990906280788394124) (lf 120958896275516) (lf 990906280788394124) (lf 990906280788394124)) (lf 132507057856721) (lf 3539325)) (node (node (lf 1843361) (lf 927837186387722286) (lf 1843361) (lf 1843361)) (node (lf 64327672045637) (lf 129757136912476) (lf 64327672045637) (lf 64327672045637)) (lf 8255332443) (lf 5637570595))) (node (node (node (lf 10403029131) (lf 79168327188496) (lf 10403029131) (lf 10403029131)) (node (lf 1387172460931489812) (lf 138553095848026) (lf 1387172460931489812) (lf 1387172460931489812)) (lf 1990885) (lf 3522833)) (node (node (lf 3422724115) (lf 102265050841116) (lf 3422724115) (lf 3422724115)) (node (lf 1614019) (lf 120956211920916) (lf 1614019) (lf 1614019)) (lf 9224444023324234301610) (lf 3162451)) (node (node (lf 85837127663781805736280076) (lf 11543150636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1071971074416656582) (lf 134155183489116) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16443662515) (lf 963859940119330832)) (node (node (lf 57727112241161) (lf 14630469684) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108003719927611542) (lf 7969939303522319876164) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68727329235005) (lf 123156241842230)))) (node (node (node (node (lf 1204363) (lf 123156241842240) (lf 1204363) (lf 1204363)) (node (lf 59927477723179) (lf 12482773050) (lf 59927477723179) (lf 59927477723179)) (lf 1126020867820241098) (lf 9445872513900345131228)) (node (node (lf 95117487743109) (lf 79170474786832) (lf 95117487743109) (lf 95117487743109)) (node (lf 1126003273486450858) (lf 9002677715489687502856) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 15638241477) (lf 3326251)) (node (node (lf 10537312403) (lf 8855446047466539712540) (lf 10537312403) (lf 10537312403)) (node (lf 12175328513094792527882) (lf 114360350015526) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16980484269) (lf 3228003)) (node (node (lf 8117288054694580748428) (lf 1135001672419377196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1080987069898670224) (lf 120958225186866) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7986896951) (lf 1134996726765027356))) (node (node (node (lf 13221601413) (lf 113260637093966) (lf 13221601413) (lf 13221601413)) (node (lf 1360112928808026126) (lf 14630469696) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 16980353243) (lf 2023663)) (node (node (lf 11745239183) (lf 963849490866536464) (lf 11745239183) (lf 11745239183)) (node (lf 35738221977629) (lf 1146892) (lf 35738221977629) (lf 35738221977629)) (lf 16577781927) (lf 3350935)) (node (node (lf 1777813) (lf 4295393320) (lf 1777813) (lf 1777813)) (node (lf 15906463885) (lf 1933420) (lf 15906463885) (lf 15906463885)) (lf 1974385) (lf 3539315)) (node (node (lf 1237135) (lf 8265123224305089069100) (lf 1237135) (lf 1237135)) (node (lf 51132995625029) (lf 134153572876356) (lf 51132995625029) (lf 51132995625029)) (lf 16443580633) (lf 13087637548))) (node (node (node (lf 1122313) (lf 1135024766928781398) (lf 1122313) (lf 1122313)) (node (lf 133603213598867) (lf 123159127523406) (lf 133603213598867) (lf 133603213598867)) (lf 1013430876934635680) (lf 3227907)) (node (node (lf 114908697059465) (lf 783712100559470620) (lf 114908697059465) (lf 114908697059465)) (node (lf 1135011022429847708) (lf 127553281785876) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 7315742763) (lf 3260743)) (node (node (lf 12550627475) (lf 1008919572671741992) (lf 12550627475) (lf 12550627475)) (node (lf 1062970472298741900) (lf 118760409858116) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1085498367919587536) (lf 3506559)) (node (node (lf 417827) (lf 5637586996) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 7305793462074738245692) (lf 1761367) (lf 1761367)) (lf 16980599003) (lf 117658683621428))) (node (node (node (lf 11476885643) (lf 79170474672144) (lf 11476885643) (lf 11476885643)) (node (lf 1531963) (lf 1008919572671791182) (lf 1531963) (lf 1531963)) (lf 1990887) (lf 3326229)) (node (node (lf 10403094675) (lf 10469507100) (lf 10403094675) (lf 10403094675)) (node (lf 1459221260487139394) (lf 7674692292762348781588) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 68727060930605) (lf 3178841)) (node (node (lf 103914386186389) (lf 1008900880973856812) (lf 103914386186389) (lf 103914386186389)) (node (lf 1071970524325265550) (lf 93469628776486) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16846315699) (lf 1134996725959720976)) (node (node (lf 1400875) (lf 113255335444532) (lf 1400875) (lf 1400875)) (node (lf 189122443157588) (lf 8117540277710028996676) (lf 189122443157588) (lf 189122443157588)) (lf 114852675792886373586534460) (lf 12483584058))))) (node (node (node (node (node (lf 155659) (lf 1008908582051905594) (lf 155659) (lf 155659)) (node (lf 96218878664843) (lf 131948912214068) (lf 96218878664843) (lf 96218878664843)) (node (lf 1794139) (lf 9003002015344788996178) (lf 1794139) (lf 1794139)) (lf 139105067180221)) (node (node (lf 15944059559941) (lf 94567664025616) (lf 15944059559941) (lf 15944059559941)) (node (lf 103916399648939) (lf 1008923970718318676) (lf 103916399648939) (lf 103916399648939)) (lf 1990851) (lf 3359007)) (node (node (lf 12013756563) (lf 113260167282716) (lf 12013756563) (lf 12013756563)) (node (lf 125357547602052) (lf 8117450179329202356244) (lf 125357547602052) (lf 125357547602052)) (lf 16175177963) (lf 3490139)) (node (node (lf 88521223348365) (lf 1008900880973873196) (lf 88521223348365) (lf 88521223348365)) (node (lf 62128917192721) (lf 115459861659686) (lf 62128917192721) (lf 62128917192721)) (lf 68727329415221) (lf 837759151358033948))) (node (node (node (lf 1089541) (lf 1335380) (lf 1089541) (lf 1089541)) (node (lf 130304812884139) (lf 113262180548666) (lf 130304812884139) (lf 130304812884139)) (lf 53332555817045) (lf 9445872510601273245884)) (node (node (lf 95118293049477) (lf 1008885487811166224) (lf 95118293049477) (lf 95118293049477)) (node (lf 35738222026805) (lf 114358336749576) (lf 35738222026805) (lf 35738222026805)) (lf 7047274567) (lf 3522863)) (node (node (lf 5838921751) (lf 11543085096) (lf 5838921751) (lf 5838921751)) (node (lf 129207314800843) (lf 108863060230186) (lf 129207314800843) (lf 129207314800843)) (lf 7449731119) (lf 3309929)) (node (node (lf 270363) (lf 131952938975276) (lf 270363) (lf 270363)) (node (lf 120410953375891) (lf 115461338054716) (lf 120410953375891) (lf 120410953375891)) (lf 16577880279) (lf 1335336))) (node (node (node (lf 4765048839) (lf 1135020366734786638) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 1135020364117164096) (lf 131403384971407) (lf 131403384971407)) (lf 139103322218653) (lf 8657969249)) (node (node (lf 13892706439) (lf 8265123208911926280208) (lf 13892706439) (lf 13892706439)) (node (lf 33538661785629) (lf 107761535320076) (lf 33538661785629) (lf 33538661785629)) (lf 62129454227497) (lf 3506497)) (node (node (lf 1269787) (lf 524328) (lf 1269787) (lf 1269787)) (node (lf 14832771213) (lf 114361155321906) (lf 14832771213) (lf 14832771213)) (lf 13577380161132323242064) (lf 3449251)) (node (node (lf 4362346513) (lf 11677368366) (lf 4362346513) (lf 4362346513)) (node (lf 64327135158293) (lf 129756331606096) (lf 64327135158293) (lf 64327135158293)) (lf 2105561) (lf 1008900885470511148))) (node (node (node (lf 9731907719) (lf 1135030264486920288) (lf 9731907719) (lf 9731907719)) (node (lf 33538661834773) (lf 15033172052) (lf 33538661834773) (lf 33538661834773)) (lf 942181) (lf 3293449)) (node (node (lf 7674566190327676371080) (lf 85767544537116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1441222253865304096) (lf 9002758786880050085908) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 15906726091) (lf 3293515)) (node (node (lf 8043618171440365453450) (lf 1080987063388209192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 131405666967751) (lf 134153707094086) (lf 131405666967751) (lf 131405666967751)) (lf 7852679251) (lf 89619861766160)) (node (node (lf 30239724216359) (lf 1135009369000722484) (lf 30239724216359) (lf 30239724216359)) (node (lf 12618104419557713788950) (lf 7748569363040101335100) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16846250171) (lf 102265520603190)))) (node (node (node (node (lf 1204357) (lf 548928) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 5637668918) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12765696388745191309338) (lf 141304224719037)) (node (node (lf 9887652997285959254020) (lf 8855211853688846254096) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 138001394393259) (lf 8855446081551400173658) (lf 138001394393259) (lf 138001394393259)) (lf 7852597349) (lf 3227943)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (node (lf 127008023109831) (lf 9002956945263654748180) (lf 127008023109831) (lf 127008023109831)) (lf 16175177957) (lf 3408225)) (node (node (lf 121506840682637) (lf 8043618180232095678508) (lf 121506840682637) (lf 121506840682637)) (node (lf 16174948559) (lf 9002893904764476096550) (lf 16174948559) (lf 16174948559)) (lf 13724904574675183108148) (lf 85767544397852))) (node (node (node (lf 1409392645) (lf 15033720928) (lf 1409392645) (lf 1409392645)) (node (lf 129754989961386) (lf 138550948364346) (lf 129754989961386) (lf 129754989961386)) (lf 51133398294557) (lf 1007727)) (node (node (lf 1171471) (lf 9664364560) (lf 1171471) (lf 1171471)) (node (lf 33539064504365) (lf 103363220307976) (lf 33539064504365) (lf 33539064504365)) (lf 16040927463) (lf 3424567)) (node (node (lf 14429642899) (lf 1008900880973791272) (lf 14429642899) (lf 14429642899)) (node (lf 15906513099) (lf 1622086) (lf 15906513099) (lf 15906513099)) (lf 16175194287) (lf 3342701)) (node (node (lf 188431) (lf 8855364991469339918380) (lf 188431) (lf 188431)) (node (lf 1089988771729391762) (lf 129754989428796) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023669) (lf 123156241842216))) (node (node (node (lf 13355786375) (lf 123156241842260) (lf 13355786375) (lf 13355786375)) (node (lf 130853629149326) (lf 138546787287104) (lf 130853629149326) (lf 130853629149326)) (lf 53332555800657) (lf 17249050865)) (node (node (lf 44531361882121) (lf 10469310492) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399599773) (lf 1212436) (lf 103916399599773) (lf 103916399599773)) (lf 1621357445551783976) (lf 3195205)) (node (node (lf 6107127827) (lf 688168) (lf 6107127827) (lf 6107127827)) (node (lf 15906414733) (lf 134152364916786) (lf 15906414733) (lf 15906414733)) (lf 132507192107217) (lf 3391869)) (node (node (lf 10805813393) (lf 1135002771931004974) (lf 10805813393) (lf 10805813393)) (node (lf 64327403610181) (lf 134154512400466) (lf 64327403610181) (lf 64327403610181)) (lf 8389615731) (lf 102265520603188))) (node (node (node (lf 5033271307) (lf 702640712344371216) (lf 5033271307) (lf 5033271307)) (node (lf 1387141674136125460) (lf 138552827412566) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 106994141370981130044981282) (lf 3326221)) (node (node (lf 936836693155217544) (lf 85767544553500) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 581699) (lf 114359142055956) (lf 581699) (lf 581699)) (lf 16846250187) (lf 3539279)) (node (node (lf 51131384569877) (lf 8264925065921484406828) (lf 51131384569877) (lf 51131384569877)) (node (lf 113813078204559) (lf 134154512400466) (lf 113813078204559) (lf 113813078204559)) (lf 16577896691) (lf 13087408144)) (node (node (lf 126455515504802) (lf 13825065012) (lf 126455515504802) (lf 126455515504802)) (node (lf 972895731106496662) (lf 9002983988851651575868) (lf 972895731106496662) (lf 972895731106496662)) (lf 68727732084845) (lf 113260637044790)))) (node (node (node (node (lf 1204359) (lf 5637693504) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 15033172022) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 121510733373595) (lf 139104664527037)) (node (node (lf 95118293049483) (lf 1008885487811067920) (lf 95118293049483) (lf 95118293049483)) (node (lf 138001260109979) (lf 81372987424776) (lf 138001260109979) (lf 138001260109979)) (lf 7852564549) (lf 3162411)) (node (node (lf 10182981059645083369476) (lf 1008892084881096732) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1035945575395639430) (lf 97867675353126) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175177901) (lf 3514795)) (node (node (lf 121508719730837) (lf 94563637657644) (lf 121508719730837) (lf 121508719730837)) (node (lf 15101206673) (lf 114360618450986) (lf 15101206673) (lf 15101206673)) (lf 16980549861) (lf 963859940924637212))) (node (node (node (lf 10000343173) (lf 16912769148) (lf 10000343173) (lf 10000343173)) (node (lf 129754989961356) (lf 13825065024) (lf 129754989961356) (lf 129754989961356)) (lf 68725987057693) (lf 2105583)) (node (node (lf 5301985295) (lf 138548129792016) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860077) (lf 9002956938666584981512) (lf 68723570860077) (lf 68723570860077)) (lf 16040911047) (lf 3440955)) (node (node (lf 1777815) (lf 11677319208) (lf 1777815) (lf 1777815)) (node (lf 13624713357) (lf 1769560) (lf 13624713357) (lf 13624713357)) (lf 16040911023) (lf 3482023)) (node (node (lf 1319055) (lf 1135001672419541036) (lf 1319055) (lf 1319055)) (node (lf 48933972369477) (lf 118760409858116) (lf 48933972369477) (lf 48933972369477)) (lf 17248985321) (lf 837764099630121004))) (node (node (node (lf 13355901063) (lf 981902377450422358) (lf 13355901063) (lf 13355901063)) (node (lf 32439284441139) (lf 1135039055815114816) (lf 32439284441139) (lf 32439284441139)) (lf 12987084341976047943712) (lf 17248952545)) (node (node (lf 10035389081661512712200) (lf 8043555121041219354652) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 103916332482716) (lf 108861583835156) (lf 103916332482716) (lf 103916332482716)) (lf 1925227) (lf 3342661)) (node (node (lf 10537361547) (lf 16107044904) (lf 10537361547) (lf 10537361547)) (node (lf 1062963874826322060) (lf 127555966140476) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 141303419347153) (lf 3359103)) (node (node (lf 15100813457) (lf 1135002771931168814) (lf 15100813457) (lf 15100813457)) (node (lf 51132995510293) (lf 134155183489116) (lf 51132995510293) (lf 51132995510293)) (lf 8255135803) (lf 10939433012))) (node (node (node (lf 11476770955) (lf 79169132494864) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258007) (lf 131956428636256) (lf 65424633258007) (lf 65424633258007)) (lf 1876163) (lf 3178773)) (node (node (lf 5570207763) (lf 837755298235498524) (lf 5570207763) (lf 5570207763)) (node (lf 1630403) (lf 127553281785876) (lf 1630403) (lf 1630403)) (lf 1941613) (lf 3277139)) (node (node (lf 85837127663780156267462668) (lf 927836086473228332) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 936862535504150670) (lf 129757942218856) (lf 936862535504150670) (lf 936862535504150670)) (lf 16577880275) (lf 981874338628845584)) (node (node (lf 162730472685576) (lf 15033172020) (lf 162730472685576) (lf 162730472685576)) (node (lf 1777753) (lf 8117513256112264724548) (lf 1777753) (lf 1777753)) (lf 68726792364093) (lf 131952334995510)))) (node (node (node (node (lf 1335435) (lf 138546787123235) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 102260219052090) (lf 59926403964941) (lf 59926403964941)) (lf 1126020867820241050) (lf 9445872513900345131196)) (node (node (lf 9731940485) (lf 837748699823554576) (lf 9731940485) (lf 9731940485)) (node (lf 1126003273486450842) (lf 1114120) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16443613413) (lf 3391789)) (node (node (lf 10537312389) (lf 94561490010152) (lf 10537312389) (lf 10537312389)) (node (lf 12175328519691862294538) (lf 118758396592166) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 9298240007368016167084) (lf 3260771)) (node (node (lf 8117414157133615939732) (lf 113261241024556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728595) (lf 107764756545596) (lf 1728595) (lf 1728595)) (lf 7986667575) (lf 94568939094056))) (node (node (node (lf 13221666949) (lf 963883580894396494) (lf 13221666949) (lf 13221666949)) (node (lf 1360147563759878158) (lf 15033172032) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 14832853149) (lf 140754267586798)) (node (node (lf 13892722831) (lf 981863889644453904) (lf 13892722831) (lf 13892722831)) (node (lf 68723839311925) (lf 107761535320076) (lf 68723839311925) (lf 68723839311925)) (lf 15503777959) (lf 3375425)) (node (node (lf 1319049) (lf 426024) (lf 1319049) (lf 1319049)) (node (lf 14832771269) (lf 1998964) (lf 14832771269) (lf 14832771269)) (lf 62129856946257) (lf 3178869)) (node (node (lf 87971266216078) (lf 9298140892434703007788) (lf 87971266216078) (lf 87971266216078)) (node (lf 64327672045651) (lf 120959567364166) (lf 64327672045651) (lf 64327672045651)) (lf 2007273) (lf 927836092177694764))) (node (node (node (lf 22541129293831) (lf 1080983768276009050) (lf 22541129293831) (lf 22541129293831)) (node (lf 102266595197074) (lf 131955220676686) (lf 102266595197074) (lf 102266595197074)) (lf 1153045214430691488) (lf 3285391)) (node (node (lf 88520417976457) (lf 85765531271196) (lf 88520417976457) (lf 88520417976457)) (node (lf 1135011022429847708) (lf 134150351650836) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 8255266891) (lf 3293511)) (node (node (lf 14698111123) (lf 1080977167783411752) (lf 14698111123) (lf 14698111123)) (node (lf 1695823) (lf 127556503011396) (lf 1695823) (lf 1695823)) (lf 1153054011731837136) (lf 3539327)) (node (node (lf 1368227) (lf 138546787041332) (lf 1368227) (lf 1368227)) (node (lf 48934106587207) (lf 7674728343549600366652) (lf 48934106587207) (lf 48934106587207)) (lf 16980598971) (lf 123156241842228))) (node (node (node (lf 13624369291) (lf 1008885487810969616) (lf 13624369291) (lf 13624369291)) (node (lf 33539064487979) (lf 1080977167783460942) (lf 33539064487979) (lf 33539064487979)) (lf 1892547) (lf 3375389)) (node (node (lf 12013707411) (lf 85767544635420) (lf 12013707411) (lf 12013707411)) (node (lf 1459212463387459588) (lf 7748479269057321205780) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 13429788193594314408036) (lf 3211609)) (node (node (lf 121506572230805) (lf 1080958476085526572) (lf 121506572230805) (lf 121506572230805)) (node (lf 1712209) (lf 97867675353126) (lf 1712209) (lf 1712209)) (lf 16309182643) (lf 89620666974236)) (node (node (lf 32438747504683) (lf 1008919572671742004) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101272279) (lf 9002983993249698086980) (lf 15101272279) (lf 15101272279)) (lf 139105067245805) (lf 927843788759089210))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080966176089964602) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 138546787287092) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133398278219) (lf 9003002018643323879512) (lf 51133398278219) (lf 51133398278219)) (lf 139105067049149)) (node (node (lf 24740957921293) (lf 7600833256674315042832) (lf 24740957921293) (lf 24740957921293)) (node (lf 103916399648923) (lf 1080987063388209236) (lf 103916399648923) (lf 103916399648923)) (lf 1990819) (lf 3408159)) (node (node (lf 14161240211) (lf 10469670940) (lf 14161240211) (lf 14161240211)) (node (lf 1630279) (lf 9002893894868871446548) (lf 1630279) (lf 1630279)) (lf 16980484331) (lf 3539291)) (node (node (lf 103914654638229) (lf 837764092986343468) (lf 103914654638229) (lf 103914654638229)) (node (lf 1513262256791076880) (lf 120957419880486) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 68727329169461) (lf 89620667170844))) (node (node (node (lf 872488965) (lf 1597524) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 12482936890) (lf 130303739125901) (lf 130303739125901)) (lf 68725987057755) (lf 1056891)) (node (node (lf 10537246853) (lf 1080943082922835984) (lf 10537246853) (lf 10537246853)) (node (lf 35738222026797) (lf 118756383326216) (lf 35738222026797) (lf 35738222026797)) (lf 7047274535) (lf 3162419)) (node (node (lf 1237139) (lf 94563637493800) (lf 1237139) (lf 1237139)) (node (lf 8634058124478159274122) (lf 1458226) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194347) (lf 3178861)) (node (node (lf 270351) (lf 138550008840236) (lf 270351) (lf 270351)) (node (lf 133605361344659) (lf 118759872987196) (lf 133605361344659) (lf 133605361344659)) (lf 16577781975) (lf 1597480))) (node (node (node (lf 9597689991) (lf 117658683621460) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 117653516222528) (lf 131403384938639) (lf 131403384938639)) (lf 16980353181) (lf 8657969217)) (node (node (lf 13892968591) (lf 9298140877041540218896) (lf 13892968591) (lf 13892968591)) (node (lf 68723570810925) (lf 120955675049996) (lf 68723570810925) (lf 68723570810925)) (lf 1621357445551800420) (lf 3522881)) (node (node (lf 1946378251) (lf 5637668904) (lf 1946378251) (lf 1946378251)) (node (lf 15906513037) (lf 118759201898546) (lf 15906513037) (lf 15906513037)) (lf 13577380161132323209296) (lf 3187075)) (node (node (lf 6509830161) (lf 95663149187118) (lf 6509830161) (lf 6509830161)) (node (lf 51133264076869) (lf 134154378182736) (lf 51133264076869) (lf 51133264076869)) (lf 1908953) (lf 1135001675037114412))) (node (node (node (lf 9731907717) (lf 1135039058432458864) (lf 9731907717) (lf 9731907717)) (node (lf 64325524299827) (lf 16107044948) (lf 64325524299827) (lf 64325524299827)) (lf 876647) (lf 3326217)) (node (node (lf 936828446616682632) (lf 1008892084880834588) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1441222253865304096) (lf 93468420816916) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 15906726059) (lf 3359055)) (node (node (lf 1286173) (lf 783720896652492844) (lf 1286173) (lf 1286173)) (node (lf 114912858267791) (lf 127557308317776) (lf 114912858267791) (lf 114912858267791)) (lf 7852679219) (lf 89619861782544)) (node (node (lf 56628003282983) (lf 524340) (lf 56628003282983) (lf 56628003282983)) (node (lf 119311441748167) (lf 7969939299124273365052) (lf 119311441748167) (lf 119311441748167)) (lf 16846119099) (lf 10939269174)))) (node (node (node (node (lf 1335429) (lf 1597504) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810658) (lf 138546787123254) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 121510733439179) (lf 141304224653501)) (node (node (lf 86321394720907) (lf 9664102416) (lf 86321394720907) (lf 86321394720907)) (node (lf 138001394393243) (lf 9298240000213807661152) (lf 138001394393243) (lf 138001394393243)) (lf 7047258181) (lf 3375401)) (node (node (lf 46732801187861) (lf 138548935098396) (lf 46732801187861) (lf 46732801187861)) (node (lf 1035945575865442498) (lf 8117540251321749930004) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 132507057823917) (lf 3440993)) (node (node (lf 121508719763613) (lf 8264979109117012951084) (lf 121508719763613) (lf 121508719763613)) (node (lf 14027448465) (lf 9002956955159259398182) (lf 14027448465) (lf 14027448465)) (lf 112434676543674628493180980) (lf 89620667334684))) (node (node (node (lf 4630618117) (lf 15033983072) (lf 4630618117) (lf 4630618117)) (node (lf 129753983303820) (lf 981886979388637242) (lf 129753983303820) (lf 129753983303820)) (lf 68725718605853) (lf 1720445434587955310)) (node (node (lf 1140973575) (lf 119856431841296) (lf 1140973575) (lf 1140973575)) (node (lf 33539064504349) (lf 127552476479496) (lf 33539064504349) (lf 33539064504349)) (lf 16577798375) (lf 3522871)) (node (node (lf 14429642887) (lf 1080958476085461032) (lf 14429642887) (lf 14429642887)) (node (lf 14027415693) (lf 1654858) (lf 14027415693) (lf 14027415693)) (lf 16040943823) (lf 3285391)) (node (node (lf 1288047087359016974) (lf 981879282807242796) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1089990970752647314) (lf 134153036005436) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16577798361) (lf 138549404860456))) (node (node (node (lf 11208351879) (lf 131952334995540) (lf 11208351879) (lf 11208351879)) (node (lf 130853629116558) (lf 1135024762163740736) (lf 130853629116558) (lf 130853629116558)) (lf 12986944727638820388896) (lf 17249050849)) (node (node (lf 10035389073414974177288) (lf 85767544438812) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 139100906021037) (lf 97866467393556) (lf 139100906021037) (lf 139100906021037)) (lf 16175145191) (lf 3227973)) (node (node (lf 6107127819) (lf 14362001448) (lf 6107127819) (lf 6107127819)) (node (lf 15906611341) (lf 107764756545596) (lf 15906611341) (lf 15906611341)) (lf 132507192074449) (lf 3416479)) (node (node (lf 15100813469) (lf 11677630510) (lf 15100813469) (lf 15100813469)) (node (lf 48933972254741) (lf 120960775323736) (lf 48933972254741) (lf 48933972254741)) (lf 8389615707) (lf 10939269172))) (node (node (node (lf 5033517067) (lf 8855139796094808195088) (lf 5033517067) (lf 5033517067)) (node (lf 1387172460931489842) (lf 123159932829786) (lf 1387172460931489842) (lf 1387172460931489842)) (lf 1892581) (lf 3457297)) (node (node (lf 1204243) (lf 1134992876326273052) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 115458653700116) (lf 614467) (lf 614467)) (lf 16846250155) (lf 3211601)) (node (node (lf 51131384569869) (lf 837764092583641132) (lf 51131384569869) (lf 51131384569869)) (node (lf 131405532717199) (lf 127557845188696) (lf 131405532717199) (lf 131405532717199)) (lf 16846332147) (lf 927831143100301328)) (node (node (lf 1035923583015338118) (lf 688180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1108004270019068054) (lf 8707854098070271393852) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 68727329366109) (lf 10939433014)))) (node (node (node (node (lf 1335431) (lf 117658683621440) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 16912449590) (lf 1417261) (lf 1417261)) (lf 138003542139035) (lf 139104664395965)) (node (node (lf 10537246859) (lf 1080943082922737680) (lf 10537246859) (lf 10537246859)) (node (lf 138001260044443) (lf 7231790284410349322248) (lf 138001260044443) (lf 138001260044443)) (lf 15906709733) (lf 3244331)) (node (node (lf 83418980840616371454885892) (lf 1080949679992766492) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8486466157489704943750) (lf 103365233573926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980484325) (lf 3539297)) (node (node (lf 121508719730829) (lf 981879282807078956) (lf 121508719730829) (lf 121508719730829)) (node (lf 16174948497) (lf 120957688315946) (lf 16174948497) (lf 16174948497)) (lf 138554908754148) (lf 981874339434151964))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 688192) (lf 1433647) (lf 1433647)) (lf 68725718556701) (lf 2056439)) (node (node (lf 9731956875) (lf 927820693713305616) (lf 9731956875) (lf 9731956875)) (node (lf 68723570860061) (lf 81373255860236) (lf 68723570860061) (lf 68723570860061)) (lf 16040911015) (lf 3506491)) (node (node (lf 1319061) (lf 95663149137960) (lf 1319061) (lf 1319061)) (node (lf 15906611403) (lf 1802332) (lf 15906611403) (lf 15906611403)) (lf 16040714415) (lf 3506545)) (node (node (lf 1269911) (lf 8265105209906579554348) (lf 1269911) (lf 1269911)) (node (lf 64327403610195) (lf 120959433146436) (lf 64327403610195) (lf 64327403610195)) (lf 17248985305) (lf 94568939257900))) (node (node (node (lf 13356032135) (lf 1080981569252753494) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 13825114190) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 123709890961617) (lf 3187075)) (node (node (lf 79724190736521) (lf 8264916049926136627228) (lf 79724190736521) (lf 79724190736521)) (node (lf 138551150198956) (lf 114359142055956) (lf 138551150198956) (lf 138551150198956)) (lf 8255283307) (lf 3162439)) (node (node (lf 12550643867) (lf 16912449576) (lf 12550643867) (lf 12550643867)) (node (lf 1062970472298791052) (lf 134153036005436) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 9445818464107210014928) (lf 3383707)) (node (node (lf 319523) (lf 4295409716) (lf 319523) (lf 319523)) (node (lf 64327672045589) (lf 129757942218856) (lf 64327672045589) (lf 64327672045589)) (lf 16980599027) (lf 5637693492))) (node (node (node (lf 11476787339) (lf 9664004112) (lf 11476787339) (lf 11476787339)) (node (lf 1396180759362289686) (lf 138553498501216) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 1876131) (lf 3277077)) (node (node (lf 5570453523) (lf 8264979100320919928860) (lf 5570453523) (lf 5570453523)) (node (lf 1663171) (lf 134150351650836) (lf 1663171) (lf 1663171)) (lf 62129722712109) (lf 3408215)) (node (node (lf 85837127663781805736230924) (lf 94563637559340) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1071971074416656526) (lf 134155988795496) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16577880243) (lf 1008895936393117712)) (node (node (lf 1333122667058085896) (lf 16107044916) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 53332287348821) (lf 8560235113882099269700) (lf 53332287348821) (lf 53332287348821)) (lf 114852675792889672658288700) (lf 138549404860470)))) (node (node (node (node (lf 1335443) (lf 138549404860480) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 981886979388473402) (lf 59927477723149) (lf 59927477723149)) (lf 1126020867820175514) (lf 9445872513900345000124)) (node (node (lf 95118293082253) (lf 102264245534736) (lf 95118293082253) (lf 95118293082253)) (node (lf 1126003273486385306) (lf 97865662087176) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 15906676933) (lf 3359023)) (node (node (lf 85771907383428) (lf 94561624227880) (lf 85771907383428) (lf 85771907383428)) (node (lf 14698537163) (lf 129753513033766) (lf 14698537163) (lf 14698537163)) (lf 1957999) (lf 3309923)) (node (node (lf 8117414157133615939724) (lf 11543412780) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 50033618231379) (lf 108864268189756) (lf 50033618231379) (lf 50033618231379)) (lf 2023667) (lf 10939187240))) (node (node (node (lf 882786900221427845) (lf 981897979403911246) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1360147563759845390) (lf 16107044928) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 139103053766813) (lf 8658067569)) (node (node (lf 11745222795) (lf 1008885487811330064) (lf 11745222795) (lf 11745222795)) (node (lf 35738221912093) (lf 108861046964236) (lf 35738221912093) (lf 35738221912093)) (lf 9076870068535266164902) (lf 3408193)) (node (node (lf 1777825) (lf 119852807651368) (lf 1777825) (lf 1777825)) (node (lf 15906513093) (lf 103366038880306) (lf 15906513093) (lf 15906513093)) (lf 62129722695761) (lf 3277173)) (node (node (lf 2214830097) (lf 8855446056262632734764) (lf 2214830097) (lf 2214830097)) (node (lf 51132995624981) (lf 120959835799626) (lf 51132995624981) (lf 51132995624981)) (lf 2007257) (lf 94568939421740))) (node (node (node (lf 22541129293829) (lf 1135026963804553306) (lf 22541129293829) (lf 22541129293829)) (node (lf 133053390676130) (lf 138552290541646) (lf 133053390676130) (lf 133053390676130)) (lf 1153045214430625952) (lf 3293443)) (node (node (lf 114908697043081) (lf 837755296490618908) (lf 114908697043081) (lf 114908697043081)) (node (lf 138551150084252) (lf 91269397528596) (lf 138551150084252) (lf 138551150084252)) (lf 7181262891) (lf 3162443)) (node (node (lf 12550627467) (lf 123151745450024) (lf 12550627467) (lf 12550627467)) (node (lf 44535523139655) (lf 129755526299716) (lf 44535523139655) (lf 44535523139655)) (lf 1153054011731804368) (lf 117658683621443)) (node (node (lf 1400995) (lf 12482723892) (lf 1400995) (lf 1400995)) (node (lf 65426780905495) (lf 7748515319844572790844) (lf 65426780905495) (lf 65426780905495)) (lf 16846315739) (lf 123158389325876))) (node (node (node (lf 13624500363) (lf 1080943082922639376) (lf 13624500363) (lf 13624500363)) (node (lf 32439015923739) (lf 8265123242996786741326) (lf 32439015923739) (lf 32439015923739)) (lf 1892515) (lf 3391773)) (node (node (lf 14161191059) (lf 981870486714056732) (lf 14161191059) (lf 14161191059)) (node (lf 1459221259480481796) (lf 7969840197942238478356) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13429734148749317144620) (lf 3277145)) (node (node (lf 103914386186381) (lf 1135001672419278892) (lf 103914386186381) (lf 103914386186381)) (node (lf 62128917192783) (lf 103365233573926) (lf 62128917192783) (lf 62128917192783)) (lf 9224480056519836713138) (lf 774708756574732316)) (node (node (lf 90068884478223274941366282) (lf 1080977167783411764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101272279) (lf 9003002007648207601732) (lf 15101272279) (lf 15101272279)) (lf 139105067245789) (lf 102265520816186))))))
set_option maxRecDepth 524288 in
private def p21630 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c38146b38e9e1aca34ec74f0d391c763ab871c8e031d5c38046e78eae1b9a358c7570d611aae3ab86aa8e5f1cbc39f46ff8e5e1bfa378c7430de11b8e3a186e28cd71d0c33546fd8e921bf2377c7490ddd1c663a387188de71d1c379462f8eba18ba390c7590c5d1c7e3ad862e8e3b1d54317456b8e7615aa236c71d08d91c6e38d846c8e331c64236468b8e4211b2344c71f08d906be34581ae8cbf1a240d740078cbe001a32dc65b000d0c76177831c87470bc41d14c09879e3022668c1c919a10c161798304995b07746564caf83be32ba5b5c2f916d519d60e3867498c319246304c4785d6311a62ac2ed18a9308624d8c2e887f10fc610420d83be0832108c1df0421083e0ef820e864f0bdc1934a1f83c2287a1d4c2f9075107c60ee81f083db07740f6421383be084a12ec1e104b909860f0826087630be41d843ab85f20eaa0f5c1dd03d50c5617a831484bf078412f426383c2098a10ac1df04290c5e17a831686270bd4189430f85ea0c3a188c2f506210ebe17c83ae982f14ac60b4c9783be325a0d1c1e1034530de0ee8c3699cf14b42af4ce581d6013c0f74ce383d607c425b824c99c32cf42f78b368d0f1a1c0d74cdf80620c0239ec67b06011a463a286908d5b1d1435642578e7a095a66ec52d0ab1336e0e880ea99b3055c0cc468d8d1a1d02572c0f3171d2b865708ae499af19e43a04cd5809e334c0f742478c7a091c0de4cd3818602fc011430185d60c02668c64908a12e2e5798ba902d22b1a581cb03076e0f441e68b0096072e2c1e283c116052e2e58483d917e52b8e2ed843f0c3d0eb617c83ac95c32b8457183d917152b861e283c115c1333e15f84331961333605d8c3a999705240b84cc9878a2fd25fbc3d9078a2fda663c161198b02dc0de4cc383861c5c0b886838d921a0a658c1c9196133060a885d5197f0e7c2054cbd8bba0a6a182c037060932ee2948527091132e65838bfd07722fe265bcb1117fe0f0c6024cb58c6618dc30d4b8f85d600c408a867b06010eb62be83ac812b055404a8198971b1934289861c95cb2b945c783c3171932ce5dd8af707862f321d6c109075932c6324845118c60b9a204c14b073e1022657c2f709e2122234dc6bb0d352dae07f83ae96b732ac6564b5996b20eec1d98b5a96b32dac1e38b58995b012c0f84cab897612dc31e4ca984060a6a12bc1db04ad087e10f8aba994f0be407f83ac994b177414e4c5b8c9a316a651c2f907591c9625280430992018c332c7250e121992650c2f509620c4a64fc1dd096607b236fc0b10a4619141c28c690a8e1a7e36f869e993b02c411f4c9b8bba0a7a64cc157033d325e278807f0425325624784c89927092c648c5350a621222647c3dd07f10bf617582fc991b07640358200991718fc2fb4c3182560fba60cc56f0ae60a8234bc2ef09be30c434b46d3836206dc0a1469783b201bc100430389260c0a346c7090da519e638486788d0b0784094810103e211ec130467b8daa19be35d867a8b3712f460c41e9821e05c2091c385038e191429180b104f61c2c38887570e6a1a1434f87550cde1ccc644823f01a2034c2a2854703f6129c020806b004e136c24582010d321a5c38487430cbe1c6c346800708da07a4091859b035e18bc0a285cb053d322629180b10479321e05d80e885cb190c17246758c8a0e1422940ed81da19d2642cc710c9618f2641c5b10b8618f2353c06f03fd03b63a386a681cf03b40da80e69903074463fc0bd01c931f65af849116c131ee01582ff00c2198e33186cc98f300ac17f4c778d7a31d63ab869e98e71c3433fc74f0cfd31c62ec85d7091131be05d80ea83df07740f74c1983ba3062636c1ab01a131ae291854698d3148c0f2823e9867031c6194c6783923184632c45318c71b14389c7150e2531860e482e898bf17540a8828098bb179462dc5270c7931662f3863c834715f40848260834306840d881a28cef11b433b850098af09a41ec80f3022d315625580450615198e3a4866298a714b42ae4c518c9a186a393c027019a022a33bc7270e8e1c6232ec6d10cba19dc0884c4f851606f2626c2ff0a02312e367872b8e861caa624c18b01ba02aa623c49500620f641814c458aa2152c31e4c438e5e19da620c5a90b6a18f261fc38d187b14ac2ae4c3b8a5a093a61cc075015517062d785c10c7930de259805303e130d609b8561826206f22adc55b0c6a158207cc0fb01f206f239ec6a70e8e1cf2619c53706ed189629b837a8c47188c31886249827078460946dd8e121b7236fc7570e611b5e3a386de8caf195c36b46958e8e1a5236cc6d90dc11c8e09581bc8deb197437a46598cb21c8a234c4c908d2162236cc6590db130c618d86610d311b9636f87470e4d198633086e4985f0bcc1824c2d81fe047a615c0d518531c44613c7350cdd3096096812f0045308e0948127004530862ed8c1f82b2107260ec0b101a5306e2ae84970abd306602b81f0982f0e3418f8376943f03f4130499795762cec10e8b22931b265c15c82a5131a263c212898a932f305c50f82ad132e10944cc4a1f9442109450f4c17932a30561568a1c982703f42b98260982306d40dc819e981f2eb429f8baa981b013c02981bc981700e408f4c09876a0f1c5854ab79812302c0138ab698172a4c604c029005a2a4210dc21b1645) (ReplayFast.packedGroup 6 0x165a46fc8e111be0aac474430b894a010c1854e0f894a32521f3c3e71c1b12c418a4e0b8ad203dc1d04e0982ce0b62703c03d185d381625083049c07159c2c64e0189360c126ffc57116d537f602581ea9bf7148c2a24df987223122172c2bd05c936c62e8871c9a6f06d40dc8db094bb29744f382ab13bd297615882bd1435296e32388b3838a34da455c8b31156296c1c188b091570e141bf88aa916722cc52e838114e937de0ef81dd049535a62bd8d688bf317442fc4df5837e05ca1ccc65503aa0e6422f4df383aa0e6432a846086c302d41b04df18256050a6f7c6330c7615626f6c07900e20d526f5c0410056018c6f4c66305f9379e0b185e70839379605b80b90045378e3298dda82a705540a98d7380ce35ca6f0c1d31a33193c68c4d099a120ba26efc1490ba20a026eec4410c9e146c16786209bb7073c22e4d7b838e0e046bd4dd98b3a049413c46b58d5a1ad266ac2b719a9375e1bf890c91b323544de842911b12356213843511a9040e0838103037937560cf8c9902aa084a6e9c157037937460ab829e9b9f02840734dcd8a6e031c1bc468d892a0bfc34685889b3f04946cf4d0583fa0a9c2ea81511a0a0a0c6e5c6b30d7d363e6c782fe9b93139c1084d7185a235c26e3c1c91a09358e1698d629b8b055c6524dc3838a32243238c750d7a0ba26e0c14b085a07a2694c5d51a5131b60df86710d0231b26dfcc9d1852034232fc65f01a136f601980aa9b6b36d40ae825c9b4314dc6d04db5834636d412f4dbb89de084a6dcc1a9050536de2e785f89b6b15ec20e4c8b8862322a374c6e90e2136ce05482cd193136c605481989b5f095462f4dad84aa0a026d5c0fd04b9322e6458cb90ce936a609583f09b4f1abc3174d1d8c8234726d2ccd3049d368e12a8b989b43031c1274d2983fa322469482829b3f167413b471f824a167438f4d9d82ba06f26cdc75302e534a635986a099ab05242e88d2902e51d6627d83850c8219d466a87110c5a1d626ccc0390155365e0dc841e9b2b12f402b83149b27080c676c0c719d9364604586998cda1b52003c0070d31363e2648d8d8cb21b326c5ccb908a136260dc80ea9b0f0afc6be4d138bb6344a6c2c67f02e531960e48c649b0702dc0744d2b842208342788d2a9b031c0c3864d7f9a1231826bec2e702e61a043624d7b816603426bcc6391a6535660a48d5898d3148c634869f0a8935de0a98155004535d60ad81bc9ab30adc6ac4d7380ca008a32fcc270cbd35c60ab8c9a9acb148c05886ed0dce19cc35287311ac935be29180b10e161c4463a8c270e6635966448d6501a135b631986370c411cb6336872c9ad7169431e43618a4a0d826b4c5770c79359e292823c9ac702a46b14d65843a15126b1c51b04693586362871308a9357e2778214989b02c42918c4c9abb0b0c1724d5b8162034264ec4350c82114a635c7110e66309c3858c750162148c6358c9d03e6034a6a2c2c31a8935662e882829aaf1284617469b8caa1a6a6aac6431aa70b9c2fc8d518e761afa6a7c11d0236008a6a6c1fd050519a604684c90cb219a26a5c1591a2533563228cd50ce91ca632c87288a6309241278531042535260e9845c9a8f140403186670e5935160e084351a75350e2f384209a07070c1c280870cea340c38881ab184e03426a0c09b0122008a69fc5150ab534f60e880e29a770e146324cff8a4233fa69cc00d04c134de1738d0901a134d62f0815b04b60a82698c5231a6134ce101824c9a633434697ccf70a8934b6380867c9a57058c20f4d298bf21d4e34187529a4f08541174d25836a06ec0a14d2383a203a2690c04b03dd347e29580bd187e03a419d83769a3b33542294c6d98da05ca68dc4b303dd3466220845e8d37073c34d4d1782b2107a68ac52106c110362e7840c9a270c7c20f4d038386340a688c31f0c53058c2f3841e8a9318ec1f845438a9218a42a14d0f8386114a686c1c11a17191c1734d098ce21b12683c0bb0499341632482e69a0719d463981729a0302ec6774c658c9231941734cff81660d8260bc0bd182d33f6399854699f71a342c84cf981460d6a67bc6c70e7133d6024806899e7052c2e78cbe99e3114c39bc7130e6d33be296824c99db14dc1264ceb8a4a08fa674cb031965338e2e7840a99ab17e465cc73b0e1931ee33a8c799852034a62dc1f31671315e050819a8d37110c22f468b8d361a2a024c047009206f2615c385185619d238fc1af0e3d313606885450ce61ce2624c52b06f13076295855696b702cc069475d9656125459e475b87822baa3acc7330a891d5e296824a8eab1ae438b474f821215f4131474d8012005408f474985d63132234c48d08d11d1e0ee8ce28e8b07745ad474385d631ea39fc1dd19a91cd65818cb88e2b176462d469780de1a5a181c2eb06051c261758c788d4f137c353470580663122364c03118ad08060ec820083ff07640ff431b838a3072185c2ed06150966177831a83b7076c12c42ff85d60bfa17dc2eb05f50e8617883a086130bb418446c78d921b1a35cc6c90d711abe36486ae8d4b1b2435246738d9219ca0d7c715035d1a0638a86808dd71c5437546bb8e2a1c12338c7150ce119b635d866c8ccf1aec33340078e12001a399c7350e651ba639a86e88d271cd434946a98e8a1aa237cc7450df11cee3a7874c8e07)) (q (ReplayFast.packedGroup 6 0x11c429c48db91b60b0c4e4407380e601c40de4f0b807602aa504c243048a2822627cf0b1daa313a78bc0090016032278ac105050e0972789c05106253c4627582109d8f3ad47634f0f80f606f2769c6350c760ffc6d4845d096a3b4a6c4c487075d06c60d88d889e1b008400f8d3519753bd60d98ef49e1713ac10745318026030c2984f098c7218d430e834f0c3d37ce15d8dc08f77100c6f947b98f761ee42444f0783ca3762782c4ad09a53c0e00b83129dbf0e4c2304ed39da63b7a780c1c7070211526d3c4311b4d3bfe23d84810a713bf6362868103d13bee74883f29df306cc1f74ef7837603aa77ac1bb01d13bce15d89928ea710dc3a94ef19d72066a777c149055e07a2776c1cd017a02841c780e89b9f0df46e74cf389d639da390ccf30b9e1c0c390452f8a6614ba097c3ef07d604bc1894eeb85f20bd41f54ee983c20be42be84889dcf268c1bf899c9dcb18d431d812b080217242b883ee968f09a45a345d58baa05442054ee383be07744c84ee1984a0fc276fceb5061e0c4c6f880151d1e05f408f4edd82b2066a76dc0c903793b660e188689daf10ec20f412d87e204b41f54ed580ee08423a9c5f70ea605c2343c6b30d0d362e6c585f89b4f0af46584d218ba2369a672cd2119c9196e32d808c99870a141074b698036005406443e5824a0f925a5ccc308a5221e1c2837f110d2d1656d8b4b16ed2b5e5b48ad704d22d122fdc73b0bf52d2e1348b4a9b4f16746d38dd8825b04b41d74ed380120c4a768c41f083605746514b658c8a1152504cec5037927fe08281bc912f058c0ad83ae834b041472c41778296366c6db417582ea06940bb487f93fe225c1c08a0890f321fc43c8b4386fe21f256acb6515aa09a45a14ec980e63b22767c43b0c353b360b182a09d97014c0f84a9395262aa2762c1b91d8a092272cc28704c52c560048e5895972b2c1348b149d9305fc0554ec7828204cc1f84d61839235826d4c3ff1b513b16145807b0a613b0e14582129d8306ec0714ebf8176336a6b0c6491ac2371a75ec01b01553aee05082de8763040c1d849ad809a32824cdc3811359264605d8248930f261c15e82a51321261e4c382b113353ae60d881b901c53ade0e681989d6b01341894eb3839a038a73cce7903e11d2624987489b0310946c04e73892239ca758c02f05fd34c63238d309a3f0e5c68f4eaf879a3a7a74ac4ad1d29337e2478cde84af09a412b4ead805e0c026adc1c51ab534ee0e38d3a99e710b46794409885a10220ffc21d03fd377e15b8dde9bbb17746ee4eab8382357264ec1c31939344e21d8d129a9710f46a546a783b21a9a6fcc0bd1bf13aa60d881b901d13a9e7538ea910120aa43cd4ea985560b0c3c24ea78ff2207c15b87869d4b07840ef8ea385ae0b7c0ab82a09d43123c38441ff80d6136c0ff4e9f892a0c0274ec53104193a6e0ca811e81f303e408f4e4d895a12bc31e4a5984063932457ca6f115e0e0452c4e99839e116a74bc1b70366066a274c4e9064d3a56270849709113a4e21e83ae9d2312d41894e8f8c7604bc1f88e8d80a206f2745ccab181a07c2744cd6904c53a1e05e81bc91cf0a9415488e68a5f14bc2444d87838619246c34c678c92319a742c0b3070614841b14e8380ea084a740c6350c72186a6cec64b0b91331e0e88cc71b3a35ca6c0c3f7198236042274e7f8e2e1b1c6304e1d87ba382a53ec57304c125664ac895f06fe2582460ca7d150e0e04460425781e6159c12b8e1c9cfb00547244089819a022273dc0fd023d39e600a82609cef01d41084c2b838e30aa714c1d9091638a273ac2610541363629f844d14e932566c68c949ce717bc2c44e718036047a737c35f00891a6634c808c895712ac3664e6d89ce084a735c1c90c920ba46318cd09cd300346174e67807a399624f8c2e898f139c28e44ab8cb2131a022c04509560c22731c447033939860068e5f88e630ba72ec07f09e20c9a72dc57304c5396600980aa9caf0a1416b4e55850a0b5208ac1150b1f335c2c74d67816a359a542c5110735291e5238c6515091bf637e86cc9ca70e5c2af47378c8e14840e2838319fa0ba2335c645070a19d439b85468cb719ac32d4e518c8e0b8a67eccfd0d850b960e486490b9e109c15e82e51c9f35442fb4ddb809a0c422fdc6410bf5111632784451bb539362f38163053d354e32185cf1aa538e626c8dd7892638e234dc3930d35076e6eb890481db03cc2b38269022a03b40ed4a9f896607c2549ca9f04d22a4a725c28504b9392623d81f084b30d7412c4e47827e04d40de425980da136412c44a5894a13226bec1c11af9391630b82d88c27184c721c49d0b2d390626d85009c7f0aac4b848e1893a238271ec4f5045938ee26d84fe9c730c0462584fe9c6f006c12e46d98db2096271ac4810429198e33183009c6708d411584e704291b7636e86888b1b1b442b3872f0b192b961ec8ae49c6315c465346678086199c17f4e2f8c2a165a716c075042938ae278807f0429199e36a866700c538a626d87189c4f137c12c4e1d891a09a470e4e2587421b6e37a86da9c3b159c70e4e23897a015c0f74e21809a0c5270fc06f09be0c7270ec3d10b19386e01e8c209c330e440754e17822a335c2c64e158ae6097a4f2c2a913c9384e035808c9c2300f46ab48e98326302a470c5710c26) (q (ReplayFast.packedGroup 6 0x165a357c6af0e7108ee15a85d103fa08ec0d581ad05061ad413c420d841a1a8603b8f0e84770ad40fe85d104761a8c35086ad0d6636e413c4d6f8c8a3ee41c28d6ea00710441d44faf86a63ebc1ad4d89820e36246bb5001832a08d255ac48f156909460ef82509d33110c74c4fff9aee06627feccbb0ab13fee016816901193646328855c82df05bc55c816d15851d0e06687428e1336443844ff987ba0c2a1d1c56507453fde0ae810a9feb3ee463182e89fe710ac6604d2d885a37046968cc08e07168c1f546f78e061bda29ac5350c793fc665d855e861f12c41874fe582c23f927f7c12b1fdb072c0a14feb8396066a6cdcd9b0bed07560ea845a9aa3354417343259fbe1224192841e8adf15bc2b88c1e9fd3127424c85569fcf15c46184fe582ba008a7f1c5a3025d3be669785a31df13f86327844108b13c8e3298f229b2f0dcc1ba86391b2d350e0b18d429fbf177c2f184889fbb14ac1bb4fdb86fa3df22d2c0bd06f112be25785a509111bbe01d8c2e8dc31bbc3704fd98ca2168c2e446fb8de61bea7ebc03700d10c7626c831c9fab100421049fd8c8a114a345c385070627f20ecc1d90d153f4e2c985950a5d12f602b84bc9fa3074c22d4fcf89a2133c2444fcd981a07ba25ec4bd062536ee2d383f096830a346dd4ad395a609a45a04c3b8a5a30ec7e4cfc904953f2e6b4825e817f004c05f81f1187515d62bc85750c790fce2d2863d0af20fca7e4c0bf04253f1e65084b11e26015c61d46f18de21b3a2b6c56f0ada18f27e2c5dd05413f0e0e282c105cd314e3288c529f830a7408585e70bc20ea2675c0b519d53efe2d0859f09113ef629083830a8934260e28d0901a53ee63228fb89f77192c30d4fb9838e0e1422a4fb78b263672210c5a307e10e9e1d384209f6b00ec6104fb388f212041d7801506253ec65e88bd5078e2eea7d7c4e5064d3eb61878f211f5712e431e4f9b94ba3e6a7d4c6d303353e9e1ab8e6506a53e966ca824f0a6e3c820aac11d0236334c0de81551a9d3e8e6fb802319a6012c127425183ba09427d0c00f002e01a27cfc2b1057a28727cec1c505cd3e6e52082a51459316e4bf8372982b2ec45e183d515d92fde5fb8c1512ee0a944c54c1585720a9c4f04bf7932a30544f449839306316c5fb4f0388fe3c0a7cccf9712e6264c15e89a69f2f3e5c4f382c113f13e5e15c82c71481073e22181cf1f2b100c329845c9f2711ec7894f919ed62edc5ea83d915e53e3e1ea8bb29f1b11bc23c851c9c7f01a4023804d06f1261e1c18a5a92ff0c54028837692df261c4b78e3f12fd3e2e02680689f132edc5e583c315e53e1e271851c9f0b18e431885589f0702a40d04c0f981e2e8a7c0c6390c6215727bfc4d1099e31c27bec1d3080634be32984608233191c69782e2822719442af4001823200040894f7b8962134a7bcc4e3190505be0b5816f15d13dc617a8f709eef19143208a5491ff10cc21288fe9eeb308c6634f7389263ac2682c1c91a093d5627a8f549d5f00ac7574dc585a237127acc54b1eb13dc625a848889fb13f462582fa9e4f3c9c11944ad895a126c269498397ee0f341e78af692d7260c0f2896a9edf037c11a4f6d8d221b02659c04d1d212c0e09981bc8e6b1cd458183cf076a2c32525ca4b11fa10a45244b7580962a6258bc49500620f645ba475b962e1d6c6594f6b9ed62bdc1e98aea9ed70f5c1ea8bba9ed3153c0734f67838233da353c0bb01c512de25b81ec8d17137c34586a699e31914678854499ef33dc1744ee79dce26927b2c99318ce268a7b1c94518ce254a7b0cec102853d7e67b8d0a9ebb248c6b0892c99ef33dc7a44e2780de389a67dc3b907963012585c3d107920edc58548d3932a234c154898a96eb33ec17f4b1983be08b255ac49516ed2ace020804316312ac607a83c3171d2a6e249848f16e92a6625b81ee952f2ac454b8a9907822a6a558cab107b20f0c55a4ab195660f145584c5b97a20f645784bf797762ed41e88aea96ab2a7462d8b12962f32cc1e283d917652b865508b5503e62c5a56dcae103e62ddc5fb8ada9eb7299c52b837f14c93d662568f57892e134a58dcef7036203ac7438f12954b2c6c5524b67929a254c21988cc96372d9c0f98b1a821315f40844c81871e32027aac49318f93d4e10d8b289ea33d4447d89930566286a10dc21b167533f63238cfd1a193d467a882bf055226227a8c8d1054e23ca7a7c10307553d3631d84b5025e3c827a5cb0b07822c1251aca3d146a28fa174c64705d13d2632385448eb71d6c5774a3586fe28d27a3ccf71a1503960d981bb01c93d162e7814b085e102a3aacc9d0eaa35621b2c1d30c6a18ec1ff83649e870df42ad4081836e06ec0408c229e8313ac10a8f2d00ee06f279fc38114693cf628a8f189e77077c1154f39855e0ac44814f37884e23fa79ac1c908a9042608483ae9e67073c2304da983a611821b2cda906ca1182798c39706a9362e1578a1a93ff10d46c54101820227fa797c20901013cb603d8f26862f12d418b4f2b817a0dd2794c9f913ea109c4f94f2789d60852792c4290866298a791c1d508c13c8625a830e9d8306cc760453988de14e278fc90308522942770ceeb1dc13c7615282bb057a23e277bc1b31ded3c6e1178235059a085278cc1df045d272605180e6846308c414e82148a73) (ReplayFast.packedGroup 6 0x11cc243859f0aea15b46b4857f18e23f7c6a790150216178401187cb071a0c6c2af83310b8e1f4667489ef0d6b298c5138a6914c21ad450947cb836a06e40cd819d014a0b5a271cc6713cd11f63218e4f05c50c86008847d0a5619441c6855f0b8e16f426784d106360c847e7800f185e15742888337104a1f4441a85871f6111f6192852b0ca202f40dd81b50b4640542008fd50c7a0db41b3847d001e11dc7d08df116d630bc62c84110bb60d4c0c88b2914ba20d223ec01103763f541b390150a56100419280bd018a03040da81b91a9e37c471f800d0066372a192c52b0ca206ec3e585a3202a3f542ba8367064a11f400f83ae88fb0044328852b0c7a157c7e784e30ab90c9600881bb0f963f541b3830d0a56194480a85750b4618f420081b908fa10442f183251f9e3fa47ec47cb871a1f2a2f2c0110bc217947e747cb8a561944809852b0ca2157c008852b0ca206e464184cf09a20c6c19087cb0bc23f3c65781e105320b7c28a855c8f9714ac16c87cb0ab91fae1e683b717e90ece1e483c707662fe23e5c5150f4d05be0b78b8a8f4f3d44594476d8a56044a351c1c3038206fc452447d863e1a8c23e473583c2077c2f382a08d47007c00780bd037606d42008fd51f16047c6f8447d88fe0c6e29580c5071a0bde18a83728033006415e82bb1231006650382c311c9004600c8af900210066407801905ee2192008c01116690bde17b873485eb0e1462640b58ca2337200cc83106361e9c00c847d03e2203c17a87eb0eda37e466688230f9602d429281e5047e1a8c63a86ad0d7a37646308829208a20ba18dc85b101e00440658b3506362be6201882e90b7216c3d3486580221e2a42dc01908fa07c4008805b166a171c5aa478b8c921e2a429c22316812126474822a907314541164827868a06623efc4331ddd0c6e3b681c500221cd432484550fbe1c444118c2720860c6c3e547df81660e0463c8f008c3f18e430f47d987ca1bdc7f943e5873e0f922a2c3850a891e6632082c119a232e46db4793839606623c5ce7f1e691cd63b68381070a208c68a88308df7071c6b7467d838e31e22b4c6411f86318c78042f9856e332a008c3f50cfa0be41fa8011209220ba17cc2f9105112161dc8bf4834f14840d343a187662c0217bc2f505ee0df41bf8f2b104503de64783dd01ee15a437d83a088eb0fec37e82fc85f30fdc41342f38c8e151a008d04d002220a2010cbe9076a2f8a008c0110e6a0bcc242847505f21e4c3c5802117b6209c1e683b50b2e2fa23c9c79907ee111c3c94799888e1e623c5c86507ee214a010c80f057a1f7c1fb802085e7110c3c54021901e0af43ec4011a09a1cd482888391092059c008885b101d004601082f30022413c57e811f15f1216e161844110b520e68289053101e0b0c2208838a0a71cd40b38bdb104e2bf6010801105f22bf2828c167209a1cd4010801105f220a48288bdb104e2bf682783b5023e2bf2828d051101e0aec3ec505187ee203c15d87dea09f0bcc17c83b9079e2f7a5edc2f305ea0be45ef83dd17b541361fa867c8e6b1cd4413504b8cfe1afc1704eeb8c860b8a74dc5cf0c8617da6bec0871af91cd601082f300220be47758e9b0e693bae24284751dd527960ab829891bf237c4f2412382460e1463550498ca63522775c6170b2d366e2038e1e8e6b0fd439a4d15871a0bd417b904099ab028c1154753815208d233ec5a31dd5160e1c98f7c8953043c2c3875283b30adc0a485d10c7e14841c180b3086e05cc66a8d9b0cfa13e435886e70e3a160c6ac8d151d0a12a40ec4f9583a611047ca504783a63e52822c5a307fa3baa2fcc2b70bf1410e29b82f505ee031c1bd4bfb98022fec1e08c06a08314ac1b94625818e189281fc46f08f6133c7fe503d8af20ea281dc59b1b4140e621e819a9e3b072c6e948df8586237a4f2c8df1e3a279276ec1cb1db93a4e47d8a410eaa286a6e5ce9303352d366e58eaa95bb0034005818302c92b3e5a68add04ce2b3a5a6c26504d62d3281bc2d9046940d62ba83aea06738ac1ac5031859a3362817c14116693cbe0af8f2ea05b0dfc4a54391817a0e440744f7580ce3dd268ec435038634726edc38f1bb540ae277828d042935762958cb295a72b4c5b045fb886a357416185fb0d7d40a627084e30c793b6e0398edaa04f1274683c5710b2d21f6658887c937f103c224499b89c2139c683488d911a266c4df495d92ba0e044b2502588b611640da86350499369e1fb8da696bf15c41d74a9b95362d7c2458b5ca047164c2ca8488a043168c1f7501f8ca23fc25e0c4e7178140761128dc8a01b1204806501b8c6618ec2af4bc19cda083c03b824e862f14ac18b4bb1978e2f041e68bb0a03302ec1275017817a14ac1c88376a02b04ac2d1840107dd404e288855ca023070c21484529d43139c1138e828e7b1cf4000421f843e2cea64acc951d41403e2f282a0a01b081c64946b5856209546d786b51b3d402e2688fbe993f07c464f804f0499402625085969e7310cc633417382920adc0b94177885e05da756c4710902165a46fc8df1e3a3ce44784e1787a63ab20d3c3831ebd03562b280f51c2d033e06781a701a9401e1e583c915ed4016321814b085e35f24c3c0b3130d3c3e315828086470c8c7684db984d22cf239cc4b7193e157a359c46f08f6)))) (q (q (ReplayFast.packedGroup 6 0x8e400b8863103609fc36086bd0d2231d4156884119d607943f942ad8982005c63f805b0fe607940fb427f803e0a8c7754275872e2cc2128c27517d2094213ac1cd0472007c151827f17d21f1c1568dc704e90ab600b87b303ca1b1435e86bb18ea33ac3de80bd202e0c6460b87230f860514213840c84ff007c151801704ea371c36086ad17d21f0478387b284eb2fa43db4239803e0b4c2438477090611fc3dc801703c2371411c81fd0ff5007e00f8b28835f005c4258813109a34143df417782a234a200fc1af02ee007c00b81fd0473077c591401f83c2077c00f8cbd0ff506be5c581af047209d415382a508ae1ec213ac239035e115c3db82ad0f9d094634d87c4847307840ef801f197a06bc11c87b50a223d4a11cc23902ce07840ef801f197a144c2fc8232835f09d417a81e103be007c65e801704a21da440387cd100a071429182b9070a1ed40d782e884a30bd400b81df054e0a943ee87650f621f84128827e85eb08e40f081df003e32f43fc87cf055a2f8c3db427f83923cec116808305e909d67ca801e84a319143f042398472007c28d8b19047307840ef801f197a0f7c59441d98a461914644869f0a89007e5948239003e085c0f081df05820b2c0ec89e50f0d08e600f81e103be207c11c82a7057e20244f2879a8473005c3d78bdb03ca1fda0d7c6c30e661b14338801703be3d242308d5a82ef121c23b848308fe1ee200fc177003e207c3fc8b2905621f3a00fc01f02ee06bc3e382510d0506be79d8b2901523a9a00fc177002e07840ee81df0f5e1e743d0865f0c862e2c3b18b7f17222e6405881c5003e08e413f86c50d7a06bc6d882750f3d094612887b68d07005c0ee8b7f03ca1eca32fc7af05561e822fcc0a90f0905de0bb87af0fee07840ef829902ae1e6c00b81e5103e07745bf82bb0fc505de0f081df0532055c0bb85f90f0e0af43c045f9802e07840ef829902ae05dc2fc865f03ca1cd416187b7103210bc341822b03ba1bdc1a78b868def077458f468385861edc0ef8e3c8cbf1f9c16187828bf31e8c161877c82ef005c2fc8bdb03ca05dc3ce45f983c2077c14c81570536172c39a87e70f661fc43c181c1085e17e20bbc1e103be0a640ab87350f461eac3be8643038205da2fcd00508c2355217ac4f505e9118627a80830465117e23b847f09a5115e0ef8838802f1f240ee81df1322005a1efc3df08ae1ed4162878488af0ab4157877e87bf1ec43e682b30f0100760958fd4802f1f2400e801707be0e6c0ee81df0ead0f7e3e481dd03be1d5c1ef441d9f8a0b521efc7c9003a3b8c20e8b3107be1de41c08842883b1f24771801710c20f7c59843e5816634221efc0170f9200741f283df0eed0f9600b87c9003a0e141c1884087bf0dfc3b7425185561ed20ecc7b7103e0ad43fc41a7838a069a00fc2ab1f390076063853704a1005e0e787c91bee077c0ee8249036a06e431c86351b42121c00f801d0906005c1938439083a11741ff8ca2802f1f24771876b0f9237dc31a81df03ba09240da81d90c7206e422e83f5083e078415080170f121fa42ce882b104a1fec1f2842d0dee330200bc7c91bee07746d081df0eae092405681b508ee003c31a81d908be18e40dc8c2f002e06ec22e8487003e107c1d78c6307ea0784150851f107a211c3ca8855085a115c1ef83590a361f040438ac688af1f240ee81df0eae215c124837d015a3b8c00e800f010602ac1a3822d0546296c40b41d98f923b8c6fb81dd1b42077c3ab8249015a06d40f081b90c720a840dd86350a3e121c00f8017003a003c211846107ea115c68c8439075e318c38e872107be020c055834f042e08b415185f9108e2164400875f0f2a076442b45f98f9237dc0ee81df0eae09240f081b90c720a8428f865f100617e43c2465f842e1f240ee81df0eae092405686830f36219c3fb81bf02920e0c092865e8d071f246fb81df03ba0924056851f0eae1744341884b109e1e3c3f781510c7e06fc38f46838f9207740ef87570d061d843cb885d03b306fc0ec468399821f640a887070f061a0c6fa47218ef61d9c3b487750ee21f643b9471d908a1fb441d883d0ffa1f6441f43df8fb60f7c3c187850f2e1e3c3ec879a87bf0f7c40185f98fca1ffc40388090b3a18fc39043df88ee120c0ef8c7909ea147411582a307be1fd442e88670fb2213a1efc1bf07be214442f8d2d0fc50f7e0a481bf0ba218fc2fc87510e961bac0d7871d07be3a1263cc1df132e3c643e187c70f661efc3ecc59d0fb11f6e423885910021e5442b88550b9e0adc31f8149037e12a43ed4c638c763bea230c461068a121c23b848308fe077c1a189971e321ee2626c52106fe3d225fac4271aa905de0ef822d045613d4041817697d3027c79e4be381523cea5edc1dd16fd2e2e0ef8cd484ef3c3c13b473582c61cd258ec477090e165a57ec01103a22bf40328d731a82360a57ec01101ce336c05c8d4095f319246844a6f82ae0b5c0d04919896632b2452c29d053221962778e7690b702f470c45b783e62c722d5c5ab0b6e18f22aac54d0aaa15b2418ca77121610bc537482f966a0ee45994829891e2ce2190c0310641208e50183851125203e578900715e5197631d86350b9112fe2d084be864b00c407a83218cba0c0218dc011018a03040dd81b90ca214ac192832108f6) (q (ReplayFast.packedGroup 6 0x11e47e64b47849609340278b109687013c0f8477980261de259fc7c106212c960198cf4963f25146b08952963314b411b80170ca21dcc31e4b11995607c2586c3d5102d2c1e40b83d9196d2c162f084888ef300243bc45a79ad6169c2444799884e1e6256ccad9168e2dc23f6c7ed084a109c4614b019a6a0a842f383a895cb22dc1bf88be95a3192c3984ac7881e397255fc44107352a1e0818ca28c23184431e4a7b832e30e24dfc9bf06a928963cf831294231a4c0de45358c9608dc00b85ad0a6a1e6a504c5ad0b7218f24ffcbc10495090e11b801709ce090c43349e5851626f603d8e6c92b71814307863c921316cc2e2863c8b1f01dc06441178b1e045a463ca651e4a241a459c08711f5227e19e855a91333ae475b486790be1472431c64b0c391de600a877890bb06e40da819c9047208c42e88fa90470b0415f890e8de3208c5024387879e0c8217ec44d078e0e1c37882fc90c3072c39140639d5e018c366485f8ee61d2a234c3cd08d23aba42ec2cb14811f8e09e813300e51da66e486f980ee1f8a315ceff0ed10f8e07e802280230e5c28685050ede00421f0c5ef0bea2eba0d4c70f0e161be438083e107c618ac0d4840a90b3128468348578c961aae355861a90ab120412f484d909a2212429c7830835214616c8e32909f08bc1458234909b26741c089a28ff7149c3fd484b9ad2098238dc56304c1106620c84ed89da0c9a384c89f144a0e0451446f590ee0e044a546e391320e0450841f783ca07da236cf3f1141101e45a8a5f070229da14bc29704290c762f2863c85df2cf45978b3b16262cdc59981d70922136417784070aca1c6c23686e30dea0c7207ac3dd01ea15947128708908f2afc5b1821d164921164fb89ed06fe27d2421c0e91d52042c3b24841886a109c484483f82b6008a41ec52b1e09018e32c80628f0b05643c2483b987e0cec80b4839818202dc1cd482b83a202ec0de47b78f6e2b420fbc1f71eda31822d2c5a51c7d20964aa887712a61694816481f892e3dea364c2850e9d1176327844108b90e8e01583a28cf70f64364867b1d3d206e07c881982f206f240bc81710322c341e98b0090330eec1de8b06902f3d2c5884813872e145467c480983820aec82582f4876315d41d848078f820c4a402c1dd0bfa18242838cab0911200e0258d1a90030b0c63247ff870a256a3fec47b08e6134a3fbc4950fed1fee282855c8ff3006c10947f784d22b92333c02b0ccd1b6e1ee87090db6382a3fac235045e082c16c47f38966134a39ec0310e791c261ee8c5487470334384431d863a00141d147df8fbe29ea3f8c9b5084e26ba3f7c431084a26f23f6c8bd0862231a343c6871a991fae00980688bef161c21b85f68fcf141428684888fcb141c28b87728fc701ec3f0c13d16051f7e1c08383150d11a636886cd0e5e196423447dd8346350a334c6c30e6618fc29183851a8a37ec33485468fb7021c6df427f84fe1e9400b81e50fd11f660ee86728e63176c76746ed961e302458240d1838e0342352c6450a8d19ce5aa87a4847f071c05886450a461bb43738d650d4a19cc3988c89047e034c0688dfb0a8e010401384db091607cc6a346e59c821b9470f466989f213ec29181c701621b1435e867118ea034c0688c89047e009c0f9806b094e19a23e7c69302851f3624e8e2e8f7b10f40ac87bc8f9312642cb47c793e227d41fb89ee8f8b390c2e4876f0f87125c28e47c180aa3a323dfc6451a1d13c604388b280ff01fc27882108f7b073462b41ad835606b413b47b9839606723dbcb5704d22cfa3dac0c500451ece15f8c648f63225c65247a19c4630cc25e46dd870a071c63d44cd87062d0a184c6dd0611132e2ed861c88c70fdc6b04063899a118c26540298052018a3cfc4b51f550046008901e8f3b00447ba479b8022408a3cbc011207d1e560088da48f1f00448054787802240323c2c0111b111e0e0088fde895f0044257478180223ff23bfc0111fc91df60088ffe8ef700447f8477980223e8a3bbc0111aed1dd60088f7e8ee700447df4155802205523b8c0111fa51dbe0088fce81030044040452f802214ba3b5c011198d1da60088e948ecf00446b941538022054a3b2c0111bc91d8e0088d4e8ec30044648473f80221cfa3afc01119751d460088c928e97004464246ab802231c2349c01118451a3e0088c248047004401144898022122213bc6c10d7a1ab4358827684af095c0ee82ad96aa04e4566425783ba2d548178251002e09fc0f281e116722c9c12b8b3c84ff077458942759b722c9a128c1dd16aa007c00b8b1d0c2e04e40a08b35166e2c4c56681e507961fba11cc587086217da0fcc2ad00b6094410b81cd047209d400f82a3002e11fc3a584c104fe04cc2d881f905ae1a3c34981570d561b0c7438dc71d8e1f9c78388168e97085c1be86510d3e1c8631c855e835f06bc3ff44578386115a38fc1c30fbd1c761608eea8e0f0f243f542f38a460bca37bc1c91fe91aee504840c86cb074c1b2469f9d4a007a34dc57920051a0e2ed8ed68cbf125470b43fd838a0ba21d3c3fd1df105760ae83a68bf3167c7db45458c923dda243c07510a5120e0088237002e334a230c1c31695115e32089fe86cb0d94769440d89d6313a1efc3d119f50bd60e08df2855b373c13a427f8d36028413a837d039a) (ReplayFast.packedGroup 6 0x1dac66d485b8ca207842a58c8e90a3293416488fc908315d41f74813859e08523fdc7ad12a631944a24513919a255c1618944881f006c0af8e74872f0e5c20789eb055e2882207c8e70576278a1cbc90111ce23da008cb6f00210e4653b890b147a2d344858d59145100460088391072e26dc00880a300220e441cb85131e321dd42078f691905103e1c883970022144c78c81d1059e24640998ccd045e3d043ce439780220e44289896d0f2d0e4642d801112da0e444b480a3046a00421c8c01101460e5c0e8801107221fec4b488411232333409c81331a462bf405b80111c0208bc4098f3110a2397420782851fed1fee4b488411232333409981d10022027c1668153045e3d0432887fb0ab92dbe0a0885a960f1a3c1f744f38ebe13ca4dbc01f0eea16f45c647978c9a1e5c2ac85270f3619724cdc07b0429266665b8b071992205a4b6c01101463cf242dc39710b525a628a801090830e5c42048d591c6279c16189f891a740ac117485b93920042420cd3f002120b615e893081c303843fdc0db03791eee4c989b712d9169e2d3863c8f3b1dd464143898ca21e5a008c0110712249222bc2b708ad137e0e881b109bd1e2662a81e105411ce629684b6802300441cb8738802333343dd81d10022216c1c48969132500460328011153e00443dd8ccd0982016c1c489988d3f1dcc4164011802219340a08e530a4e14a44cd865c8a4b1dcc20b85fd0c790046008878900ca2a7c5b741f98512097a008c3890f7600446ae801d108225ca008c39707121eec666865103a2347c5b784cf00ca0c4c00e89a70ff6157434f834f012602841a680d709a2019c0fc801f002232cc3ce86930ece15b42ba81bd01f605042928ce911aa25ac4698b888d3f19442ae8b6f099e13440e88ef51d5203a405b87fb03f2007c09c8b7a83f3134432881f905ae1a7c6594b6f8ca2394a0fcc2d705be07e42f2459782b2165a4cdc2510f351ce632881dd0e7234042968c531336339c60d8cb3187526de46882bb12e525a64d189691302267463081e5136d2a9e31c86208b6f2a9c2db8b6e8b2f18f40ab85969497269c16188d0875f040c1d749e582b61d9a4dbcc7719d5107620e82de9333264c4928969134607dc4c044639326268c4d08463133d263e6f383ad182d261665581ec92db264c6b089a291ff1e7c5f14841934e264c4d189a11b4e267a2abc557183a13a2292c96d1356149442048f1982e3c341d54841938226644b6892d136e26144c7864303ca348241dc42b137520c631886390aad037601980dd00451fa65c88ba316fe2e7c0378ba08eff1ebc5d443898efe3e5c1c48b288f5f20c4420890f085229ca0b0c1610ecd1eb64ab8953086a23323d5c8ff14950a7e4ab82c1128903960728142852b0a54082826285370a7c0ad884b053505860b0815f0bd11ea612b87a88f4710d448347359dea210a1afcb23165a0d7c5974399970e2f0c5cb8bbf00de2ef21c4c3890a221eec1cc82a3071213d410b82df05ae1a7c0fc87350b961eb43d787a30f5607245fa439987320e2428685050ca20e5c6738511042e0b7c16b81570fd21dcc0e8814102661f1420b89e518311fa61c48511072e085c3f4483584c23a8a416c1411b391fa675d80e687e70fcc6dd84888f1314b45ba439985460e2427a82170a76032c2a984970aa2152c5c180e703620cec050834f0a22141441d82dd073232cc0ef81dd03c2005c78182a10b9620b43d287e90f1220d468e81e511e12e0e10b8b830efe3aea659c77306392e0e1c4877f0aa63bd475484cf0a96154424b82171a46019405b82df17061d8c5bd4b8383f21e925bdc5050ee61f9c3b3863d0af615e408548f197062e041af8b7a8eff14441c4c3970712156a370c4011e411b6601c80f889fb208c0ab8cac882b0c9c20a835a881b01f43bf832687130e5c267840d071214ac6598f1319b5103659d839718a6085c206853b0db20cd403f833916462cac59b84db09fa16f459e46d9872e314c10b840d0a76032c1c48cf3165a2cbc591835f16610e261cb8d9086bf0d7c1c486e11c4d137e4158ce480df137c03744fd89260f4c2f784fc80df01bc1af86d91cdd0ace277820e854f0acc15388f1056a240a657c4ef0c7910361cb82171dea265c10f865118a615740e8840c944725143c58952929f27d465889e691f3253c4a683f712a50b2e32885c91fb218dc7d640bf817e083a153c2a7058223e2159c2bf05960acc5114cad995a290415a8a1a995b0b041538a2c84332ca455d82191645087e10f8b28992700c45664c91a08e0d0c7be4c8f9ad21dba642c12f03760dda61bc1bb186e093a63fcc37028531ee2688651099e16c43a5831d05ad31e603d8ec29877084c61d84b3017d31c6142825f09023a0a1f4c3e90c79318e32a81d31dbd13ce279848898af01ec1094c55891234d43b24b79892a3d545bc4c4f896236ea612c63d160b31745824add8bc20a8206ec6931ae9023e06b80dd0066054c0478a1093cb37244f28cc4882f1dcc2e4428f851e105c56e4c23886a3cda30ac615093a40a428e428d89de0a3260bc5e71d99165e81485e88aab12742aa8596851b0a341074be9827e04ec0cd47218c621c825f1c7c106292f6e00d80c8971730340f54b71839a066a308c6070c212d2e0da8b4a96c73b441d44b4b9daa))) (q (ReplayFast.packedGroup 6 0x257c4b08947158a1ed40e489d292c7233c4b18d29a04e2ec680a88f892c70f241a18bfd1761233e4b1895f12c221ec4a38d45119d302660481ea9a4333b468fc39b1a3b22ac5984c0998121d3268cc32d068618a468ac7af166d329e3b28d3c980b388c0f584b7009e0dea5ffca5d1b6623525fec87712aa0e144a94aa5954a144a5fdc03f01011dfe46a877e8f6b03043da48f3854a23ca30fc6350c3d0206040814297e70e2c5f54bbd93ea27dc44789e7070a319a383c88f070a27d20aec15d04b910468188a5c831306240be81bc87d32dac20883e90e0d28c651889ce93a733dc291852113a51bde5328a3714ce1bdc456457b9b56287c2bd8dd09467176c81e4a3194ce28dc48385231ecd1c1e2ba8ca687670ecc38348519f3e29341528a3087670ecc42883d317e521461d98bbd17f90ac642882b1057a0a9451949eb884e298a2d3c12b07de18cc2d3485190a227aa383cbfb0e0e2ffc1da8c049a1f17747e54b7792be1e2c4a345a78c6e18ec2d34b53943e0984093814296430e6c7d74295838e31aa133c26716a507b60f68b8b052a32aa554caa916ee07cc5904b7387523bfc5f34161837a040c0b0863c84cf099c5b94c4b820209825f9c3bd17e506360c68181181a06340c08eda89ff312c27f4c1f80f21d8a47fc1b911fd24160098e6c8ff7242c1c089048a27144c3fd47db838e1f6a459c8b318ca307a2b4c94512ae254c43b89250ad2252a683c7c1037a201c06080229a031f040de807700452b0e5618ba3019a2ab2673c4331cd532b60068ebc975f029c04b8692975b01cc6cc4a4b81fa3a224b7cc1700fe350a416ccad12dd208e4118a4a853f0a7c48e882d1245209e413819c916722cc45049898526339a279c5a109e50ade46882b7131121f65d78bad0bde2ea243ac87d10e9235637688d4995f32bc7414cff89b6375a236c46d1479312e62582fe97db177416a4841928e39ac4af44af989e1224257884097cf15d41d44be197da2f841e08be68f2b14b43ca4cfb915a29941c08a5692ff25fc1874cf9869e3f42673c4ef0bd1339627d8a68993f32ac7e643f38256169c1f9863b1fce3dc237ac6f512a516d61cd8b308b3f077c2da44f38c6e167c2794c9589622f8a60fc8b11417021c48547c98966327a2c8ce0706a9018601580608b1718a408444658b2211942c546af894e32522a0c5a1141509e629181e50a821abc13c45b58b6a16a43a5856d0f9130260bd8c0c96eb004444743eb8b360fac1f684bb1d95288624d8f7a9417167c3f349e38202098a428c9e30556282a00cc01910a227a2376cb7514820b2447d4485944229921d0cc09090a0f2c1d04485981212143764bdf9bce307a209c35b06aa104c27647ff89021ffa5bac2bd0576243a540ca41147a109c51d4a5394ca299c51b8b7514ad28867358a36856328841588a5294bb29747cd89f8919710942188a729173232c45c88c907062a0245cc37f070a22e25bac37f18cd2b3e4ca8c6713610ede1e683b717bd1ede56787b68b2f165c0cc45578aae0d52547c1b716e9063e0c7818303792a0e4c1899984ea27ba480c18b02fe06f2022c35d0089232e4658a8f07022a0a43fc87f1599205e4cc881707ae240266dc49d205217f428e4cb7845e32dc11a4cd593ea1e2c4f34cd395d60eec5774cd196f62642666c10114f9332e5968b331c3a2c9a664c997050a087a60fcc1f05b1331e1e783b515dd33163cd844897d73bfc2b64917922e21b41c28914958b257c4b0838510f52ae610b8bea912b2b14018802f1571224634d810a90ff09ac59e468b90fe1a2c448837f112907360e6903099831d6c1d68274997718044d94cb98bfe26ca65bc20305b132ce24b87f2991f23dc131492f89de13ac5044889925e22222a4c75d130615222c6c75d0a93163413ac27515990fce2a483f298ef18b46aa4a4b9496264a638d03b1b9931561488e3504c50a3e1478358987733b464b8624983711e423884d297f318f480c902a97eb10cc218890e904b0df44124bc782ae266a2c6cb2b06022cf42c68b2685b718a416d4aed95da0f5c5e349b38c6e18c42e4492f93620e144d94871925a21c41c2892e97d701fc4cb4ac786aa2b1c1ad4bbd8776300a5d0c49f0609076e0ed890a87933ec41e48bb507a62f3a292c64b0a490f261e683c9176d2e464178acc87732b7c1dc8b8492bb401c40783d117a921e64ad82188fff11cc28e44cd90f2257443c84cd0ffd2e36297837897131d841274ac5958a00b45754b87805e2aea5c1c385125919ee33d8b2696f7012c6fe80bb0e8d2bfe5f68aff07ae2faa255c48f09560c025bac1b303310c76328831c900b145c40244f1857e13c22fbc2c90bed0c961e183248473190411c477d803e1df20aac1cb02a929ee1118a7a96df088c6384b4b84822d2a315c54b0c5519ee018867a847f0e1411f47959bee1e523c3c4710f0d1d4613f875083f315ec0fc47e784fe1f9a5a6c38319fd0a562bd829482bb177c0ae44a9859212a206ac3c501a92d260ad8fc0961b0afc6be45fb838617ea514c1cb1f5125b62708f7880df2cb45978b13166201bc59144f384fe13ca20ac41506a9195632a8da88fd7002c3f5426784ce2d2246fc8df12d926de00f87630f2525b652e8a4092d308bc47b821492030efc5868bf891ef08bc142823491cf) (q (ReplayFast.packedGroup 6 0x2234443888b070626aa3a8c3850fbd0416130825f020a326a383c2451da91a6601786988db7071c76c46b58202097234bc6ad1b3d16360da88fe8a1300fc284833f1ef9162e1bb83750a660c5228cc58b0e9d142601f81250a32146c284822506660cfc5988697093e30bc006825d11560d7410b827b059a18a43d7858c8d2f09d42d3cb310b2f1c1c4fb458d972e1a5c5df45198a3614240928f8313bd14261a4803e89c307cc56f441180963f5a1c3c95d101e2f441eb8bce850f166c3128c0484f32bb45e142519866388c54c422b95562b040668b94834b2f2c57983c517a905865878c07078a3002092ce67007d02063f688c4808b2e7c5bf8ba50db62e6201fc03f008a125c7bd81390266050404084210b7a3d6424b87f32032260c26084f5129a28dc5338a611426273c323859d024a09e2040c0450b7a00fc02281410272125c04082290b86134c4c188950b1a07e47264081807e01140a0813d0272170c2d8851b13061ff47ac8c910fba165c0404045807e146c143804502c20694114822500ce04f40998139045615cc721422b84a232442dc822a84a309443d2422b932208ac77685a684570b6460b87af04563aa407488431d0e02dc4708fae84570d0c59b41a5844a2dea0b0c03f107e0116143803f028204f409c81610a36085c1158229044a10440228573034a34e467a4045992201140b3808d912a2cd45958abb10520bfc36a866d1c2602345738005070d011644a8b2b10520bfc365865709c22cc44558b13008a2cb2208c22b007e05846fe822519da324449b8d1c845700fc3f5813d0272058428d84110a1208ac054833b068e23543f445098ea2080c52e8b28882300fc09e81390a36012c03480331652104446a4287807e050441c89b7044a2ad44c8813d026604e40b0851b1306271428c8509050e0b643a781670f7a1c0c35a838e850f019c1448287037a1e2432e84be938b09d458989c5127a07944ec4ab5936e089441c8b7b007d26de01f8839107f0194033813d0272146c051877d13bd20e601f81410272146c41c8229167e20fc11282a3130626dc55a81cf146e299c53488ad139e29943348e50956b260c6488080936f1974125483f809601a40068e4904c120e601f813d0272146c59488d514ba02a48184751844e139c10a903113bd0e3e4c183a5071e2caa2d3cbeb1c8513861a1849d05b213845628d1889c31d4412481b915b912d67a0837a874b2ad45b0848d16b90e3e39e8acc82c300fc0a0803f02c212d427086390c6a18ec13f89b7027230c428c83f31dd22a0a0b0c51b007e13d45de8139026604f40b085190a12028c6918ea9015a02ec05b80bd10723c0c2d38afd074a3ebc470898314d2299c50989cf129a295c31f8c6906fe3df45324161807e2ef409e81330a36036c6ed883f0a120e3c75a8f0308f612e461885b902c120fe01f8bbd1bb604e406f889501b6019c09e804d13060cb41c78eb51e0611ec41f825f0b192ef601f851b02722f242dc8bbc97b72ff45984bc993063e2c00680250b1a068c130901508f638825dec56d1c852cfe4c18aa5912a163241fcf2f107e1c8a4dbc4b51c4120e67438b3e80b33e9406180c7062100fe648803f0a3601643eec229044e125c1a3833b0152235440f87f30fd11b7e3ee825e80b300fc2e3851b007e125c27a85bd00b2039c7608eb903a234f41be83431072050c41580b917fe134c23f83c90ec62a9202cc059044a2f2413f803f0b62170c2de851b092e13043fe8f590ea226dc5de83c9142625345328a67115a1b7c4e749b785b2020462c8449079101665e4803f0a36306c40f827f165208ac52e88d502ae080c10481cb136e067c0048015025201641a187b51a392f26659803e977b072c19b819517f523262418248918b22fc464842b11892eee64283ee955b2ab4711403f992200fa010c3b700412ece3a680f917b6047a1f4c57507d12b163298e430b7e2fcc22c4aa5920e28dc4e78d3114cd28c63298416833f067c64c899a928f2ecc5dd83bd176d0e867c483bf1f1d014e1d08f8917920eec5da403f807e0894113805301ce074428d8b2906862ffa029c03f044a251c28d81fb14622d5459481eb14ba235402780531e3928c64a2895510ee370c49a4947928e27ae6388d1e928f251c2cd893692c327ac53449479b42347a49bc39b065a189243dc937128e25846e1887a8eff0294011403f807e02a43bf426584ca2c9a3bfc03f0a360d1c051877f16aa2ff455249df91aa2ca23bfc03f01460cec1a783470a3608a43bf8d1f19da388c6cb49d393be279c15488e28def27a450e82af11f900fe01f85bf13a61bdc7608eb91056039c1be84f506862dc47c88a308def1bdc2df803e95330dd41b980c515311bde01f83f513a62b1421183f5177a09d437b81a30eb52b167c886f6955b33b425e87511f2609224e9c13b007d1abe5d58aad173a1abc5bf495f837206d40cc48cf9ac228da040c907115a29a45328a671a8a28da01fc22b12be00fc6928d3d0da6146c3ec89d316aa020416c88cf130630643e64081839628a419b808093a734842cd84b71a3e3014196837892bf257c69e80b70a361f6405c876301ce3ae409b86a706fa04dc5c5896396aa144a4afc22b0a361f64098813709ea34846048b55166a258c08d811d02f6065469483c9037a) (ReplayFast.packedGroup 6 0x260c06580bd1d0e03a44738c4b028a020c13a82b68197016c26080dd051d018604983951c36024c04e8395008603ac0e88011019604c43a680e700e6302c01c86d903c203fc07d80bd1942306c2de8d1b1cee26ac20e8f5100c10276049804301d6074404e849b1c02386c37780e4813b06c4008803f0139037653289cf142607dc51b409d812600442e185b10266200c021845f183601940e88afd111a006c051801101d208bc05e839680f701ec49782128127095c049813300ca07440ed80d71606027400f8b2901ba3d420edc257002204cc09c804301d607447918ea91d0e2cc44228f5b03b6043c566409384ae0744021837f0146321c00880671cca0c1423884a108ee11cc237813900ca03ac791865d07ba05140dc88871896024c331899b062a08cc2d288c1084611fc3e38ad71eb6076c51a81c11dfa0b8223fcad9129d0f76021825706fe019c73280a3060a074464380eb1e4611bc25081330272019474381bd062602dc00e8b3510aa0ede13a87c686ff028c0218ea906fd0ebe251841686ff095c0e88043190e004401f81330272019c74381bd016e21541178f19158e1cd212bc37f075e0e5401c8c0b1cf603ec12b8b28875f06c40e8804301ce0b541ca874d0072302c36c8e7b01fe02ec0f5896f16aa27921cac04301d6074477b814286ff010c073428f92aa252c1bf828e8363010c4e4409382560ebc810404381d6074402180931c02126c1a08e071ec1024e02180eb03a2024c03380df01b604e40998305067e06f419e847308ee128444383950362278c46087b712e50e56075809300860c1423b813301b607440de888709420cf419f88c11edd095e46a8ca50cc501f65498b4503e62b2c554404381d60744008807d0086037c06d81390266038412b87fd0b7a312c13a89830faa25dc44382d501c5095e03e80430266038404e801f110e1e9a071c21f137a086204ec2d5110e058c12b89e4808703ac008809303a21ff45a9807d0b7a306c0658043013a1b64071406196ae2d441db806115662a8204ec1b901763b5420e809d1651010e6f88d250da632545438ce913de29840218ad915a62b541ee849516d907762fc8b5281b328dc6338a6481270e5423f80d903a21b64075847f06fa07440a1828f16aa0774049447f872a07447608eb910560df41478b8b16a90a3e5b38f628207108c567409b99d22a9203ec39500fa004401f80df1e32036c0e88133037a221c7b782d9045e01ec3b3810301d61dac09c837d0136185c029809081370df4674809194ca231c270407d81d60744008807d01b2024404d86d90f9e11fc0ee847709a619ca03ec81b03a21eec3538c81002204c401f8991190608d40e8882501f206f403e828e904b02dc469481b872a34f43dd81d10d4e004401f837d016e02f41178235054640ac3a6813101d607ac5aa881b084228943258512903723e458f4043808627ba3ddc1d101d63d82331c9d311c20aec47944e198ce28da1cbc99117f103ae075814113920df42df85c7080604ec0a080eb07ea074400880a30d4e3ae45c587bb007e288c66a84e10cc60a8c1cb86ed0bba218a331c663021e14e2270caf509c22a523ddc37d02820fd419f823516aa0a8c58f429780f618f427782968a73233c53244df9cca30bc4cb84711da90ebe0e8876b075d03ae0a080ea83630cfc6178997043e11c463c40eb95561eec0e880eb017a06c4637840308020fd4008813b0b7e171c5c58b5509be14e23ddcaab01b20df420183f5027616fc72387bb136e09d446b8f15165114e64ac8cc11035137e0e880eb017a31bc00880cb0dde11bc29c84df16362d544128b309557171c0e8840301c602e405d80e706fa0fd40f58a9996aa288a54bc75b0909279649e8945119a25344048950938b2de463e404395a62a4c0218ad492b325645bb49bb86763c241bb49b791c625cc4f389f5199e27ba4d5c41d0531264629c8f0492bb28fc6b08a74926f29dc6b08a409263186c5f6862291ff176c76848f1936235844ca46639216358447d446188661182021c0430cc50e5e66a83970f1623866c588fa85230a4435a46978d2e1c3a030cb4f00c22a8246cc8d71de6234204ecf51194a208a049c093013a1a4a46bc2b9058a23ea030c02b1bd20182331c0610056198a1bfc37f12a50ade4fa89e713e625cc47184291b0d0a9e15382b7134d231631b863119b523064d98fbb05b1225659d848b1671215647b885512d11c1e6338a40820306f40808706911b007c11a822d1c5a037606b807301b910be46c842e910f057c4f2410b8376042c3da46418c821152421c92b125a109c498483f98463c7a3ffc7ff1c8520a64148b2a862f194418b483993d2319c501477784fe008c3bb80aa8cf72cac33d8b3c9037250449d8f6b1cd50eee1e983bb1799203e4b88e6b12f5157e6778b4304950c5e18b855e8fdb2b6c54b467b8cf62b323d2c515007d01160228ba687832f2c1e08bd4848309042c746998d323ac23bbc77702151e1e21387a48e0f01ec62a41cd84fe2e22083c3ad020d027e04f81cc883306e45a5438988fe0e221f1c27f0f0d0c26275870680fb01f420c41e183c20f8a091c64502450bb6176830889bf3b2c26f47df875a23c23eec03910351e961608cb0820f041c580442f938226ec21788d68ea323043a88ae48f13))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc032818d0a1a1504153863906121d7c7518573152d06363288ded06aa104c2ab84e90b810196200840307ea010c455806512ba24dc11d84fb178a1ffc3ad40e1888e108c09d83a703760314200815703960664041834b069e029c070848316920eb46298403008622ac1fa8f9915f611145ee8be512ba24dc1e1823a81c3072c09d81570332025c1a5844708460e9c0dd840108060fd4021818d114a035c1d685c70b7e03821d3c2cd1a6d0c9e1668191032a3e9c03c807f131e0c9c7d7832b88e2381a15ac3a9020e120476a40c582ae391c15a837d0802100c0ab827f018203141b487630b6617142df890918b2177481e82c106820cf45f442c18eb60e4215ac13b056a0d0c0e581570806010c1cd865106fa0fd40a085c719ba0b02163c5af06390ad6201804307360ad41be8157039609fc0cd819d1b6618a41a080a7012e2ebc1a38f1d09a61944200840307ea010c2d985c70b7e317425182c10a5a030c58c8be705121dda160cb8b15310ad60ab832f06562fa2153c651063a15641a18112851f108c11dc403008608ec456875914c908ee16082c713d107f64ea8a8915161bec46141e1938e07944ed412f9af232a207dc51501f6141409785510a9609fc3b7885b0aea15b409c8ce9133103ee282827f0ede1414147854b0bc203ec11d89fe81f70ad4282828f0bc2152c2a8856d0aea04bc2a980fb0a22004415981e11e6607f467483b3066e065482082190457213459841e1854e0b7410c81e083fb289c4cf88ad139e07f411542b58a0a0a3c2ef854b0aa215b42ba812f0aa603ec288801119f20cec1a79041076633ec5348a6514c6109c5e1428f84fe1e3c622423b953e24143e4412f9c0214541a48505069a152c24b827f190617946178e670016084c51482d307c103ee25885b10aa615442a5812f01f60ccc2ba8bbb12fd04be25887e681f712c42a585150aa20a3c11d84810a96004413f85b1063a16f42a98551092e320c3ce8575095e172c3c1812f074e04840dd8377066e0ecc5328a69144e273c456899f14c6071c15a815101f508ee2a58551051e12c413f85150b620c742de855312fe1e742ba8337076629a45098a27139e267c4a68a6103ca167411d428f851e01642ba83ea8b4b12843774569879605b4000456180863e2a27fc04b09c300cc03444df84f63822269c0331d921fac3828cf4893f064424ac13702622eb2242c87f165111fe2c9878088ef09fc231c7751f09117e7418c7903350f066ff8b6b0bae186a1ddc94707760f02222c99d132622144c389a4883f2d04184863c883b384c3968e4087e31dbc4d943058a2e0c121f0c21902de2342182c30507bb0b7c4118b28872f0fc41f686330c6e107c81a431599460eca182c043068e0d0c1828315037206d409c819a862b0c1428b8343068e04e4099831503410e560e58a29012637521c8c0d912c22992182c50d093e0cb428b8343093a125c23783c907220b5c0ab8629060a0e547658b37039e0e6c794839704ea061c7e643978716031c7948dd3030e09d2182c3c9060a0e565aa894c8723145c1bfcf9916510c5678e82d683b307f40ec430588e611bc73c42f38a7e13fa16dc1a31bce36d2169c27f18f50ade46f839118ca3a4a147cda11f8d098e0988a8e84af14247c34201829632fa0fbc9e304c6006c06b41e19586221208bc56701e6045a0efc38b1ef9076e4cb8cc90ff209720e8c4db040106c64b687c2835f3d1c17941a7844a131a0c7c635154d054e34182da81f702c434340eb802221da074c013001601a602180688157010c05540e583be1a4c07240e78bea1402072c2130422120c78e40e1890a1fb42b440df934a22141c289a281bb295c1c188ac81b7003400a806881af011c06440cb94ce28dc52b81a7115902f64ab894d0856254205dc9491cd6259205cc4470c4502de277821081471d2459d401f803e36744d987e510c50286325809d1a1e218a04fc49f007d023e4d18cb11325023629f89a480cf17cc1f08bd880c32f4c2f88bd480a735a44c4863c8087010c05080430022014c22f808d02a6019c0e8813902661e4c5b881bd10563a1c3b28991135a320c00e8060811b0044029845f008602340478eb2812705ec2b0408f808602dc05c87631a4902362e3805280cb3b9c23140538126010c099805301ae023c480801e80a7010c049814100a63a6409c806703a200440748ea9016e02ec05e8b7100ca0c141a48471011a137c7738b30811b027c69340658086024c09c80531d522dc421181d101d202f405d80b700ca019c3be81411d32059c00880a30196185c75687ff1daa265c04640cb9306294a051c06503a2010c09c80670efa0504008809f05a600fc52989831d5a349a029c093026604e40a0806700ca010c0e880df01b603843be8f1d031e05640a9878508ee0c140298b1d102e1ea2029c04305a6111402981ae8127010c05080e70126010c051811b023a1f6465340a383a23d8402188990806100402181d1026a17142df8ef107ea010c0e880110846060c4158e870f7a0cf45b98a96813b18d431c861c81270284021406183f22242021c093008600440308237002e306c04e81331056221c62b8cd0808701840218ebe813b018402181d10146321a030c09300c2004407580431e46117c3fe809d1c02074409c81330b7a) (ReplayFast.packedGroup 6 0xfae47588dd057a23ba06ec04301b90f8616f8ba3090a0e621efc03f0ffd0a6602188aa825f080c14c81b9025d0f1e0218abf06a90f0e021839a876f123c6c743b18032009470a43ad8ae640221adc35b06b20e3472e41a7834e0f7c1eb83bf18050ea657f83d107962fc21d3c0ef00450e8e0c7811287330df40218f7d0b2d0e5e12888aa870f32d46ce4381802a0034034411581e6159c08a4201885a080205bc0b71a5509060278240813f143c04f4327830a2062189c1c900861b6a091c1c702450b1e43c8996858312642cf42b58f363eea153c9f513da21141c08b7484231a8410842a1846a208a014c6650051000e3a1800307450a3e01e8c2c84fb074c22e84c7060a34ba13cc3ef07da12e41894261947a0e1451f425b911e021c4714257846a204c117423b889a14fc48d423190ba0d3c4af41dd96aa2492040c751117210c4215808114fe0e0c54641a787be05820ccc02d05fe1b5433781990d3106760168ffb02d206660028110831f171c07d418d8ef201a20aec4490662068c36f8d4302b904a60d088d080cf008c3e0868f1d1e0e5a030c87d00ce0182084cba9173609f45cb41078326188a081cd6d031e1d2a05ec7ef10762702052c00119ae380a04ac245045d019603283d5079e2f3a032caf1078e2bca012c1cb0086055c03280bd018a029404a81431e3a01242d881030086072c0ab80491fae036c67a87fd004a09842a4410384fe0c74295852d0fd6032204ac0a5018a01940e580bd008609fc0dd812b012a16c42e1810301f613442f2831d0a5631742a7875f1d322ebc74b843d1e9e15fc0ed822a820702f403280c50b8616c4093812b037602940e581670ffa098413a810718b20ec408189ee820f12b433d4103808633a41c3833d039e169a052c5bd018902560e5827f059a40c404a80a50d2503160e580bd02ae059c06280490206041c0218fd70cf5041e0948103017a03140998f1d02ae16b42dc818d0f2601dc1508add020e1f347c2407780ee107a083c0430396019405e80c5020e04a43ff8157031a040c56e899701b6372c02181cb0336108c0e781091ec9063606280430396055c5924129817a031409983a71e39040e0e58065017a03140998f1d020e055c024827f02521204239825b0ae628c420b865102060b3481880950efd040e23981cb00921204021851d1fae010c2b984810346072c67481030066076c4cf4103809209fc01187b50fc61d440cd81db020504a606280430217036c130410997222222083c15705a2398a062c065039603140ee8dc4818b041c03280bd1fda031409486b303e22d52083c0c500ca02f47f68fef0396055c4d98b55166a3a2c3428653076d032e45f8c651145031603280bd1fda3fbc0628e97166a110c47c40c580ca02f47f680c184fe2eba05ec06502ae072c13f811b023a04e40988f1d09062e2c05e80771a02108406280cb1daa02dc2408b55143e0a740ca90470181032e062806502ae0b340658dc5053a17844d98e430ea5038647c8a22819704e40e5804316a6304c2bb85c90ca202a407040c582623c7405e8077023a046c241806502ae010c13f85bd018a0b3410580cb0326038407d85e512d208c2070c5090469032e0988f1d023a046c24180bd018a072c6d940c580ee0c2405b8c82817b072c0ab811d023604c478e84831716010c13f87b5027201946b880bd059a06440ca9047018a1d8c0288421131e032c50f8835201e18dc31887c5132e04245aa8106819702f40ca898f059a06446b8815704fe11ec240847318322b740658b5501c21974083865110ce076a065c5e10216320a062c0bd032a411c08e811b02623c742418043059a35c40e58157171609fc3da813900ca01e431480cb202a03142e1810915ba35a4085ceff0a9e0c9a084c27f106a179468f40e1890211cc60c841681972dac0848adc818b2d54060c8f9166902f60ab857b053102ee1b9830906e901960ab8e4702760314200840302ae072c13f83a700ca031c06585c7028217142df8b8b018202ec1b7831f00fe24245f38d7101c2066c0ce80a70512042a05dc3a702ae0dcc31c83091a9635c46e882a105460eb405d819716aa02f41cc410790862cda05dc3f517d2108c0218b55108202ec43a875b0692265c5c18b308183031c1d3804301820fd40ab81cb04fe2f8c2c6846f0bba179c05b8257207a2d5414f810717d21e4c4cb8423051209d4407410782ae029c377810b05121aba070c3310eb629a44cf828f14cd032e03280c504fe14ac163876c80cb04ec1d380c50802100c0ab81cb008601940cd819d012e032c32885c72036044c390855b01c2107c29482a1069a1f9c1d68573102e33ea070c13b074e055c0e580650336067406585c7018a194416880970802100c80d81130e42156c20f8529069a14344c782a10fce1f7c2b982c08197072c09d815700ca067416882a3074e031420183f5008622ac065827902ae04ec0e580650336169407040cb915623c4455895d19ca032a070c403008622ac0e5813b02ae01940ce82d10546066c04183a7018a0fd4222895d126e13ec60a80ca80cb0314201804300ca0d2468e85c70ab50196062813b074e03840cb8447087a1004032903d07520eac083848108e60ad45638b19034d019607081970546111c21e842302760e9c062840307ea)) (q (ReplayFast.packedGroup 6 0x3854823807b05663d4c045802d124e24b44958921084a0422045d04703d6166c00a801d1946022a03dc5bf141232e48238cbb0bb217742ed85fd0b26165432580f10b360074519807b1ea6022e59b808b131a2ca203dc5bf083201ec65782130fc20e54046800b1ce103c67e481cc81cf0b7c06ac02505ad031631b8b04814b10d4400408d843e05bc094408b92ee25ec219842511a210fc4bc40818c36176c1e0406f808622b2016cb39000b00b404682ad000a2aec0528b2b10522cdc0b5832506422ccc07981a3164d00b60468b5500b6050459a82ad0102001455d80a5165620a4045802d06021b4437f80c5042e08645898619094e0fe425583db0a760d0c7c683371c4201ba062c08d16aa016c0a08b35055a02040028abb014a2cac414808b005a0c0436a866d0cde1b2c34a8b23027206640ce8167165218640628b13094e12ac29d803f06860f82062c61907be14ec2558e4508ce09ec646408b805a0c04367872b0da21bfc36a866d0d961a54591806b132e2cec1f681ff1c76022c05886dd07f502361568005157600b40408b2316aa023459b816b01ee265c59d848b083a17bc7028b3c811b0d2419e8005010208bc59d89971662156c04640a5855a2d540a08b3507a20f3c59e8e05165500161568b5502822cd400283cf07960404595400596aa010c01980811f16001419d834700dd00165aa813d0066010c67a8005014a20a459582ad00620c04367872b16521f8c0408b231676086c11684db1b7a039c0c08b36814b0d345aa80330ac2010c3f18081027208b46de834b066a0d040e7885d16620dd41f5400596aa050459a813d000a0d3459d834106962cc422d80c4800b2d543f18033055a04cc13f8b2b105200140b389010642011c1d3400590522d540a08b3516560ab401883010d9e1cac36886ff0d961a5417580a50546010c3f18081164636f410b82291676136c67f8e4101aa130c192832107f238a400280f101e616642c285cd03a215ac35c828081ab2d5402187e31b7a08a459d82171052050459a8b2b055a00c418086d10dfe1d241798b3107f60d1421a8b36814b2d543f18033055a04f413f80a5165620a45c78ab101de03cc011804916662c9c2be8e58814b2d5402187e302822cd409e80a502ce3c2c1a0822906962cc422d8b3b018b156c6c68b36814b2d5402187e302822cd409e80a51e160d04114834b1662116c59d855b04762cda052cb55008600cc09e817f19e902065aa8043014a020406a8b288103020459e8b39091a2d540a08b35014a00cc15683d1018a010c0858b2b162e1cf42f881671676089c61c410b81022cf45aa8141166a029415683d1018a0d3459d85f108ca1d0433c856902030d2c59b40ed9fb60a9a06ac22309a5029655d8b5501021be406a8101014a063480e40a596aa050459a82ad01022cf40628895005a0f445938115014a03b42f584de82032aec5aa86f9055a04f409c8b2902d2040411a821f11a2257c66c8e9c820303dc55d82ad165205a4062808116aa050409c8b2b074a10aa07bcba116a9035655d80c5055a2d5406a8b2902d204f409c80f719b2238a07bc04301b6097206acb550df21b2414280d5044a39b206ac2ad157600b40628081112a2cf406a8b32818b02045aa80430df20ab40a0813d02722ce42428b1304ea129c0eb86c9050a2cf4599882f091a0bc42b280c51576063480e8e2b042a2cec59784d509021a240fb866104b1031601982231d4229ec64b82ee815b00dc2b04081815a02045948b5500861be4156892f042a031407b81b902160404589410b8ae6042a080c265194a0b0c0f2821081ef2d5437c80ad125e085406285ad0b72020459482ad02822cd4099813d027209fc3f08101052e056c0b18265025e16542fc87b11ee203dc41781e081ef0ee407b421191b6270a07bcb8116fa03dc5c2412f855a2d540a0801916be20ba056c08116520ab45aa813d1b4224bc05686390a5a091429a87e10522099409780c502b2073c15888451e52138a056c5b91b420204504824f0ada02b2097c8df025e208a056cb550b722ca41568141166a02b42118cb92012184c5958f85079e08441d8801906fa09940e78838815b02b45aa8b29055a050459a81390086016c59b904710ba05b41e5891511fa21b42268af884232d540a08043166236a43a8408196aa1be4099813d0b7216b4497808104221aec20f824e81032d54021892f0282089412d87e10516266c6d080b5049e18e429a82d9030605646f18b37010216d212dc22516aa010c37c85b90b5a096c497814104fe0adc12b80d72056085478d8a090a660dbc1b48da906ae33146a1885906a90ade0dc86f90b7216b412d892f027a04e410182450ada282430085e920720b6212dc0430066088c764841f0fc106365aa804301b6392c55d8da103f62d5409c827504b610b410b83e3044a109c5aa814106fa0adc01b865d03190ade44a8b55027209d4156814104fe2cac4c1838f09460fb4518869f02ce0ada216cb550086223c1568133027a050409c853112e61aec5e08fd7010e2254595842b93061cf212dc043040625cc062825a884f2cc42ad804304ea3df434544139c5612d21f6c16b033102ee6e6807f01750fae1168f5310990b2646c897313ce0afc47142c387d60b244eb82c313b90b2616482bb141d) (q (ReplayFast.packedGroup 6 0x6242de81a5009a09fc02a8345071a0e4c0ec84bd0b7a069402685b70f5a2f3a0ecc04d07ea0e3425e8393065e09fc1be81890b7a06944b1805583962ebc04b81430d6601543b14189871a194413f82cb099e13442a7830f03123f8c2578c830bc63eca05fc0bf042506de11782cd032a40ca0d9c48505b223dc16f4189836e06cc0dd8189100d031613f82d7018a3a8a0d3cb2b153a199c5964189871a3f720bfc0751b79057e29780d6825f1fec43540a3965600ac051411798523ee207bc27f0ebd005e11b80170ec100166b180f7000a045c13f85bd0b7e1e5c03d41178b5a0012083c5bd005903de6b180050b5a16f40d3807a81e31834300863c81cb265c0c88f5281c7324c595407783961a84072401f9652099456640059ac6001403b80e3003e010c13f81cf0a22046c08e87b5150a09fc3da87891661038e00280771ac6072c098813b012606246e980e317ee2ca2071ce67079102060bc815701c5007e03b8d63000a09fc00f863b0c6a18e4040818702f603c40dd830901ee046c08e813b0f6a23243158d9c81ef091c64f40f1800a02e60c380928103007c223861e803f001403b8d63008609fc08d81310276020405c85170a0e217c223801f0c96009423d8c4f0966386c57180f1062a2fdc07b40b98a2201da040c07712b609fc3f240779ac6001408380b905a2061c03b89970126046c08e81310906083203bc0050172061c1518d6304fe073c03b8927136226546e386bd18ea024c08d811d09061ed44e789a912d633aa03bc005017206546b18cb504fe192c7dd808108c60eec70d807a800b358c08b800504520b4402181cb025e192c2d885c702be01dc6928fef02fe1ad413a417f839e1f1c59a407789a61fac4cb80771d39057e48c8c7e825f18147ac8c82822f192c6b1812f0c76057c08b80e100f5045e0af82290c3204bc31c82d10bd6059c59b817f0e8a2c4455b8015167a2ce4566825d091a0f5c13a8117164d05fe002822905a2358c0e7802d0396066c0ac8f151d8a09120afc15f025f001411482d11ac6010c13f81cf1f9604bc0ec81f10c0e176c2ec817f005a08ec125824584ea24ec4a08939127e3414499423b8c6e0a3403b824e82ff001411482d11ac605fc4cb81cb08bd05fe6b1822905a209d402181cf031605fc7418b8b19da1a2c2da41f1839e010c6b1822905a2001413f812f03b2111c30d41d99f9613d4302895b04ea07c401689ff128221cc4a1893903b224ca0f8c985097607c44828b46825f156402bc95b0a06142c3b94005800a04bc6b181cf00ae26c2097c22905a204bc3a78274825f111c09740579ac626546b1800504520a8c6e386bd0d6209d4168898b0546094c3a78c5f087e26ba002cd63045225c40218881039e25ec168827f000a192c6b18229054625c40218881088e073c4bd8dc70d8a1c4c0e4827f0c36176c231897912fa0e144fe842512ed001632582a31b8e1b0c3998649123a13d4302823b12fa0e146fd8c4d0a86259c4ba84c1000a30ec02b8b108477192c281850b16321dcc4c28c45005908a61148d63090a25ca114cd630172072c1148a8f0432336427386a1042508a605c84850086073c2888347046226ec10dc68b166108461d08cd31f11041e0c88106841f21340088ee683ef1a8c45987b31482228464e87db0e1a06ac6c241ed94ee22c44858a3d1346190c27881ab161907960f08a77121610dc53241e197ea1e8c53441d184f20c420e6c131026e1f720d2c0e10ca2165413f847e81c303840d385150349069e32885ad205216f42df849d04fe164c3af8524834b0d1c32880e10b7e16b4814849d069e116419d8011069a16f413f872102261dec3b68b190a5215c42b98f9919e6214c7518b9d174e06741da8ba481c30d1c070419d99f60e42070c18f0ca2044c29680110cba1c843b68985005a100420186f501c1061624c856d091105b60b6873c80ab015400a803902f2061468341998bfa31020c6c49d0c12141c3cf848883030ea4574417790a227a44f082ab140d05ce13f8483040a2842045c02d011505be312841282d300cc0c08cf482c7142c281852482c30cd420d415f888e3a02097c1a5025e2bbc1de8af6827f04fc0d38b0b15ed056e44789ed13ce1cdc4fb413f834e058457b83bd161104be0d283bf07ae2f32094c893140a27a44c389fa82170e146b0404d809a1382084c435038632746398172820b04ec13a41018d42085207bc8ad14ce289c5318177139d01ee325807b1b3a0fd409d840301ee010c242859719a903de021813b07ea04fc15180f7005a04041be8399115609d463881ec82032cf429c8cd504ea2b340d183c5166503de5fe82a307ea2c7a03dc64b008609fc2ca85930b7e01ec31c8761130a00b407b81fb125e083c78880250016006c0af811f14fa0a7430b8b35166e2b341e5887a81ef010c325807b0c7216542c9827f0ec2261401687710b7e03dc012840f02020a8c30a8617208e13340848fc5036e225c1f78105132e127c6de86d2821309fc53e81a3001a32b45838997020b249c7ae892d07ee24a2080c105197903de021864b00f618e42ca859304fe1d844c2802d0ee216fc07b902919220fcc26680e081ef3854021808b0c2e411c26685b481173d4c4918921123a247c1528da280f716fc2c98a090bfa176c2ee8cbb1972) (ReplayFast.packedGroup 6 0x1c4030811b023a073c0e5804300ee05cc102817902f6056411a87951b423994590407780e201dc0c88061044a020401281cb02620cac0804081804a40ca03bc0610152072c0308071046a089c273819e80e30094030811b023a072c474817d032a01c403b84e702e6098c080407780c2065408d884880e3018408d88e92001019e00282d680c300140308195004a09e2030c061008609fc08d811d0262072c0e78081042a06f2030c11b023a04c40e581cf010206f4241800500ee01843598ead004a16f405f8fcd05ae396c04540618236047409881cb039e02040de848300ee02dc03080e5004a0832030c11b023a04c40e581cf010206f4002813b00ee035413f8005182201840388335138226d40338b3507ee26e2040c17b010202f205bc13b079201dc098811b023a073c0e5804304fe06f43da8005133e039435080b7033901de098811b023a073c0e5804304fe01dc0c9819502f606f43da8005034e04ec0928305067e1474196855505ae0f24314819c834f073c03b81930236047409881cb02f606f4021827f0f6a141468f40778262046c08e84e700ed064e0c9811b023a073c13f8005017a30d43da81a70846083c7b241a7824a0d1c60840bd800a05f40ab8159105a02f45d44193800a08640c983470249042e52088b514ee042c53c4027804e069a10ac7b51a3d084e15d82b911a100ae0158a9c840f0abc12241db8022093a0dbc21703b5069e10e841c82cb31dc7af40a384a200b2029c0751e1500d616b800505a9003e5ac8bcb179e0ed45db400d807a1e9401c800d050a003401c8235045e00f40058009205600d40078291190608544278043026204dc61a828b06de0da41aa400f801e00d601c8235007a06da007c035007a04ec1408039046a00343ae800f001204343fa82d9075e213c3288043026204dc61a8b8b05160ab413d8367034d003609d8281007208d411782cf001600f401a80a3040e003c32583af00a6192c002800d0016084c64185db09da05940638c34842714dc39884e880a7003c01e82810c9600e4117800b006a08d40518207075e014c1098e810a6e0f1a109c5b10425028e2f5821704ae13540518a9c850304dc098811d007a00e4007800b001204343d285bd008608d4117892f052e40ac08082571412213c14581bd06d20dc41404297846a076465b429189d613bc641428b845e0b6465b828b0b1e06f2146cc8f090225a2142c11d196d09263a382488503010c0f5827b0636312213dcf7d055a2f6a06dc2a3054103162e380c481af0c6c7ee40c5808603ec3f580db1c0209fc02980c50a56149c2a780d7082a1f82062c5b109a2133c3288c830f3a30944258d5f045e031413cc82d165100be0178aa3004e2af2133c57116c5099649882de8303208c16f818084b729dc7358a4084b33e4434d875a849f14b42958b688093004c004870500863b24024424d934e268c05289928497190c6a88e9a848f1e24128802d10e109160a48dac8477388c25b837884670cfc5984181828204e401b8e651c0a380411986230302121411bc061140d08ce19e834b090a303c2ad821f046a25f20ccc04314f506362c985170a0e09fc2978489100a066425f4125824a09fc09d8fd109ea06342c0849d046624f44a9894512ae0b942fd83a312a223342b7875e846704ec09280fb005a08a61d18053096d0636092813b01f619741d14125824a06320e8c02d072e2cc20c6c0430ffe04ec7e88e670792299c53288ad070a2cc20afc27f0ec2057a0c3cf7d1155058e193823302f6061c0de408d846a02320aac3db1c61050e1b381d081eb0f4407a41138c7a0a2474440c3918a18242b6818c817b02f43f889b0813720f41b940938b8e014e08980fb18a6015426884cf0ca214b413f8c370f3a16c42de8c83063a1e0c2af84ef00a61dbc05f8575206e072c04d81550186024c11a409b839630dc0a18e010135044e328852d19ba141413f8163022619442868555082d084e308835882c7058c3cb41f18362125c782895a83b316b407885930b2a1d82017c02f00562a420c2c5ff0c1618f2096c64f1a9103ae63881ea814f010c5fe40998e8e00b204bc7030ae204b202ac09700aa06941c9834501c20264016895312ae25342188b368133194439c8558812f01541c9834506fa194407085591d0219440708def0b920fd466e85590106050404b873916a9025e075893512a6255c05881c701a230a432040558132194413f854f00aa025c3ab8c830b621794657409781c2133c64186371686076202ac0e10ca20d1413f84d1099e02642a785bd0d560e4c1a0805506fa171c64185b10bca1e0c0c280a7012e3b845f383b30721061613f8c830f06219435582dd1ea610bc59b409981c2194413f80a9071207c42a78099030a0b042d4865118ba1c5407082368133084c0f8854f013202a41c9832f068a0d0407082290b62194413f84d107121aac31e831d1abe08de16c822c845303841c482290abe09fc070838909a2194431e87830d56088c10380530ede15e41d987af04ce27ba114c4d104fe1e3c10384f28427171c0f8c27f01c20e2432885590a4e0d147c282b5016a02a41c9837d096e00b428941d98ca209fc2968cdd049a0c74657418980ca2bac1e58bb480e301c40e6405581c219441c680550b8e1b842ac4055865e)))) (q (q (ReplayFast.packedGroup 6 0x1f60218f7d0b4e01f40058ad702360cc41b98377015a349203ec08900861004201813b02820cf42d3807d15ae365408d8dcd009d01f62d38ad700fa2ff2005c089001619740a0813b080605c4021833d0662169c56b811b17fa0a1c03e400b894230bc19e833109420d2c2df81710c7602240178009001600f401b86d31a4a04942fc861700f6329400b8f26824b022402190091dca162c0924093808601840494171811200bc44f4089805e010c2e385c30b7a126c19e8da90696381c0b8883d095a149c2968089036e08ac42a822f041238da0c3c1cb10c232520b8cc8302e20cf40178f8082e3171c700849b1c0e349419e804304fe1ff45108b8d0249051e07a8b32824b2cc408dc37d030d025e0b88175028e1c9a035c5a3012d001e079806b000e07fa08ccb4d0dd219d2085c203182d03ee017823500ed03ae0e281c91115037e0e281c110dd033613f87751881030e2a7827f0f39028e3b880f0813f364c68f408f8c4e18b42a34089966209d415340818c52345c16a404b80c20a3a01fc4a7076d00be648804b0086347c01f802f16620cb4143403f8096020419f8119007e00b401783f5144502060178b30809714540178043011e04e409e8b310a220644040403f805e00fc2a98b30807f00bc2e3823302322cc2017c09f008600bc025808f028214441be803f066e049419980650235015e3718a14807f00bc2868505013e0df43908b19005e012c01f8769011d00fe02b8043007e012c426802f0a2202241a782df0431022604f8043007e1bd4016804b005e14ec05184ff011d015e01f8043013e1bd4025884d005e015c04480bf011200b41be804301860d4c208808e8187062c5c540a386fa00b43d0804306a6104455d8a9d019a0d7a044c51102ae00d427e8b2880af012c021884d005e14141a78057178e060c10c4057805e012c04485110fc2015a044c043036a3c5c67a808e807f0df404f876d005f027c1be804311562ff4051804b013e010c4558bfd066600fc0a080c30a2e0dfc025809f00862ff4199803f02822cac19d8abb066e2cdc45580df0186127459e865f0daa19b418f85170f5e059c540802f07ea13d4151810b0e3a1afc34e8a9d044201ac04440c386660cec017833709ca09fc28e85eb018600b459e8b2b166e0f4c0c6860f0c0a32ac24485630d19027e025837d0086125c04f88ab0b8e0624199803e813f03ec0a0808e8097027c1be80430f4a145419988ab17fa09440c4802c807f1e941be803f1fb6010c5fe88ab01be00b40c7835d04a20cdc0258127033d012e455837d009603aa0cfc02f15762cac59a8b3705fa1134505418f805a0df419d834f031e075474c8fe104fa2c547c6902503dd063e1be804303a100fe3d2837d036200fc40f8fe1008602ec455403f892e3d640c7881f18361fcc2e38f57007e1f0c2d0811919063f8400286050bba180c5988f5117521fa45d3833b089a0b1c4d1419387062d6a093c0611451038629e85ed0c5d035e0e983ff1be1023e28880568103208c0f281ed1eca07dc63388fa80af0f7428a81cf00ae144404086d302ae05641fa82d7105a035c2df84848103015c0938231054634941fa80430396145428881911662067c0e784f501c2108c19b843d011e096c82088af08da354c3c3808081c3015c0e580e10335049e0218057039614542888191039e09fc39181bd1c8e064c0938baf1d2e0d2421e819d16562cd41d58cc6833f14540e580570a2206440c785150396015c0cf87c1062e10046f8419f8a1a141428881cf09ea1b4c0ab815918ae0fd4556802d03ba25144ab89530f3225420c9cfdd037a0cdc19d8e9683230d1c1a18a6f0335035e794894e80af145406b854d00c209fc1648b2900ae0b7a07cc74d01f2047c07f814281af144409284230276195407d8061008623540c8851505be2b8419b8f6301ae1bd20c8c13b0451013e0f5804f0475046602187a5023206c42d881f1031b00141648b2882330464196802d19220a1c1cd41198f4a0c144aa837d09ea25140c6894b0a423d9c08c88cd000a0a7a0c6c955065a0df427a838b12a6072467b8523126a18946768da100b20c341214189903e026a061c51b04fe06341b580c282fb010c68f406580ca06245db417b86f20cbc1bd416382c63f2a0bcc02514b9058e12e81db0d69024e09b8bb280ef004413f85c701f6024c0b180770c9a30fc4268b310a9e1e7203bc16300ee171c07d809311a200440bc8b311f0221342958c8282f30df4126417384fe16c418e41638b8e318a03bc5c704fe01dc5d7826280ef04740308077039e03ec062865100aa30f41538b30823b01847f640939ea6087c10b811d012639da08ec2911ea5046e3b68cfa804300845f041018a463d7a07ec8bf10da10a445e40e581fa018408f40d586ca0fa205fc0610f7102f602184948173073c51e4067804a019a05bc39d2029022e07080550ab502060e288b080ef16f424240719ba61ad2030c061023a01c4045806100ee02a408d811d008602dc13f87b504820202038c06100ee02a408d811d00e2399c617846f0e7e02de05c823480e304c40308077015201c40e5827f0a2a0d6405b8c0d183e30d205bc515037205641ad816280ef018405b851500c201dc04040b780ee0184040811d00c2022e732803e810308b40c8822e80ef) (q (ReplayFast.packedGroup 6 0x4861038daf12250476051817c812b239404a89e0817300bc05c405183760142060c0c102fd045601781b48097071402540bd80c202f2074c02f08ed03660178c3e817f09a408a405180a2050a05ac1cb00c234947f78127088e10f47a7802500161f42053c0350b7a072c03085c700322a0c01281cb00c21ad412e83811a49019e14c8251005a029a02bc255035900d601a80e9032e060c01781cb00ae03143f0819f016a0c6c0c84057806a10f401a8171084601840e780670b7a171c02b898301b1015e03385c7023a04840748005004a0a8c0e7837d017e0a9c0ee81eb031a07b402b864304aa054413b82e280cf00bc7a1803501d2060c0e581cf005e02d45c5842300cd03a601a842300c2073c074837d00aa1e4c10481630e72019a0b1c651022f00bc2ac40e9806a05c4328802f0396018408b8169018a03a43c981590aad045e5988035000a108c0e780bf054e07740f5843d057a06342e7847d0b0e067205fc651005e018418d852b183a0de42e386d3030d019e0168f62806b018401a885d017e068401281cf039601543288b3102c6019c2de85c70f6e1b4c153804d809a3122033c061022e00d603081cb00ce02a40cd8035004a00bc32880b5045e3cb42ac420d8182047201ac02500c2072c01a80a90336082606285c70da5045e04581a081a30e1408b80d0840b370447d41ff870a19f47dc41fd824a01bc1c28a6483f3069c189890a83ef09840ba41f18396209a0f7c25d1cfa097a088c02f07120b0411740b984fe0442021c0430171038602180e0814709fc05141ed80861c2208dc043023507ae021840681d7010c07540df8086037a02bc04300ad027e021809e83d3010c10d40fd808603f2029c04300a505fe021817e83b309fc0ec415b8086056a094c04302510676021819c82d3010c0b441dd808611b2065c0430195076e02181fc83ab010c785410384fe040a0e9c27f07e1074613f8856837f010c65641bd808633ea0dcc27f081906de0218b14836b09fc3cb41b380861bc20d8c27f0f9d069e02186a2834b09fc3b9419f808633d20c8c0431e2d063e13f852e831b010c457418b808636f2064c043019106260218892804709fc01141858086220a0c0c043113905d602188a082c3010c45a415f808622da0aec04310d9051602188a2827f010c4534135808621a2097c043115104463288780806300c40888c430da2337c1818bd6820f14fc0924011820e110400281070c9a00440178345087630fc59882a708da33ec0978809115d041e017810718a23e14017810718a209fc3ba41078b7a00bc02a81a510623eea06dcb3100aa112c63380db020e319a05cc0b91169036e211804f03c902e601780110ca202e45988f7d187e101a05cc37d071a0e4c53b80b914da1e2c1fb8a688173297c095840114d2036c633805b023a2fd2025c1c70172012a092c9f7026a243409f812514e904d609f8a75147e31843628681039204d4151802f14ce059c2198ce71e720fdc1be8a6b0086405445589f71012043c38f81e914e205d451581451a22344c041800b137d04fe51f81cf121a299c82389f7101210e45384135826a24340e78a7513ee049651f8c610d7e1cec09281cf14ea299c15e82390ba20094515413593ee2ca415d8a3e824b001453c410791962582070c86b070a243206dc1c71afe2d6a031c46909f6018a056c02f0ab9028621e804e812b070415482e6811300bc2ad40718086223a027c0611db9012e0df81c511f500f61e683fa806f04dc00cc0191c3600bc00580191c2200dc311804b0276018482389b3007a058468a403d805e188c06d8b28806f0064030800b005e384409d803713663eec0258bdf208e345201bce1b0031006e256865c8033002c8238043006e0e6c19480190b8e288425680ad06f50066021800b208e00dc1cd801906520a1c00d802d127a0ca4143802d0016411c13f82750b7e16b459a80a310b22ec201bc0190016411c02180371662169c68f8bfd04ea013c08340378016411c02189ea803700bc00c800b208e010c0468341003e169a00cc03d0016411c00c801b005e171409a82db006e02243d7802500e21f2c72f825e8113186c0fc8622806f002c59b401b8b7e00660218019094215cc0178a7d199a38545a9801b004a057c50485dd05120a4c1168180803302240058043005e068c09f80370016411c0218a6514ce19140d1901505b609fc62586b508f611cc012885706261ebc00c8b31122e0e1445e88c31146226c45d8d5304963aac2ce86c701c10226129800b208e09fc1be8089012a33340178c4b0d6a0b6c0d1847b08e6009480a813f10ae299c53280190f5e319418989fd148e1a5c506409580160cfc1a080891c8e3c5404640898086002c82380ad07360da41a0833f121207e4046400b867a002c044802504ba398412f40899efa05c40058089005e010c03e80950bf2097c198834b11ee33241238b30812b3df40b8800b007a00bc021834b0b4e0eb40d9407d82e2002c044834b02ba16cc2df802f014201ec3088f15059e391c12e825f012a006c2408256807b00f4072400b84fe002c092807d0ca200bc0448558824b16b42dc84a1030a15b475686b3091101f619e807c815b010c01bc1b91a4a00dc67a407d8016010c03e80611662381c025874d02360cc4237901505ed) (ReplayFast.packedGroup 6 0x31846848a2d14ba015a051c0a3014e08340f040a78146108c225812703c9028e0b08095070a1c1a04fc9a7012a19140b08385038e112c41b88331482319415188df0116048c4e8400d805e0032008c01103f9027600881f680cf0044033409b8022038204ac0110249006e008801a806f004401b401980220062049c01101bd02360088a668117004404f408980222692040c01102b501f6008839880f700440ed407980221512028c011027d00e60088a54801f01e4598400380f600bc001803900c204ec2de81391816039407f80511aae2a6c59a800f165600ac17f86cb0de6332a028ce110006018460580ff039a01ec017813b00220494028800f06a22cc41b680dc80f700bc00185bd068a003659880691675000e7088003157616f4017813902762cac59d8f730d962cd432b8b39153a2cb403e81550615000e2de802f153604e403d8b3b001a2cc403c8ac9155e000c5dc400d82760184098813701f20034030801707b901f67fc8b3280f701842d68131026e00bc10b8997043e1aec07882de80f30044083407780220d0459883351fb6019a034c011020e2ce2020c53f167500a625380410052132202ac8f703dd013600883c2808f00440be40138102004632880110026045a00ac017070d004e008808906fa160c009894512a61e2c1fa811501b5004e00887390059004602384d1002201342c1854f16620a9c2e385bd0a4e14b4267802f01f61ce459a80131d2200542c88ab900f2083c00681b91869005659e8b1304ea2b345968ee9028d004e2c18b31167a2cd415385270a5a18ec008802f0026005402a8b1304ea2b341468ee900f62ccc07a820f1e9a211a02ac015002600245988583002200bc2c88ab9041e3c6c08f404d809a0b4c03b404d8b8e01f40618011018a00bc026823502e602d416c404d80220442023c65101b1010e05780d28023004402a8b31008e022c7008f7d028204e42de8042808f00440198069008e0132008c08b0b8e0042021c983037900d659d8b290be22cf2008c0110086023404585bd005e2cf401a834b166e17bc59d4035811616f459e8b35002200bc29d89c5165600ac17f83cd0d9e1cac01a82df042e088c59d85ef1c7238ec59b83391725010e0218a40811b022c053801113bd01f632880ac80f301e4064407b99861c5472b403d9d5e1bf401e406ba08e194c21080d52041011600b8ad0804f0fd4002802f00420a8c00b864b129e238c4fa84230852186c2ed89f280430084201802107ea001400b864b005e132c43186230bba03a4211807d080204ec0fc85cb04b2299c532864508a21c2c38b86b10d8e009c04a89e8804f0ba409040218c96005c0178863013a17742eb89b30bb2074c2658005004e1d3470d8a4b16d6405454f8e0d0cc600840224027805e188c0138983090a27ba013c33d093628847ca8331013612140f440178c96165400b802700f616ec01780930c42040c2ed84b100d628cc0078e1b1f6a023203dc5bf00f6009c00b8595005e028c300808d0dde0192051c027005e192c3108093812602e42d6811c8127009c823407b8172009c00b864b006e00bc2df85ad00f6024c31085db0782003a049c5ad03b2028c0068092810304f400c40278b26165401380f7031e046c59884410785009e2ff8a08802f050c50480cb0846411c2ca8593031e00bc0a1864b0196108c31082a3002e03dc53389cf0a3e033400285810bd607e47ad8a650c8a04a404082e7020206bc0ae86c50d7a122c0588a5b0ce231d406980270479020615184230852343467e8d310d8a1af424586eb18ea054407e815f06c2359c18c86e5042e02020a8cd0d0d821aa40588a5b02d609ca094c5930b2a03dc5338a650196108c00b89cf031e00142f581450f56290c11f8b4d1d0a0c64183801d11fd032e2c98595002e03dc53389cf031e147c00285eb025205447ca81f91eb6299463280cb047e191433587bf19e2340c5218b4d1d0a122c63584d9094a1ca42804151800a241a094c5930b2a03dc5338017139e063c0668005054604a40ae878d0f2223f448881c502a2191c15c82130706048c6ee89148247048c22941298546164c2ca801701ee299c4e7818f019a001415d82c510221bdc40a8145148626541c18ddd02522992066c1430b261654002864b11ca27a406682a3057e0aa44bb89e102d200bc31084231bba058a0b4c63d0536082c0d2416394061f5c3e98189031e005c07b8845139e299c094c1230f7d03364f4800511ca07040c481430b26165432585eb1f2a00bc50180b914ce06cc69d8d0d084610a436286bd0d86188450086eb18ea1ccc066863d0146147c00b89fb02523d7c35289cf169a021c24586e5191103362d18323034902e62c9859501ee033405c41438bfe050c0b190471405058e0a189e9000a23942ee89e10552176c5008189085234ec0748a6682871774002814302a21bda0a1c00502c607e40a186b10d7a1adc38985db01d2299c5328d0b028a1eac33a41638bfe411a0a1c5db0bba172c002814302431bdc50e81211419050e00285ff208e07e42ed85fd0bba18042e585bd01d2299c532864505d21b1435e87130d62050c47281b3202228020a1c1f90286054615282bb11e9050e3228bab0286114c29f8bee8287191407e83850286048450c842911d9050e47a9011145d))) (q (ReplayFast.packedGroup 6 0x11451d400782ea012c01d80790066011c0fc8007107e114438586e7128a0004021803910422074481804914a2293400f8a4f003a0c1c742859b1b42291200fc711184e009c399870b0e020804204801f011e174c26e84c50986008c1764043800e28ec02388fb0b9e00ec03c8033008e07e4003883f08a21c3439d8042809700cc04e4047806602740b38007007601e44a2800102ea0254405880d0096264c02b8a8114763ee42e7870b0e2231ac3588c271396009c598804d0a6e031c0278047010e34cc0fd8a1b14ba0a0a027c175012a3ee43858701009603440d58ce3073a009480a8a1b146e360451c40478356053c0a681ff00be196a003c03b00662514000804702ea264c00481c700f2027404a845518d6272c386867f0e161ac402b880d1016017402f88fb000e022c50d4007886a115c17c87551bbe001c084404980f200e409789cd1f720e1414a4047808e23ec019809d009200ec03c81c708aa1c4461380cf01060282024c0470002061409a800982b202a421e8008808f05d4019809d0066069c01d807908aa1c4461380d3035628dc0b38079001e23540064043946e17dc007403b806628f2011c39f084a19d43888c27004e1ccc38587010c8a2d6c6bd81191f7a017c03680230402102c0a6865a8067025451b90471f2a027c31f81cf11f605d402584391476173c0a584a9001f279c0078f9513f201c404a807d006607140e7904711c623542118eab02ca1b1427c86710dd631b40ef808513da1484059819306c61c9467e4033806600ec04a80ed00e2003c32383fd0d8227b435683e500b607cc03589f11bb2276201dc1df001d00ce00781df0101003e0198189001e279c4fa8033012a273c01d8a070cd20ff201dc9e7007600cc04a89f50042358c15188e5008e34ea007c9e70086108c01d8033008e23946b1800e808f00cc04a89f5005e35142148a07008a2802007c00f1e51010e4fa809513ce34ec1518021054600ec019802f045a080c0bb403b806600044bb4033807600044b989f5086200cc02b8d6311c500ee03e84e313e900ce4fa81c3012a01f421989fd0e2e1b1c63089e6804f0174021402389ae173c2e98676803f0e7c0d4400f8152013a006c10f08c100260308fea8003009c0118047001e0004200800c8003085c0178b3b0012023427d8023000200cc2438075001e0fd403f8e771e2201ec23c84710802316c2d5834503a10036063853700b205ea004c0230066007c0078001015e085c0068f910eb60d140cc804900120f9c05d8046801b007c00780af0b7601241088401001e16ec02480010066121c133832f001900ce0078403001e00cc2dd801f165602bc566803b07aa2cdc024c345001900ee00783f5011a021c0378a650df6273a019c02f00662ce40578b3b159a007c5958b3d07b2124c071808d015a14fc6238b310d960d1419786d7166e2c8c5938b2f1b36146459940338b8e003a011c403001d007e01d8c2100ed003e053800f0066085c0008049026604f4039802301de02ac0cb8167005e2cec0578b35166e2b341e5801f167a02e424883211655007e10b80a7005e2cd4000800f006604cc09e80730156065c59b80af159a0f2c024802301de059c2de803100262caa007c217014e00bc59d80af003e16f459c800100a60834369800e80a7029c00f85bd00160cd41a08fd100ce2cc200fc217014e000410680af0da6007c19a834106962cdc7e8815301621eba00fc01f042e029c01780af1676349410681b7166a2a7459e8b2b1306014c59c849101c60c0436581bf00c637ac54f8b1280c72cec04684f705d61244057874704922c4c56689cf03ae1fdc0f38b270e361c62029c4c10132018a00fc01f015e085c00080a716de09d41068053130627ba00fc5bd1672000405780a7041a1b4c10b8053005e2cec007c00f065e0d140a9806506fa028c09680908003007c5988001005e2cec2de8068803f00bc10f8f5300ea02bc10b801f0182062c019832f0396073c1a2882710ba055c023856102dd007e05a80af0da607c405a802f043e085c1a08001015e16f456681bf068a019405f8a7d003d02fe4148b29165605b459b4001816a00bc10f8f5300ea02bc10b8001017e00ec0ea81cb036102fe057802f090a2b345958035162e2cf2000c0af090a02d4017821f1ea601d45668b3b042e062c0b380b901c6260c0008c430da20c0c59540b99c0201da05ac0b5005e028c59d40b5816a02bc10b80051bc2005c24283f5136d02d6010802f043e0d14017821f068202bc2df84851f2208da057c217017a009e0178026815b023427d80be804f009c00b80ac804f029c10b80ad000a0084201802705aa029c6648104815b087c10b80e6814f085c05680e7015a029c10b80af165602c601780050c96002c13240af815a00bc59d80a7167a12444cb8b35000a17ac10b83cd170e0c04368872f0b12159c72a8b26814f029c056c02f043d029e10b801701cd028e04f84fb012901ae201812b00d6035a04fca4102c202541fe86c50d02015c53b81cf121e411c4fc843914d20bd4539408799da011a02bc05702c202541c281c707ea2d9438b86c718c2290202bc161012a0e1402b8087148205e4632408782c2028c02d809500ae30ac4878087013d015e051805b142e02543228161070a078452089f9004a) (q (ReplayFast.packedGroup 5 0x16f459e80071656171c59a83cd0019000e00980110002005c007802f16720104002810d003204ec0018061006e006c00440118002004c54e802f16762ce42458017000a009417486c10d5a2b3400f801503c6166c6ec801d0021004e0008017000a009417486c10d2204e45668141166a016c0178b3b1672122c0098b2b01c60f3c18086cd0cb20084011400b9f2a073c007800b0dda2ca2005c00b05bd009600580ea8037002c1094019801602f200bc00b0111005600589808023002c4d0400d933e002e0068003001616f4006400b801a005c04f80950b022b3459c8011166a0014007802f057a01045948b311ca21b04354826f01e6005400580190682004c59b9047024e006a00acacd1656038c1e78475014a00c2008c5bf001b003409d810d005e025459d8217167a2cd42488139153a00440038b2b079a0bec01586d5004a19b42f785f119c200d40ca8475000a07247288c650d8a026c34080968023003409c813b166a2cf4017809516720104598801108460cf459583cd005611d463380048023003409d802f16760054670809e801b00bc59d8b3d042e003400385c71656038c4c18b35004a17bc23a844b146e0044633400d801e2cf45668275005e2cec248802700ee004c006801f1539009e0078b3d159a09ac04a802f1672010413a81a316660f140138b35000a2cec24882171656038c012832508ea3514037402787ea100c29c40258e9211ac3464023805a00fc589402183c6166c0fa8e0f1659007e59c802d00522c4a004cb3b1576002459a8b2b153a2cf43608f73007a0f3435486d118ce09b439785671ce5006e21182d91bce1eba00cc01710b10036017805480130b847288092800f16f470d800f090a001c2d885c30b8e126c00d8e690225001e0078e1b04e9001651b803b02ea001c0028009012a10941fb86750e161c04006809f11f628e405b8f44801b00ec0ba80070012025421286750e161c041fb8025001a175450d400d873a405451c4009812a00040068019132a00245244019801a28ec0e5801900c2001c1fa843d00c9003601d800500ae00ec0ba8385038e001403c8007128a0004006870f0e1a31ac354867f146e10c40e38993147623ec4e5801f11be286c2e882f907a2322a00fca5902160a8c129800f0b0e043c138400d870a19d464e843111f9001601d803300020084002801f030a04d4167800f0302052404e80510c8a0084151800d0289007e00f8005007600cc20281f90f5628dc00780210546025433a870d0cfe0812003c033013a00cc0038021000a07e401d802311f610a422782a30e1a19fc0078dc1146d008e003801f805e) (ReplayFast.packedGroup 0 0x580010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21630 : (runProg 6 (evenMask 217) (s21630,get4 s21630 0) p21630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h76 h82 h88 h90 h92 h100 h102 h106 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u76 Z1430 76) 92) 124)
  have u96 := (R u124 (R u92 (R u76 Z1439 76) 92) 124)
  have u84 := (R u124 (R u92 (R u76 Z1440 76) 92) 124)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6177 u18 18) u24 24) u82 82) u88 88)
  have u95 := (R (R (R (R Z6178 u18 18) u24 24) u82 82) u88 88)
  have u47 := (R (R (R (R Z6179 u18 18) u24 24) u82 82) u88 88)
  have u111 := (R (R (R (R Z6180 u18 18) u24 24) u82 82) u88 88)
  have good : Claims4 f s21630 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4490,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1048,(R (R Z5567 u90 90) u106 106),Z1048,Z1048⟩,⟨(R u124 (R u76 Z2278 76) 124),Z7833,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,Z3210⟩,⟨⟨Z244,(R Z4785 u90 90),Z244,Z244⟩,⟨(R Z1470 u31 31),Z5834,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2534 113),Z3456⟩,⟨⟨(R u65 Z446 65),(R Z5144 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1736 u36 36),Z7131,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2778 u38 38),Z3733⟩,⟨⟨Z706,(R (R (R Z5342 u36 36) u91 91) u100 100),Z706,Z706⟩,⟨Z2039,(R (R Z7311 u24 24) u88 88),Z2039,Z2039⟩,Z2965,(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4551 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5659 u96 96),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,(R Z2347 u111 111),Z3227⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1499 u95 95),(R (R Z6753 u18 18) u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2575 113),Z3538⟩,⟨⟨Z512,(R Z5196 u84 84),Z512,Z512⟩,⟨(R u102 Z1900 102),(R (R Z7187 u18 18) u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z2814 63),Z3774⟩,⟨⟨Z722,(R (R Z5376 u36 36) u100 100),Z722,Z722⟩,⟨Z2107,(R (R Z7514 u24 24) u88 88),Z2107,Z2107⟩,(R u127 (R u124 Z3049 124) 127),(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4634,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R (R Z5716 u36 36) u96 96) u100 100),Z1167,Z1167⟩,(R u102 Z2388 102),(R u63 Z3267 63)⟩,⟨⟨(R u79 Z341 79),(R Z4886 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1515,(R (R Z6932 u24 24) u88 88),Z1515,Z1515⟩,Z2647,Z3616⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z5231 u84 84) u90 90),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u102 Z1963 102),(R (R Z7217 u18 18) u82 82),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z2881 u24 24),Z3848⟩,⟨⟨(R u15 Z761 15),Z5414,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2144,(R (R Z7547 u24 24) u88 88),Z2144,Z2144⟩,(R u124 Z3114 124),Z4290⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4710,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1285 u90 90) u91 91),(R (R (R Z5768 u36 36) u100 100) u106 106),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,(R Z2505 u111 111),Z3326⟩,⟨⟨Z397,(R (R Z5104 u90 90) u96 96),Z397,Z397⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),Z7058,(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,(R u113 Z2727 113),Z3663⟩,⟨⟨(R u79 Z659 79),(R (R Z5295 u84 84) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2001 u47 47),(R (R Z7256 u18 18) u82 82),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R Z2911 u88 88),Z3955⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5525 u90 90) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2210 u47 47),Z7692,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u127 Z3163 127),(R Z4410 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1057,(R Z5581 u90 90),Z1057,Z1057⟩,(R Z2317 u47 47),Z3214⟩,⟨⟨(R Z269 u38 38),(R Z4792 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1480,(R Z5849 u106 106),Z1480,Z1480⟩,(R u113 Z2540 113),Z3464⟩,⟨⟨(R u65 Z452 65),(R (R Z5152 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1788 u36 36),Z7158,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u102 Z2789 102),Z3756⟩,⟨⟨Z710,(R (R Z5353 u36 36) u100 100),Z710,Z710⟩,⟨(R (R Z2053 u36 36) u38 38),Z7349,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R Z2986 u60 60),(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4568 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1122,(R (R Z5668 u36 36) u100 100),Z1122,Z1122⟩,Z2352,(R u63 Z3234 63)⟩,⟨⟨(R u102 Z293 102),(R Z4858 u96 96),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1503,(R (R Z6763 u18 18) u82 82),Z1503,Z1503⟩,(R u49 Z2608 49),Z3566⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5202 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u102 Z1951 102),(R (R (R (R Z7204 u18 18) u24 24) u82 82) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z2837 127),Z3811⟩,⟨⟨(R u15 Z731 15),(R Z5390 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2130 u106 106),(R (R Z7518 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u124 Z3099 124),(R (R Z4226 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4652 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5733 u96 96) u106 106),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R Z2397 u106 106),(R u63 Z3274 63)⟩,⟨⟨Z349,Z4900,Z349,Z349⟩,⟨Z1519,(R (R Z6956 u24 24) u88 88),Z1519,Z1519⟩,(R (R Z2671 u36 36) u60 60),Z3620⟩,⟨⟨(R u15 Z621 15),(R (R Z5265 u84 84) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1967 102),(R (R Z7223 u18 18) u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z2885 u24 24),Z3868⟩,⟨⟨(R u15 Z768 15),(R Z5430 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2148,(R (R Z7552 u24 24) u88 88),Z2148,Z2148⟩,(R u124 Z3118 124),(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4757 u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1298,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1298,Z1298⟩,(R u49 Z2515 49),Z3373⟩,⟨⟨(R Z403 u88 88),(R Z5114 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R Z7084 u24 24) u88 88),(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,(R u113 Z2738 113),Z3684⟩,⟨⟨Z688,(R (R Z5317 u36 36) u100 100),Z688,Z688⟩,⟨Z2013,(R (R Z7277 u18 18) u82 82),Z2013,Z2013⟩,(R u49 Z2932 49),Z4002⟩,⟨⟨Z941,(R (R (R Z5535 u90 90) u96 96) u106 106),Z941,Z941⟩,⟨Z2229,Z7722,Z2229,Z2229⟩,Z3175,(R (R (R Z4430 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4525 u96 96) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,(R (R (R Z5609 u36 36) u91 91) u100 100),Z1072,Z1072⟩,Z2327,Z3219⟩,⟨⟨Z276,(R Z4818 u90 90),Z276,Z276⟩,⟨Z1490,(R (R Z6714 u18 18) u82 82),Z1490,Z1490⟩,(R u49 Z2546 49),Z3510⟩,⟨⟨(R Z481 u12 12),(R Z5165 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1813 u100 100),Z7169,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u102 Z2793 102),Z3761⟩,⟨⟨Z714,Z5362,Z714,Z714⟩,⟨Z2066,(R (R Z7400 u24 24) u88 88),Z2066,Z2066⟩,(R Z2991 u60 60),(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4580 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u88 88),(R Z5692 u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,Z2360,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4864 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1507,Z6842,Z1507,Z1507⟩,(R u113 Z2623 113),Z3589⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z5207 u84 84),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u102 Z1955 102),(R (R (R (R Z7208 u18 18) u24 24) u82 82) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z2847 127),Z3826⟩,⟨⟨(R u79 Z742 79),(R Z5399 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2135,(R (R Z7524 u24 24) u88 88),Z2135,Z2135⟩,(R u124 (R u92 Z3106 92) 124),(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4670 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1181 u95 95),(R Z5746 u96 96),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R Z2477 u47 47),(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R Z377 u24 24),(R (R Z5078 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1536,(R (R Z7042 u18 18) u82 82),Z1536,Z1536⟩,(R u124 Z2684 124),Z3637⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1971 102),(R (R Z7243 u18 18) u82 82),(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z2896,Z3878⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5472 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2152,(R (R Z7560 u24 24) u88 88),Z2152,Z2152⟩,(R u63 Z3128 63),(R (R (R Z4382 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4768 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1313 u18 18),(R (R Z5780 u36 36) u100 100),(R Z1313 u18 18),(R Z1313 u18 18)⟩,(R u113 Z2526 113),Z3397⟩,⟨⟨(R u1 Z411 1),(R Z5127 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7090 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2745 113),Z3691⟩,⟨⟨Z694,(R (R Z5329 u90 90) u96 96),Z694,Z694⟩,⟨Z2022,(R (R Z7286 u18 18) u82 82),Z2022,Z2022⟩,(R u113 Z2946 113),(R Z4022 u106 106)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5545 u36 36) u90 90) u100 100),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z2240 u111 111),Z7729,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3195,(R Z4450 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4534 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1084,(R (R Z5633 u91 91) u106 106),Z1084,Z1084⟩,Z2341,Z3223⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4828 u36 36) u91 91) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1494 u95 95),Z6742,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 Z2569 113),Z3524⟩,⟨⟨(R Z485 u12 12),(R Z5177 u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1871,(R (R Z7179 u18 18) u82 82),Z1871,Z1871⟩,(R u102 Z2798 102),Z3765⟩,⟨⟨Z718,(R Z5369 u96 96),Z718,Z718⟩,⟨Z2076,(R (R Z7490 u24 24) u88 88),Z2076,Z2076⟩,(R u63 Z3030 63),Z4176⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4588 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,(R (R (R Z5711 u36 36) u96 96) u100 100),Z1142,Z1142⟩,(R u102 Z2376 102),(R u127 Z3254 127)⟩,⟨⟨(R u79 Z331 79),Z4882,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1511,(R (R Z6887 u24 24) u88 88),Z1511,Z1511⟩,(R u113 Z2634 113),Z3596⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z5223 u84 84) u90 90),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u102 Z1959 102),(R (R (R (R Z7212 u18 18) u24 24) u82 82) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z2855,Z3832⟩,⟨⟨(R u79 Z748 79),Z5407,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2140,(R (R Z7528 u24 24) u88 88),Z2140,Z2140⟩,(R u124 (R u92 Z3110 92) 124),(R (R Z4274 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,Z4690,Z139,Z139⟩,⟨Z1260,(R (R Z5763 u36 36) u100 100),Z1260,Z1260⟩,(R Z2501 u111 111),Z3320⟩,⟨⟨Z383,Z5087,Z383,Z383⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z7048 u18 18) u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u49 Z2706 49),Z3644⟩,⟨⟨(R u79 Z648 79),(R (R Z5285 u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1975 102),(R (R Z7251 u18 18) u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2907 u88 88),Z3882⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z5511 u36 36) u90 90) u91 91) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2156,(R (R Z7566 u24 24) u88 88),Z2156,Z2156⟩,(R u127 Z3152 127),(R (R Z4396 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4776 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5787 u36 36) u100 100),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,(R u113 Z2530 113),Z3418⟩,⟨⟨(R u65 Z434 65),Z5137,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7118,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2764,Z3719⟩,⟨⟨Z702,(R Z5335 u90 90),Z702,Z702⟩,⟨(R Z2028 u111 111),(R (R Z7292 u18 18) u82 82),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u113 Z2955 113),Z4038⟩,⟨⟨(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z5550 u36 36) u90 90) u100 100),(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z996 u18 18) u24 24) u28 28)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z7758,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,Z3201,(R Z4470 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4494,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1051,(R (R Z5568 u90 90) u106 106),Z1051,Z1051⟩,⟨(R u124 (R u76 Z2287 76) 124),Z7836,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,Z3211⟩,⟨⟨Z247,(R Z4788 u96 96),Z247,Z247⟩,⟨(R Z1471 u31 31),Z5836,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u113 Z2536 113),Z3458⟩,⟨⟨(R u65 Z447 65),(R Z5147 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1737 u38 38),Z7132,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2781,Z3735⟩,⟨⟨Z707,(R (R Z5345 u91 91) u106 106),Z707,Z707⟩,⟨Z2040,(R (R Z7312 u24 24) u88 88),Z2040,Z2040⟩,Z2971,(R Z4138 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4560 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,(R Z5662 u96 96),Z1110,Z1110⟩,Z2348,Z3228⟩,⟨⟨(R u102 Z289 102),(R (R Z4852 u96 96) u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1500,(R (R Z6754 u18 18) u82 82),Z1500,Z1500⟩,(R Z2593 u82 82),Z3539⟩,⟨⟨(R u15 Z524 15),(R (R Z5197 u84 84) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u102 Z1905 102),(R (R (R (R Z7188 u18 18) u24 24) u82 82) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z2815 63),Z3794⟩,⟨⟨Z723,(R (R Z5378 u36 36) u100 100),Z723,Z723⟩,⟨Z2108,(R (R Z7515 u24 24) u88 88),Z2108,Z2108⟩,(R u127 (R u124 Z3050 124) 127),(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4638,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1168,(R (R Z5725 u96 96) u106 106),Z1168,Z1168⟩,(R u102 Z2389 102),(R u63 Z3268 63)⟩,⟨⟨(R u79 Z343 79),(R Z4888 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1516,(R (R Z6948 u24 24) u88 88),Z1516,Z1516⟩,Z2654,Z3617⟩,⟨⟨(R u76 Z613 76),(R (R Z5232 u84 84) u90 90),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u102 Z1964 102),(R (R Z7218 u18 18) u82 82),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R Z2882 u24 24),Z3854⟩,⟨⟨(R u15 Z762 15),(R (R Z5420 u90 90) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2145,(R (R Z7548 u24 24) u88 88),Z2145,Z2145⟩,(R u124 (R u92 Z3115 92) 124),Z4294⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4718,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1286 u90 90),(R (R (R Z5769 u36 36) u100 100) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u49 Z2509 49),Z3352⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),Z7062,(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,(R u113 Z2731 113),Z3665⟩,⟨⟨(R u79 Z660 79),(R (R Z5297 u84 84) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2002 u47 47),(R (R Z7263 u18 18) u82 82),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z2912,(R Z3982 u84 84)⟩,⟨⟨Z917,(R Z5528 u90 90),Z917,Z917⟩,⟨(R Z2211 u47 47),Z7696,(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u127 Z3164 127),(R Z4418 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4513 u36 36) u96 96) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1058,(R Z5583 u90 90),Z1058,Z1058⟩,(R Z2318 u47 47),Z3215⟩,⟨⟨(R Z270 u38 38),Z4795,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1481,(R Z5851 u106 106),Z1481,Z1481⟩,(R u49 Z2542 49),Z3465⟩,⟨⟨Z455,(R (R Z5153 u36 36) u100 100),Z455,Z455⟩,⟨(R Z1789 u36 36),Z7159,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2790,Z3758⟩,⟨⟨Z711,(R Z5356 u106 106),Z711,Z711⟩,⟨(R u102 Z2058 102),Z7356,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R Z2988 u60 60),(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4570 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5669 u36 36) u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,Z2354,(R u63 Z3237 63)⟩,⟨⟨Z294,(R (R Z4860 u36 36) u100 100),Z294,Z294⟩,⟨Z1504,(R (R Z6779 u24 24) u88 88),Z1504,Z1504⟩,(R u49 Z2610 49),Z3572⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5203 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u102 Z1952 102),(R (R (R (R Z7205 u18 18) u24 24) u82 82) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u127 Z2840 127),Z3813⟩,⟨⟨(R u15 Z732 15),Z5393,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2131 u106 106),(R (R Z7519 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u124 Z3100 124),(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4654 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5734 u96 96) u106 106),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,Z2454,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨Z353,Z4902,Z353,Z353⟩,⟨Z1520,(R (R Z7037 u18 18) u82 82),Z1520,Z1520⟩,(R (R Z2672 u36 36) u60 60),Z3632⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1968 102),(R (R Z7224 u18 18) u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2886,Z3873⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5454 u36 36) u96 96) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2149,(R (R Z7553 u24 24) u88 88),Z2149,Z2149⟩,Z3124,(R (R Z4332 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4758 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1307,(R (R Z5776 u36 36) u100 100),Z1307,Z1307⟩,(R u49 Z2518 49),Z3375⟩,⟨⟨(R Z404 u88 88),(R (R Z5116 u91 91) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7085 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2739 113),Z3686⟩,⟨⟨Z689,(R Z5320 u106 106),Z689,Z689⟩,⟨Z2015,(R (R Z7278 u18 18) u82 82),Z2015,Z2015⟩,Z2935,(R (R Z4010 u36 36) u100 100)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5538 u90 90) u96 96),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2236 u111 111),Z7723,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3177,(R (R (R Z4432 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4526 u96 96) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1074,(R (R (R (R Z5610 u36 36) u91 91) u100 100) u106 106),Z1074,Z1074⟩,Z2329,Z3220⟩,⟨⟨(R u102 Z277 102),(R (R Z4819 u90 90) u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1491,(R (R Z6731 u18 18) u82 82),Z1491,Z1491⟩,(R u49 Z2547 49),Z3512⟩,⟨⟨(R Z482 u12 12),(R Z5173 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1814 u100 100),(R (R (R (R Z7174 u18 18) u24 24) u82 82) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2794,Z3762⟩,⟨⟨Z715,(R (R (R Z5363 u36 36) u96 96) u100 100),Z715,Z715⟩,⟨(R u102 Z2070 102),(R (R Z7403 u24 24) u88 88),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u124 Z2992 124),(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4585 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1127 u82 82),Z5704,(R Z1127 u82 82),(R Z1127 u82 82)⟩,Z2361,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z4865 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1508,Z6847,Z1508,Z1508⟩,(R u113 Z2624 113),Z3591⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z5208 u84 84) u90 90),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u102 Z1956 102),(R (R (R (R Z7209 u18 18) u24 24) u82 82) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z2849 127),Z3829⟩,⟨⟨(R u79 Z743 79),(R Z5400 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2137,(R (R Z7525 u24 24) u88 88),Z2137,Z2137⟩,(R u124 (R u92 Z3107 92) 124),(R Z4262 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4672 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R Z5749 u96 96),Z1235,Z1235⟩,(R Z2478 u47 47),(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R Z378 u24 24),(R Z5081 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1546,(R (R Z7043 u18 18) u82 82),Z1546,Z1546⟩,(R (R Z2696 u84 84) u100 100),Z3639⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1972 102),(R (R Z7244 u18 18) u82 82),(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2897,Z3879⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5481 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2153,(R (R Z7562 u24 24) u88 88),Z2153,Z2153⟩,(R u63 Z3136 63),(R (R Z4393 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4770 u84 84) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1314 u18 18) u28 28),(R (R Z5782 u36 36) u100 100),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,(R u113 Z2527 113),Z3399⟩,⟨⟨(R u1 Z414 1),(R (R Z5128 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7091 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2750,Z3697⟩,⟨⟨Z695,(R (R (R Z5330 u36 36) u90 90) u100 100),Z695,Z695⟩,⟨(R Z2024 u111 111),(R (R Z7289 u18 18) u82 82),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u113 Z2947 113),Z4026⟩,⟨⟨Z980,(R (R (R Z5546 u36 36) u90 90) u100 100),Z980,Z980⟩,⟨(R Z2241 u111 111),Z7754,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3196,(R Z4454 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4538 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1085,(R (R (R Z5653 u36 36) u96 96) u100 100),Z1085,Z1085⟩,(R Z2342 u111 111),Z3224⟩,⟨⟨Z285,(R (R Z4831 u91 91) u106 106),Z285,Z285⟩,⟨(R Z1495 u95 95),Z6747,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u113 Z2570 113),Z3525⟩,⟨⟨(R u76 Z486 76),Z5187,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1894 u38 38),(R (R Z7181 u18 18) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u102 Z2799 102),Z3769⟩,⟨⟨Z719,(R Z5372 u96 96),Z719,Z719⟩,⟨(R Z2081 u100 100),(R (R Z7497 u24 24) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u63 Z3031 63),Z4186⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4622 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R (R Z5712 u36 36) u96 96) u100 100),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,(R u102 Z2382 102),(R u127 Z3257 127)⟩,⟨⟨(R u79 Z334 79),(R Z4883 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1512,(R (R (R (R Z6903 u18 18) u24 24) u82 82) u88 88),Z1512,Z1512⟩,(R u113 Z2635 113),Z3613⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u102 Z1960 102),(R (R (R (R Z7213 u18 18) u24 24) u82 82) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2859,Z3841⟩,⟨⟨(R u79 Z751 79),Z5408,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2141,(R (R Z7530 u24 24) u88 88),Z2141,Z2141⟩,(R u124 Z3111 124),(R (R Z4276 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,Z4692,Z141,Z141⟩,⟨Z1280,(R (R Z5764 u36 36) u100 100),Z1280,Z1280⟩,(R Z2502 u111 111),Z3321⟩,⟨⟨Z386,(R Z5088 u90 90),Z386,Z386⟩,⟨(R Z1550 u96 96),(R (R Z7050 u18 18) u82 82),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u49 Z2707 49),Z3647⟩,⟨⟨(R u79 Z656 79),(R Z5288 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1976 102),(R (R Z7252 u18 18) u82 82),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R Z2908 u88 88),Z3885⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5514 u90 90) u91 91) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2189,Z7688,Z2189,Z2189⟩,(R u127 Z3153 127),(R Z4398 u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4777 u84 84) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1447,(R Z5819 u106 106),Z1447,Z1447⟩,(R u113 Z2531 113),Z3420⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7121,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2768,Z3725⟩,⟨⟨Z703,(R Z5336 u90 90),Z703,Z703⟩,⟨(R Z2029 u111 111),(R (R Z7293 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u113 Z2956 113),Z4046⟩,⟨⟨Z1023,(R (R Z5559 u90 90) u106 106),Z1023,Z1023⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),Z7759,(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,Z3203,(R (R Z4474 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4498,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1052,(R (R Z5569 u90 90) u106 106),Z1052,Z1052⟩,⟨Z2295,Z7839,Z2295,Z2295⟩,Z3212⟩,⟨⟨Z258,(R (R Z4789 u36 36) u100 100),Z258,Z258⟩,⟨Z1478,(R Z5839 u106 106),Z1478,Z1478⟩,(R u113 Z2537 113),Z3460⟩,⟨⟨(R u65 Z449 65),(R (R Z5149 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7133,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u102 Z2782 102),Z3739⟩,⟨⟨Z708,(R Z5348 u91 91),Z708,Z708⟩,⟨Z2050,(R (R Z7314 u24 24) u88 88),Z2050,Z2050⟩,Z2972,Z4142⟩⟩,⟨⟨⟨Z35,(R (R (R Z4562 u36 36) u100 100) u106 106),Z35,Z35⟩,⟨Z1111,(R (R Z5664 u36 36) u100 100),Z1111,Z1111⟩,Z2349,Z3229⟩,⟨⟨Z290,(R Z4855 u96 96),Z290,Z290⟩,⟨Z1501,(R (R Z6757 u18 18) u82 82),Z1501,Z1501⟩,(R u49 Z2597 49),Z3543⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5198 u36 36) u84 84) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1911,(R (R Z7193 u18 18) u82 82),Z1911,Z1911⟩,(R u63 Z2826 63),Z3799⟩,⟨⟨(R u15 Z726 15),(R (R Z5379 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2122,(R (R Z7516 u24 24) u88 88),Z2122,Z2122⟩,(R u127 Z3056 127),(R (R (R Z4214 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4646,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,(R Z5731 u96 96),Z1171,Z1171⟩,Z2390,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z344 79),Z4894,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1517,(R (R Z6949 u24 24) u88 88),Z1517,Z1517⟩,Z2660,Z3618⟩,⟨⟨Z618,(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),Z618,Z618⟩,⟨(R u102 Z1965 102),(R (R Z7220 u18 18) u82 82),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R Z2883 u24 24),Z3861⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2146,(R (R Z7550 u24 24) u88 88),Z2146,Z2146⟩,(R u124 (R u92 Z3116 92) 124),Z4298⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4720,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1294,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1294,Z1294⟩,(R u49 Z2511 49),Z3357⟩,⟨⟨Z401,(R (R Z5108 u90 90) u106 106),Z401,Z401⟩,⟨(R (R Z1629 u28 28) u31 31),Z7067,(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,(R u113 Z2732 113),Z3668⟩,⟨⟨Z669,(R Z5307 u84 84),Z669,Z669⟩,⟨Z2009,(R (R Z7264 u18 18) u82 82),Z2009,Z2009⟩,(R u49 Z2920 49),(R Z3994 u90 90)⟩,⟨⟨Z922,(R Z5531 u90 90),Z922,Z922⟩,⟨(R Z2212 u47 47),Z7712,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 Z3165 127),(R Z4422 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4515 u36 36) u96 96) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R (R (R Z5601 u91 91) u96 96) u106 106),Z1070,Z1070⟩,(R Z2319 u47 47),Z3216⟩,⟨⟨(R Z272 u38 38),Z4796,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1482,Z5863,Z1482,Z1482⟩,(R u49 Z2543 49),Z3501⟩,⟨⟨Z459,(R (R Z5154 u36 36) u100 100),Z459,Z459⟩,⟨Z1808,Z7162,Z1808,Z1808⟩,(R u102 Z2791 102),Z3759⟩,⟨⟨Z712,Z5358,Z712,Z712⟩,⟨(R u102 Z2059 102),Z7361,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R Z2989 u60 60),(R Z4161 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4574 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5671 u36 36) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,Z2355,(R u63 Z3238 63)⟩,⟨⟨Z300,(R (R (R Z4861 u36 36) u100 100) u106 106),Z300,Z300⟩,⟨Z1505,(R (R Z6795 u24 24) u88 88),Z1505,Z1505⟩,(R u113 Z2621 113),Z3575⟩,⟨⟨(R u79 Z551 79),(R Z5204 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1953 102),(R (R (R (R Z7206 u18 18) u24 24) u82 82) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u127 Z2841 127),Z3817⟩,⟨⟨(R u15 Z735 15),Z5394,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2133 u106 106),(R (R Z7520 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u124 (R u92 Z3101 92) 124),(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4658 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5737 u96 96) u106 106),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,Z2465,(R u127 Z3292 127)⟩,⟨⟨Z366,(R (R (R Z5063 u36 36) u84 84) u100 100),Z366,Z366⟩,⟨Z1534,(R (R (R (R Z7039 u18 18) u24 24) u82 82) u88 88),Z1534,Z1534⟩,(R (R Z2673 u36 36) u60 60),Z3633⟩,⟨⟨(R u15 Z631 15),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u102 Z1969 102),(R (R Z7226 u18 18) u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2888,Z3874⟩,⟨⟨(R u79 Z786 79),(R Z5463 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2150,(R (R Z7556 u24 24) u88 88),Z2150,Z2150⟩,(R u63 Z3125 63),(R Z4374 u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4761 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1309 u18 18) u28 28),(R (R Z5778 u36 36) u100 100),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,(R u49 Z2524 49),Z3380⟩,⟨⟨(R Z405 u88 88),(R (R Z5120 u91 91) u106 106),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7088 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2743 113),Z3688⟩,⟨⟨Z690,Z5323,Z690,Z690⟩,⟨Z2016,(R (R Z7282 u18 18) u82 82),Z2016,Z2016⟩,(R u113 Z2940 113),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R (R Z965 u84 84) u91 91),(R (R (R Z5543 u36 36) u90 90) u100 100),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨(R Z2237 u111 111),Z7726,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3182,(R Z4438 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4527 u96 96) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,(R (R (R Z5613 u36 36) u91 91) u100 100),Z1075,Z1075⟩,Z2330,Z3221⟩,⟨⟨Z281,(R Z4822 u90 90),Z281,Z281⟩,⟨Z1492,(R (R Z6734 u24 24) u88 88),Z1492,Z1492⟩,(R u49 Z2549 49),Z3517⟩,⟨⟨(R Z483 u12 12),(R Z5174 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1815 u100 100),(R (R Z7175 u18 18) u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u102 Z2795 102),Z3763⟩,⟨⟨Z716,(R (R Z5366 u96 96) u106 106),Z716,Z716⟩,⟨(R u102 Z2071 102),(R (R Z7404 u24 24) u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u124 Z3002 124),Z4166⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4586 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z5709 u36 36) u96 96) u100 100),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,Z2364,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z4867 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1509,Z6873,Z1509,Z1509⟩,(R u113 Z2632 113),Z3593⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨(R u102 Z1957 102),(R (R (R (R Z7210 u18 18) u24 24) u82 82) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z2850 127),Z3830⟩,⟨⟨(R u79 Z744 79),(R Z5402 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2138,(R (R Z7526 u24 24) u88 88),Z2138,Z2138⟩,(R u124 Z3108 124),Z4266⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4674,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1236,(R Z5751 u96 96),Z1236,Z1236⟩,(R Z2479 u47 47),(R u127 Z3298 127)⟩,⟨⟨(R Z379 u24 24),Z5083,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z7044 u18 18) u82 82),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,Z2700,Z3641⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1973 102),(R (R Z7245 u18 18) u82 82),(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2899,Z3880⟩,⟨⟨(R u79 Z793 79),(R Z5493 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2154,(R (R Z7563 u24 24) u88 88),Z2154,Z2154⟩,(R u63 Z3140 63),(R (R Z4394 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4773 u84 84) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1357,(R (R Z5783 u36 36) u100 100),Z1357,Z1357⟩,(R u113 Z2528 113),Z3412⟩,⟨⟨(R u1 Z415 1),(R Z5131 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7092 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2753,Z3703⟩,⟨⟨Z696,(R Z5332 u90 90),Z696,Z696⟩,⟨(R Z2025 u111 111),(R (R Z7290 u18 18) u82 82),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u113 Z2952 113),Z4030⟩,⟨⟨(R (R (R Z991 u18 18) u24 24) u28 28),(R (R (R Z5547 u36 36) u90 90) u100 100),(R (R (R Z991 u18 18) u24 24) u28 28),(R (R (R Z991 u18 18) u24 24) u28 28)⟩,⟨Z2242,Z7755,Z2242,Z2242⟩,Z3197,(R Z4458 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4549 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1086,(R (R Z5656 u96 96) u106 106),Z1086,Z1086⟩,(R Z2344 u111 111),Z3225⟩,⟨⟨(R u102 Z286 102),(R Z4838 u96 96),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1496 u95 95),(R (R (R (R Z6750 u18 18) u24 24) u82 82) u88 88),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2572 113),Z3528⟩,⟨⟨(R u76 Z496 76),(R (R Z5194 u84 84) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1896 u38 38),(R (R Z7183 u18 18) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2801,Z3771⟩,⟨⟨Z720,(R (R Z5374 u36 36) u100 100),Z720,Z720⟩,⟨Z2083,(R (R Z7512 u24 24) u88 88),Z2083,Z2083⟩,(R u63 Z3037 63),(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4626,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R (R Z5713 u36 36) u96 96) u100 100),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R u102 Z2383 102),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u79 Z335 79),(R Z4884 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1513,(R (R Z6907 u18 18) u82 82),Z1513,Z1513⟩,(R u113 Z2636 113),Z3614⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u102 Z1961 102),(R (R (R (R Z7214 u18 18) u24 24) u82 82) u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2862,Z3842⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5411,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z2142,(R (R Z7535 u24 24) u88 88),Z2142,Z2142⟩,(R u124 (R u92 Z3112 92) 124),Z4282⟩⟩,⟨⟨⟨Z147,Z4698,Z147,Z147⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5765 u36 36) u100 100),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R Z2503 u111 111),Z3324⟩,⟨⟨Z390,(R (R Z5102 u90 90) u91 91),Z390,Z390⟩,⟨(R Z1551 u90 90),(R (R Z7052 u18 18) u82 82),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u49 Z2717 49),Z3649⟩,⟨⟨(R u79 Z657 79),(R Z5289 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1977,(R (R Z7254 u18 18) u82 82),Z1977,Z1977⟩,(R Z2909 u88 88),Z3886⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5520 u90 90) u91 91),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2191,Z7690,Z2191,Z2191⟩,(R u127 Z3154 127),(R Z4406 u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4780 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1452,(R Z5820 u106 106),Z1452,Z1452⟩,(R u113 Z2532 113),Z3451⟩,⟨⟨(R u65 Z440 65),(R (R Z5141 u96 96) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7122,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R Z2774 u38 38),Z3726⟩,⟨⟨Z704,(R Z5337 u90 90),Z704,Z704⟩,⟨Z2030,(R (R Z7307 u24 24) u88 88),Z2030,Z2030⟩,(R u113 Z2958 113),(R Z4122 u84 84)⟩,⟨⟨Z1025,(R Z5562 u90 90),Z1025,Z1025⟩,⟨(R u124 Z2274 124),Z7762,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3208,Z4482⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4502,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1053,(R (R Z5571 u90 90) u106 106),Z1053,Z1053⟩,⟨Z2300,Z7845,Z2300,Z2300⟩,Z3213⟩,⟨⟨Z261,Z4791,Z261,Z261⟩,⟨Z1479,(R Z5847 u106 106),Z1479,Z1479⟩,(R u113 Z2538 113),Z3462⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1765,Z7136,Z1765,Z1765⟩,(R u102 Z2787 102),Z3741⟩,⟨⟨Z709,(R Z5352 u96 96),Z709,Z709⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z7316 u24 24) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z2984,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1112,Z1112⟩,Z2351,(R u63 Z3232 63)⟩,⟨⟨(R u102 Z291 102),(R Z4856 u96 96),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1502,(R (R Z6759 u18 18) u82 82),Z1502,Z1502⟩,(R u49 Z2598 49),Z3553⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5201 u84 84) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1923,(R (R (R (R Z7202 u18 18) u24 24) u82 82) u88 88),Z1923,Z1923⟩,(R u127 Z2834 127),Z3810⟩,⟨⟨(R u15 Z728 15),(R (R Z5381 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2128,(R (R Z7517 u24 24) u88 88),Z2128,Z2128⟩,(R u127 Z3061 127),(R (R (R Z4216 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4650 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,(R (R Z5732 u96 96) u106 106),Z1174,Z1174⟩,(R u102 Z2394 102),(R u63 Z3273 63)⟩,⟨⟨(R u79 Z346 79),Z4897,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1518,(R (R Z6955 u24 24) u88 88),Z1518,Z1518⟩,(R (R Z2668 u36 36) u60 60),Z3619⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u102 Z1966 102),(R (R Z7222 u18 18) u82 82),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R Z2884 u24 24),Z3866⟩,⟨⟨(R u15 Z767 15),(R (R Z5424 u90 90) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2147,(R (R Z7551 u24 24) u88 88),Z2147,Z2147⟩,(R u124 (R u92 Z3117 92) 124),Z4310⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4726,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1295,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1295,Z1295⟩,(R u49 Z2514 49),Z3359⟩,⟨⟨(R Z402 u88 88),(R Z5111 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z7068 u24 24) u88 88),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R u113 Z2733 113),Z3680⟩,⟨⟨Z671,(R Z5313 u90 90),Z671,Z671⟩,⟨Z2010,(R (R Z7275 u18 18) u82 82),Z2010,Z2010⟩,(R u49 Z2921 49),(R Z3998 u91 91)⟩,⟨⟨Z924,(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),Z924,Z924⟩,⟨Z2217,Z7718,Z2217,Z2217⟩,(R u127 Z3166 127),(R (R Z4426 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4516 u36 36) u96 96) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1071,(R (R Z5607 u91 91) u96 96),Z1071,Z1071⟩,Z2326,Z3218⟩,⟨⟨Z275,(R (R (R Z4816 u36 36) u90 90) u100 100),Z275,Z275⟩,⟨Z1483,Z5870,Z1483,Z1483⟩,(R u49 Z2544 49),Z3508⟩,⟨⟨Z478,(R (R Z5156 u36 36) u100 100),Z478,Z478⟩,⟨(R Z1812 u100 100),Z7163,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2792,Z3760⟩,⟨⟨Z713,Z5359,Z713,Z713⟩,⟨(R u102 Z2060 102),Z7387,(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z2990,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4576 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5688 u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,Z2358,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u15 Z305 15),(R (R Z4863 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1506,(R (R Z6803 u24 24) u88 88),Z1506,Z1506⟩,(R u113 Z2622 113),Z3579⟩,⟨⟨(R u79 Z556 79),(R Z5205 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1954 102),(R (R (R (R Z7207 u18 18) u24 24) u82 82) u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u127 Z2846 127),Z3823⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5398 u106 106),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z2134 u106 106),(R (R Z7521 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u124 Z3105 124),(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4662 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5742 u96 96),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R Z2476 u47 47),(R u127 Z3293 127)⟩,⟨⟨(R Z376 u24 24),(R (R Z5066 u84 84) u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1535,(R (R Z7040 u18 18) u82 82),Z1535,Z1535⟩,(R u124 Z2678 124),Z3635⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u102 Z1970 102),(R (R Z7238 u18 18) u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2891,Z3875⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2151,(R (R Z7557 u24 24) u88 88),Z2151,Z2151⟩,(R u63 Z3127 63),(R (R Z4378 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4765,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1310 u18 18) u28 28),(R (R Z5779 u36 36) u100 100),(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,(R u113 Z2525 113),Z3395⟩,⟨⟨Z406,(R Z5126 u91 91),Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7089 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2744 113),Z3690⟩,⟨⟨Z691,(R Z5328 u90 90),Z691,Z691⟩,⟨Z2019,(R (R Z7284 u18 18) u82 82),Z2019,Z2019⟩,(R u113 Z2943 113),Z4018⟩,⟨⟨(R Z966 u84 84),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2238 u111 111),Z7728,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3194,(R (R Z4442 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4530 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R (R (R Z5616 u36 36) u91 91) u100 100),Z1076,Z1076⟩,Z2331,Z3222⟩,⟨⟨(R u102 Z282 102),(R Z4823 u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1493,Z6738,Z1493,Z1493⟩,(R u113 Z2568 113),Z3521⟩,⟨⟨Z484,(R Z5175 u106 106),Z484,Z484⟩,⟨Z1817,(R (R Z7177 u18 18) u82 82),Z1817,Z1817⟩,(R u102 Z2796 102),Z3764⟩,⟨⟨Z717,(R Z5368 u96 96),Z717,Z717⟩,⟨(R u102 Z2072 102),(R (R Z7407 u24 24) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R Z3016 u90 90) u106 106),Z4170⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4587 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R (R (R (R Z5710 u36 36) u96 96) u100 100) u106 106),Z1129,Z1129⟩,Z2367,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z328 79),(R Z4876 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1510,(R (R Z6884 u18 18) u82 82),Z1510,Z1510⟩,(R u113 Z2633 113),Z3595⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z5215 u84 84) u106 106),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u102 Z1958 102),(R (R (R (R Z7211 u18 18) u24 24) u82 82) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z2852 127),Z3831⟩,⟨⟨(R u79 Z747 79),Z5404,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2139,(R (R Z7527 u24 24) u88 88),Z2139,Z2139⟩,(R u124 Z3109 124),(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4682,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1259,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1259,Z1259⟩,Z2491,Z3318⟩,⟨⟨Z380,Z5084,Z380,Z380⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z7046 u18 18) u82 82),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u49 Z2705 49),Z3642⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1974 102),(R (R Z7247 u18 18) u82 82),(R u102 Z1974 102),(R u102 Z1974 102)⟩,Z2906,Z3881⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5510 u90 90) u91 91) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2155,(R (R Z7564 u24 24) u88 88),Z2155,Z2155⟩,(R u127 Z3151 127),(R (R Z4395 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5785 u36 36) u100 100),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u113 Z2529 113),Z3417⟩,⟨⟨(R u1 Z426 1),Z5134,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7094 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2757,Z3718⟩,⟨⟨Z697,(R (R Z5333 u90 90) u106 106),Z697,Z697⟩,⟨(R Z2027 u111 111),(R (R Z7291 u18 18) u82 82),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u113 Z2953 113),Z4034⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R (R (R Z5548 u36 36) u90 90) u100 100),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2243,Z7756,Z2243,Z2243⟩,Z3200,(R Z4466 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4550 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1096,(R Z5658 u96 96),Z1096,Z1096⟩,(R Z2345 u111 111),Z3226⟩,⟨⟨Z287,(R (R Z4839 u36 36) u100 100),Z287,Z287⟩,⟨(R Z1497 u95 95),(R (R Z6751 u18 18) u82 82),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2573 113),Z3536⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5195 u84 84) u91 91),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u102 Z1899 102),(R (R Z7186 u18 18) u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2806,Z3773⟩,⟨⟨Z721,(R (R (R Z5375 u36 36) u100 100) u106 106),Z721,Z721⟩,⟨Z2084,(R (R Z7513 u24 24) u88 88),Z2084,Z2084⟩,(R u127 (R u124 Z3045 124) 127),(R (R Z4202 u84 84) u91 91)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4630,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R Z5714 u36 36) u96 96) u100 100),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,Z2384,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z340 79),(R Z4885 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1514,(R (R Z6908 u18 18) u82 82),Z1514,Z1514⟩,Z2645,Z3615⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z5230 u84 84) u90 90),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u102 Z1962 102),(R (R Z7216 u18 18) u82 82),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2871,Z3847⟩,⟨⟨(R u15 Z760 15),Z5412,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2143,(R (R Z7542 u24 24) u88 88),Z2143,Z2143⟩,(R u124 (R u92 Z3113 92) 124),(R Z4286 u106 106)⟩⟩,⟨⟨⟨Z153,Z4706,Z153,Z153⟩,⟨(R (R Z1283 u90 90) u91 91),(R (R Z5767 u36 36) u100 100),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,(R Z2504 u111 111),Z3325⟩,⟨⟨Z392,(R Z5103 u90 90),Z392,Z392⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7054 u24 24) u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u49 Z2719 49),Z3661⟩,⟨⟨(R u79 Z658 79),(R (R Z5294 u84 84) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1978,(R (R Z7255 u18 18) u82 82),Z1978,Z1978⟩,(R Z2910 u88 88),Z3951⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2209,Z7691,Z2209,Z2209⟩,(R u127 Z3162 127),(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4781 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1464,Z5828,Z1464,Z1464⟩,(R u113 Z2533 113),Z3452⟩,⟨⟨(R u65 Z441 65),(R Z5143 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7123,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2776 u38 38),Z3729⟩,⟨⟨Z705,(R Z5339 u90 90),Z705,Z705⟩,⟨Z2038,(R (R Z7309 u24 24) u88 88),Z2038,Z2038⟩,Z2961,Z4126⟩,⟨⟨Z1046,(R Z5563 u90 90),Z1046,Z1046⟩,⟨(R u76 Z2275 76),Z7765,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3209,(R Z4486 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21630 ok21630)
