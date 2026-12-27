import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s36526 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 30239724199943) (lf 102266258800686) (lf 30239724199943) (lf 30239724199943)) (node (lf 128657491869899) (lf 111057050353712) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175194347) (lf 7231952420594004721684) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 3285391) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898341) (lf 123159127523406) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443482325) (lf 990900776048754758) (lf 16443482325) (lf 16443482325)) (node (lf 8121147479) (lf 990907372917112868) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 8855391997673941401616) (lf 9731940489) (lf 9731940489)) (node (lf 133603213631667) (lf 1099000913752653832) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839492374438441811996) (lf 7453232278088559411208) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067049149) (lf 945864778902454320) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 105014500835364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1958119) (lf 891789696731217932) (lf 1958119) (lf 1958119)) (node (lf 3293443) (lf 9003002015344788996178) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298439) (lf 117659958689846) (lf 127005875298439) (lf 127005875298439)) (node (lf 16174932113) (lf 891817741525762098) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200706608) (lf 9002920916466635718676) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 15944059559947) (lf 3539321) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915460059277) (lf 138553095848026) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430036119) (lf 1004423677276291154) (lf 14430036119) (lf 14430036119)) (node (lf 1693423836756623476) (lf 8707745999584586399782) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14161240211) (lf 138548935098396) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 1004400582834143244) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 945830694041813000) (lf 794719) (lf 794719)) (node (lf 9445872510601273245884) (lf 7748515314347014651954) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914654638229) (lf 113261241024556) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150198956) (lf 111063492804644) (lf 138551150198956) (lf 138551150198956)) (node (lf 136355549855972) (lf 945832893065068556) (lf 136355549855972) (lf 136355549855972)) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3227987) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061833) (lf 2064508) (lf 31339370061833) (lf 31339370061833)) (node (lf 118211795902611) (lf 990896933730746424) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 97859890708516) (lf 16443662547) (lf 16443662547))) (node (node (lf 702640716170477700) (lf 85771570872336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11142328842871013425166) (lf 9298167939321234718810) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51133398278219) (lf 6936606350433440595976) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105593) (lf 7231970447087142141994) (lf 2105593) (lf 2105593))) (node (node (lf 450583) (lf 9298167905236374257692) (lf 450583) (lf 450583)) (node (lf 8120639543) (lf 1004423672578670604) (lf 8120639543) (lf 8120639543)) (node (lf 1843361) (lf 8707709954294892953608) (lf 1843361) (lf 1843361)) (node (lf 2056415) (lf 9002893914660080746552) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 119858310889516) (lf 221199) (lf 221199)) (node (lf 6778691653) (lf 882796792805621798) (lf 6778691653) (lf 6778691653)) (node (lf 16846250187) (lf 8707809035685718540300) (lf 16846250187) (lf 16846250187)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 96218878664843) (lf 116560447045686) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734814781461) (lf 909834889686761540) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 990893079265738788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222795) (lf 95667175669776) (lf 11745222795) (lf 11745222795)) (node (lf 26941055115281) (lf 105012487651336) (lf 26941055115281) (lf 26941055115281)) (node (lf 9224371956933029609626) (lf 747672307484622856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 990893079265738800) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 113260972589096) (lf 1269787) (lf 1269787)) (node (lf 11584825526706189451290) (lf 860290892853379092) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7852630117) (lf 9003074032256896827400) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 7453376426261984362564) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564815) (lf 8855446056262632734764) (lf 1564815) (lf 1564815)) (node (lf 126458200178887) (lf 909832139498405930) (lf 126458200178887) (lf 126458200178887)) (node (lf 132507057823917) (lf 6789167512429386874900) (lf 132507057823917) (lf 132507057823917)) (lf 3309867)))) (node (node (node (node (lf 155659) (lf 3473729) (lf 155659) (lf 155659)) (node (lf 10847144912193109426215) (lf 116559910174766) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1053962173398212746) (lf 120952655151152) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943823) (lf 7231970434992514236436) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3482023) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 119860995244116) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416725) (lf 1098987173548294214) (lf 16443416725) (lf 16443416725)) (node (lf 7986667575) (lf 1098999263142838308) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 92369446043676) (lf 1204243) (lf 1204243)) (node (lf 133053390700723) (lf 105012755988492) (lf 133053390700723) (lf 133053390700723)) (node (lf 139103053766869) (lf 765686706665242632) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224653533) (lf 990902974870536240) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569877) (lf 95669054717996) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124061) (lf 12818186276) (lf 4094124061) (lf 4094124061)) (node (lf 16040911047) (lf 1098955282677268492) (lf 16040911047) (lf 16040911047)) (lf 3457287))) (node (node (node (lf 4630618117) (lf 3457353) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981128999046) (lf 138550679928886) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16107815056) (lf 990896933328093234) (lf 16107815056) (lf 16107815056)) (node (lf 17248952557) (lf 9003074038853966594068) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103365704237196) (lf 136355548954736) (lf 103365704237196) (lf 103365704237196)) (node (lf 9076798001593970114710) (lf 1098993770618060882) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756607032) (lf 828755793683021866) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 5704491029) (lf 116558702215196) (lf 5704491029) (lf 5704491029)) (node (lf 100617327796375) (lf 882810539720867852) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 6789203534629336137736) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 9002956961756329164850) (lf 1007711) (lf 1007711))) (node (node (lf 121508719763613) (lf 131952938975276) (lf 121508719763613) (lf 121508719763613)) (node (lf 138551150084252) (lf 115455096930340) (lf 138551150084252) (lf 138551150084252)) (node (lf 136355549855912) (lf 9002812825677532119052) (lf 136355549855912) (lf 136355549855912)) (lf 3424537))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 12416524425) (lf 131955623329876) (lf 12416524425) (lf 12416524425)) (node (lf 133605092909203) (lf 1098983324787834936) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 108856349163556) (lf 16846315731) (lf 16846315731))) (node (node (lf 774704907479523460) (lf 92368640737296) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 855780147877691534) (lf 105015709261880) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139091) (lf 8707493781512778776584) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 8707746001783609655338) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 94569274638376) (lf 12282159251) (lf 12282159251)) (node (lf 8120639529) (lf 1098983321835044876) (lf 8120639529) (lf 8120639529)) (node (lf 876647) (lf 8707745983091911983112) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 9002902921859335503928) (lf 1958111) (lf 1958111))) (node (node (lf 778255) (lf 138550008840236) (lf 778255) (lf 778255)) (node (lf 14228693124) (lf 1004423674323501094) (lf 14228693124) (lf 14228693124)) (node (lf 1941613) (lf 765693303332306964) (lf 1941613) (lf 1941613)) (lf 3227941))) (node (node (node (lf 2751602697) (lf 3514795) (lf 2751602697) (lf 2751602697)) (node (lf 129204227498123) (lf 136351656640566) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327672045589) (lf 1004418178778546244) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028069) (lf 891816085010481188) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892968591) (lf 116557896908816) (lf 13892968591) (lf 13892968591)) (node (lf 3288670225) (lf 860288693024784392) (lf 3288670225) (lf 3288670225)) (node (lf 68725987057755) (lf 828737101985251336) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889492541) (lf 891816085010481200) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6107127819) (lf 131952670539816) (lf 6107127819) (lf 6107127819)) (node (lf 103916399648939) (lf 891794096455729172) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564517) (lf 6789068428839538032652) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 8117477227315245695044) (lf 17249050865) (lf 17249050865))) (node (node (lf 15100813469) (lf 9298239971626505338924) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442438) (lf 1062954526829281322) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9298240007368016167084) (lf 828743699055116308) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 136351119769646) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040714443) (lf 129757338239024) (lf 16040714443) (lf 16040714443)) (node (lf 16040714415) (lf 8117414150532183326740) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 3277173) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 138552693194836) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002017000365523092) (lf 990902975072010314) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 990883183661023270) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 95667980976156) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 860280996711710732) (lf 1499191) (lf 1499191)) (node (lf 123709890928797) (lf 7231889363602151653384) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527037) (lf 1062964968028782640) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10478164998020038557708) (lf 7822203208151649861676) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094009373) (lf 105015708942372) (lf 4094009373) (lf 4094009373)) (node (lf 15503777959) (lf 6789167508031340363788) (lf 15503777959) (lf 15503777959)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 138550948364346) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033618231379) (lf 860290895269298232) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 882796790993436708) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 3539325) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763674252) (lf 8043744299713359953998) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16711950549) (lf 1098999268176199772) (lf 16711950549) (lf 16711950549)) (node (lf 2040055) (lf 990885382684278826) (lf 2040055) (lf 2040055))) (node (node (lf 85771907383428) (lf 131951865233436) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 909832137485139980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 6936804508817045258248) (lf 1843297) (lf 1843297)) (node (lf 14093889000144529899614) (lf 7305757431078695960632) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 121508719730829) (lf 8264961094718503436332) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094107697) (lf 129755190755364) (lf 4094107697) (lf 4094107697)) (node (lf 7315742763) (lf 8117396131735627300876) (lf 7315742763) (lf 7315742763)) (lf 3375389))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 32438613270539) (lf 123159932829786) (lf 32438613270539) (lf 32438613270539)) (node (lf 1089988771796639890) (lf 990896933999181884) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2007157) (lf 129749620228132) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 94567664025616) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 860268901815189512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139035) (lf 666607514862911496) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599027) (lf 828760191729549360) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 95668786282536) (lf 14429905047) (lf 14429905047)) (node (lf 16644513974) (lf 122605478903828) (lf 16644513974) (lf 16644513974)) (node (lf 1892581) (lf 8707754990291166740488) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 9003002001051137835064) (lf 2105473) (lf 2105473))) (node (node (lf 1319055) (lf 7896161321232462676012) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 105014769352746) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 882786895388770324) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162407))) (node (node (node (lf 756683911430455428) (lf 3260771) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053937981860438154) (lf 116560715481146) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16443416787) (lf 1062957277017636932) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040563618513108) (lf 1062952873400696868) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26939175837705) (lf 113259361976336) (lf 26939175837705) (lf 26939175837705)) (node (lf 91882494582086001678942224) (lf 1004410478170505224) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 68725718605853) (lf 909801896485879816) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 1062952873400696880) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 8264961092519480180776) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 945837291984273428) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876165) (lf 8117234002149041668108) (lf 1876165) (lf 1876165)) (node (lf 17248952545) (lf 8707854102468317904964) (lf 17248952545) (lf 17248952545))) (node (node (lf 10773348923201055662084) (lf 1425454) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 22012280840) (lf 105015708942384) (lf 22012280840) (lf 22012280840)) (node (lf 1135039063399366828) (lf 945837291111579668) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3277107)))) (node (node (node (node (lf 80273610948740) (lf 3342661) (lf 80273610948740) (lf 80273610948740)) (node (lf 127004935774343) (lf 102266795671606) (lf 127004935774343) (lf 127004935774343)) (node (lf 16040714383) (lf 860290894866645042) (lf 16040714383) (lf 16040714383)) (node (lf 1657395039200723052) (lf 8117450179329202356244) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624369291) (lf 3375481) (lf 13624369291) (lf 13624369291)) (node (lf 33538124849165) (lf 136353804124246) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134471) (lf 1062972121162809418) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 8117396146029278461990) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 1277980) (lf 14161191059) (lf 14161191059)) (node (lf 11437233557518980268054) (lf 76972189679628) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1008927827197329564) (lf 828737101985349640) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513900345131196) (lf 1099008059235991600) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186381) (lf 9297942734051098345516) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021037) (lf 122608700391460) (lf 139100906021037) (lf 139100906021037)) (node (lf 16712081637) (lf 828739301008605196) (lf 16712081637) (lf 16712081637)) (lf 3457297))) (node (node (node (lf 13221601413) (lf 3440975) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 1785946) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512453668838203410) (lf 891817741928415288) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8255332403) (lf 846770192460890148) (lf 8255332403) (lf 8255332403))) (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 8265123246295321624660) (lf 26941189316623) (lf 26941189316623)) (node (lf 16644751572) (lf 5460866824533992112136) (lf 16644751572) (lf 16644751572)) (node (lf 141303956283577) (lf 6936804527508742930474) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 954848892909928580) (lf 8265096193911231774748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 945832893937762316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 8117396129536604045320) (lf 1843421) (lf 1843421)) (node (lf 2105567) (lf 7453367412465659838520) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939724) (lf 9297996777246626889772) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175930450870328) (lf 105014500917286) (lf 175930450870328) (lf 175930450870328)) (node (lf 15906726091) (lf 8117450174931155845132) (lf 15906726091) (lf 15906726091)) (lf 3522845))) (node (node (node (lf 11208417415) (lf 3293533) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380318609451) (lf 138553498501216) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 51132995625029) (lf 1098983325056270396) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 882806686598234148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 8264916043329066860560) (lf 9731956875) (lf 9731956875)) (node (lf 3288719377) (lf 74773166325768) (lf 3288719377) (lf 3288719377)) (node (lf 138003407790235) (lf 7453151213295266594824) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 882806686598234160) (lf 16846315739) (lf 16846315739))) (node (node (lf 153933104447496) (lf 9150368779262130241576) (lf 153933104447496) (lf 153933104447496)) (node (lf 1531963) (lf 105013292957716) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 9002920909869565952008) (lf 1990887) (lf 1990887)) (node (lf 1056893) (lf 9002893916859104002108) (lf 1056893) (lf 1056893))) (node (node (lf 1564827) (lf 9298113870836938735660) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511622) (lf 860290894329774122) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 139104396091627) (lf 1098959680723779604) (lf 139104396091627) (lf 139104396091627)) (lf 3326247))) (node (node (node (lf 92368641532038) (lf 3244397) (lf 92368641532038) (lf 92368641532038)) (node (lf 26941055131685) (lf 8265123232001670463546) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330785941) (lf 909835982755938374) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135041812513980628) (lf 1062957271447273508) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 79724190736521) (lf 123154966773776) (lf 79724190736521) (lf 79724190736521)) (node (lf 1378133375436873746) (lf 990866691188293640) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 68725718556701) (lf 6272640657369000624136) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245789) (lf 945863679390810160) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 116559507521576) (lf 12550627467) (lf 12550627467)) (node (lf 138001260044443) (lf 1062954525352886292) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892455) (lf 76969035464716) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 8707854103567829532742) (lf 3219847) (lf 3219847))) (node (node (lf 30239724216359) (lf 131953073193006) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486246156383641610) (lf 107758515421232) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7584211023) (lf 6936777493816350752788) (lf 7584211023) (lf 7584211023)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 7822257252446690033710) (lf 56628540203047) (lf 56628540203047)) (node (lf 119860593516682) (lf 115461539381296) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175194343) (lf 7748461254658811691028) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 131955220676686) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832803989) (lf 1004423676470984774) (lf 14832803989) (lf 14832803989)) (node (lf 8121147447) (lf 1062964968028782628) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 9298239956233342550032) (lf 10805715085) (lf 10805715085)) (node (lf 133602945163411) (lf 860268902083624972) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709890978005) (lf 8117315064743311228936) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224719085) (lf 990900775847247920) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15944730714125) (lf 136350717116456) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 91265840758820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023655) (lf 945832893064970252) (lf 2023655) (lf 2023655)) (node (lf 3326211) (lf 9003074072938827055186) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 819750800968704134) (lf 123157516910646) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16175079569) (lf 891810589130145842) (lf 16175079569) (lf 16175079569)) (node (lf 16175194349) (lf 8117513229723985657876) (lf 16175194349) (lf 16175194349))) (node (node (lf 24740957888523) (lf 3187075) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884139) (lf 131956428636256) (lf 130304812884139) (lf 130304812884139)) (node (lf 16577650839) (lf 1062964973599031378) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259515448) (lf 9002893904764476096550) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161436819) (lf 100066027552796) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 860288693293219852) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 990866690986606600) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 9002893911361545863218) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682645) (lf 116559775957036) (lf 121506840682645) (lf 121506840682645)) (node (lf 138551150198940) (lf 111057050353700) (lf 138551150198940) (lf 138551150198940)) (node (lf 1117024664420122792) (lf 990868890009862156) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3293461))) (node (node (node (lf 4764803079) (lf 3277139) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 123159127523406) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361361107) (lf 990893079467360312) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 101158828245028) (lf 16443662515) (lf 16443662515))) (node (node (lf 774698310208405636) (lf 6346436645261274316816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96218744414351) (lf 9150666047623862812768) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 7231754255613330292744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018041) (lf 7305757423382114566186) (lf 17249018041) (lf 17249018041))) (node (node (lf 712727) (lf 6420241649148895789096) (lf 712727) (lf 712727)) (node (lf 8120639543) (lf 1062954524816015372) (lf 8120639543) (lf 8120639543)) (node (lf 843877) (lf 9002857859474782650376) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 7453376419664914595896) (lf 2056383) (lf 2056383))) (node (node (lf 778267) (lf 123156845821996) (lf 778267) (lf 778267)) (node (lf 5704818693) (lf 945860936248999974) (lf 5704818693) (lf 5704818693)) (node (lf 16846250155) (lf 9002956940865608237068) (lf 16846250155) (lf 16846250155)) (lf 3522847))) (node (node (node (lf 1140924423) (lf 3440993) (lf 1140924423) (lf 1140924423)) (node (lf 129204361732267) (lf 117659958689846) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158293) (lf 909834883244310596) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 1062950674377408548) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 8855220860888101011472) (lf 13892706443) (lf 13892706443)) (node (lf 3288702993) (lf 74773166424072) (lf 3288702993) (lf 3288702993)) (node (lf 9224371956382669815962) (lf 765686706262540296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 1062950674377408560) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378251) (lf 116559507521576) (lf 1946378251) (lf 1946378251)) (node (lf 11585104750433446281258) (lf 882810540257738772) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 7315693637) (lf 666609713080860684) (lf 7315693637) (lf 7315693637)) (node (lf 1056881) (lf 8117459212916736180292) (lf 1056881) (lf 1056881))) (node (node (lf 1826959) (lf 9150593961442522431532) (lf 1826959) (lf 1826959)) (node (lf 117661570228358) (lf 945860936517435434) (lf 117661570228358) (lf 117661570228358)) (node (lf 139104396091565) (lf 6936741465019331723284) (lf 139104396091565) (lf 139104396091565)) (lf 3326251)))) (node (node (node (node (lf 1161938600137375748) (lf 3506497) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10847144907794660253702) (lf 119858445107246) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1695823) (lf 122610311200816) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 7305757411287486660628) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 123159530176596) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206597) (lf 1099000917913403462) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130803) (lf 1099008059235991588) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 6420241642551826022428) (lf 3422724115) (lf 3422724115)) (node (lf 133053122240658) (lf 76972189581324) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510733455517) (lf 6567806576947399835656) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224653501) (lf 1062960569982206000) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569869) (lf 6715398563727063498796) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107771) (lf 6375735332) (lf 8389107771) (lf 8389107771)) (node (lf 16040911015) (lf 6789149493632830849036) (lf 16040911015) (lf 16040911015)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3490121) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 1523770) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131956429406352) (lf 1004423675128807474) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974509) (lf 91262686642212) (lf 1974509) (lf 1974509))) (node (node (lf 9887652997286160605194) (lf 3416479) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 129754989961386) (lf 138554572243056) (lf 129754989961386) (lf 129754989961386)) (node (lf 15101255893) (lf 1062970471157170268) (lf 15101255893) (lf 15101255893)) (node (lf 16712130805) (lf 846770192460939306) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182981046450943836164) (lf 117658213859356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 882782499154460684) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 7231925392399170682888) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 9003001997752602951730) (lf 974959) (lf 974959))) (node (node (lf 103914386137229) (lf 138550008840236) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564859) (lf 120959097602084) (lf 1564859) (lf 1564859)) (node (lf 136355549839528) (lf 6936804511016068513804) (lf 136355549839528) (lf 136355549839528)) (lf 3473689))) (node (node (node (lf 79187223900077411688054791) (lf 3424599) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 101166412513416) (lf 138552693194836) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605361344659) (lf 882810542942093372) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 111055640854564) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 7822176171160722800656) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 107764958093380) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733439131) (lf 9002641686692668473352) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 7453376411968333201450) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 8264916056523206393896) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297257) (lf 1099000914021089292) (lf 136901614297257) (lf 136901614297257)) (node (lf 942183) (lf 9002893888271801679880) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 8117513249515194957880) (lf 1958079) (lf 1958079))) (node (node (lf 1288081172219478030) (lf 7822347323339725979692) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 15302434948) (lf 1062940778773078054) (lf 15302434948) (lf 15302434948)) (node (lf 68727060930605) (lf 81367081975828) (lf 68727060930605) (lf 68727060930605)) (lf 3260709))) (node (node (node (lf 335881) (lf 3539297) (lf 335881) (lf 335881)) (node (lf 102816082649227) (lf 138550679928886) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 990899682979577924) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 909830483788398628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7600842263877932630150) (lf 131951059927056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703081) (lf 1004403881100640264) (lf 7583703081) (lf 7583703081)) (node (lf 53332555816989) (lf 846751500763168776) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 909830483788398640) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 138549740404776) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 909832138022010900) (lf 103916399648923) (lf 103916399648923)) (node (lf 6778560549) (lf 6936642381429482881036) (lf 6778560549) (lf 6778560549)) (node (lf 17249050849) (lf 9002920942854914785348) (lf 17249050849) (lf 17249050849))) (node (node (lf 15100813457) (lf 9298276000423524368428) (lf 15100813457) (lf 15100813457)) (node (lf 4765294601) (lf 1062972119015325738) (lf 4765294601) (lf 4765294601)) (node (lf 1080994218402152620) (lf 846758097833033748) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3162419)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 8043735274921919152174) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197967) (lf 134153237332016) (lf 13893197967) (lf 13893197967)) (node (lf 8855513644349823500462) (lf 8707709960891962720276) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 3309941) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 119861129461846) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 1004423676739420234) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 9002812839971183280166) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 95667980976156) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 765688908842614796) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218653) (lf 8117333079141820743688) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664395965) (lf 1098993765584617520) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86322065875085) (lf 8264925065921484406828) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107757) (lf 105015977410596) (lf 8389107757) (lf 8389107757)) (node (lf 16712081639) (lf 6936741460621285212172) (lf 16712081639) (lf 16712081639)) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3260747) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 1687630) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470512453668972429395) (lf 882810542673657912) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7852679251) (lf 990883183660941348) (lf 7852679251) (lf 7852679251))) (node (node (lf 95117487743115) (lf 3359103) (lf 95117487743115) (lf 95117487743115)) (node (lf 129754989961356) (lf 8265105228598277226574) (lf 129754989961356) (lf 129754989961356)) (node (lf 136354475983060) (lf 1099000919389798492) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130745) (lf 1062942977795948586) (lf 16712130745) (lf 16712130745))) (node (node (lf 954848892909928580) (lf 136349911810076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 909804096918732812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922204) (lf 7231952413996934955016) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105595) (lf 8117414170323392626744) (lf 2105595) (lf 2105595))) (node (node (lf 6936696433977169445004) (lf 9150404810258172526636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8657543217) (lf 129749620613156) (lf 8657543217) (lf 8657543217)) (node (lf 7181262891) (lf 8707691942095406694412) (lf 7181262891) (lf 7181262891)) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3178845) (lf 13355786375) (lf 13355786375)) (node (lf 58827831877675) (lf 131956025983066) (lf 58827831877675) (lf 58827831877675)) (node (lf 1089990970819895442) (lf 990895278490615868) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 68727597867123) (lf 134148203610148) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239499) (lf 6862963493724590800912) (lf 3154239499) (lf 3154239499)) (node (lf 3288719405) (lf 666607518017028104) (lf 3288719405) (lf 3288719405)) (node (lf 138003407855819) (lf 6567707497755597504520) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 882803388063301680) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 95668786282536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475176) (lf 860278798225293332) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925349) (lf 9002902895471056437256) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 9003074058645175894072) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 8043735273822407524396) (lf 1564833) (lf 1564833)) (node (lf 5839118407) (lf 93464864096298) (lf 5839118407) (lf 5839118407)) (node (lf 13429788193594314407980) (lf 945837291111481364) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3211559))) (node (node (node (lf 79174032212100) (lf 3309923) (lf 79174032212100) (lf 79174032212100)) (node (lf 1053944578930204810) (lf 123157785346106) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14295916693) (lf 1062957271447494724) (lf 14295916693) (lf 14295916693)) (node (lf 1135043461982863588) (lf 1098981670956531748) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224988445433233416) (lf 116557896908816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466419) (lf 909801897895477256) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 990866690986508296) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 1098981670956531760) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 9150404808059149271080) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 990896931314827284) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 8707529812508821061644) (lf 16443613413) (lf 16443613413)) (node (lf 1157563659344281824) (lf 9003002007648207601732) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1315106069458231300) (lf 116559910174766) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 22012264456) (lf 105015977410608) (lf 22012264456) (lf 22012264456)) (node (lf 1957999) (lf 990873288056373268) (lf 1957999) (lf 1957999)) (lf 3326259)))) (node (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 1490998) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 882810542271004722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171696) (lf 9002893894868871446548) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 138552827412566) (lf 59927477723173) (lf 59927477723173)) (node (lf 16577650899) (lf 1098989372571549770) (lf 16577650899) (lf 16577650899)) (node (lf 16577650871) (lf 8707691956389057855526) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 116558702215196) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 122604942131212) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9298167940976811344028) (lf 846751500763267080) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345000124) (lf 7231952437086679138354) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230797) (lf 100067101294636) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021021) (lf 108864469516324) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175112361) (lf 846753699786522636) (lf 16175112361) (lf 16175112361)) (lf 3490065))) (node (node (node (lf 13221666949) (lf 3490127) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061861) (lf 1835104) (lf 31339370061861) (lf 31339370061861)) (node (lf 12470512453668972421138) (lf 1004411580903374904) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7718199347) (lf 882798990016725028) (lf 7718199347) (lf 7718199347))) (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 25841409253391) (lf 9298140914424935563348) (lf 25841409253391) (lf 25841409253391)) (node (lf 16644833494) (lf 630578717038575624) (lf 16644833494) (lf 16644833494)) (node (lf 2040053) (lf 7231952432688632627242) (lf 2040053) (lf 2040053))) (node (node (lf 116558702747780) (lf 9298113862040845713436) (lf 116558702747780) (lf 116558702747780)) (node (lf 1515577) (lf 1004418175020449804) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 8707691939896383438856) (lf 17248821469) (lf 17248821469)) (node (lf 2105535) (lf 7748515317645549535288) (lf 2105535) (lf 2105535))) (node (node (lf 8117414155484147122316) (lf 113261241024556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175930450870320) (lf 860285396503117862) (lf 175930450870320) (lf 175930450870320)) (node (lf 15906726059) (lf 8707745985290935238668) (lf 15906726059) (lf 15906726059)) (lf 3359007))) (node (node (node (lf 13355901063) (lf 3342685) (lf 13355901063) (lf 13355901063)) (node (lf 10994736874783114616842) (lf 138554572243056) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 64327672045651) (lf 891820491177246788) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 891813885987192868) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 8855211853688846254096) (lf 9731956871) (lf 9731956871)) (node (lf 7583703087) (lf 122604673597448) (lf 7583703087) (lf 7583703087)) (node (lf 9224371956933029675210) (lf 8117233999950018412552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 891813885987192880) (lf 16846315707) (lf 16846315707))) (node (node (lf 153935386165268) (lf 100066832859176) (lf 153935386165268) (lf 153935386165268)) (node (lf 33539064487979) (lf 81370236190740) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 8117513223126915891208) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 8707755018878469062716) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 8265105209906579554348) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 882810541734133802) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507057873069) (lf 6936723450620822208532) (lf 132507057873069) (lf 132507057873069)) (lf 3162411))) (node (node (node (lf 92368641532036) (lf 3260781) (lf 92368641532036) (lf 92368641532036)) (node (lf 33538393350187) (lf 116562057658446) (lf 33538393350187) (lf 33538393350187)) (node (lf 117112149942421) (lf 1004413780866187334) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982748884) (lf 1098986069003108388) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9731956877) (lf 131951059927056) (lf 9731956877) (lf 9731956877)) (node (lf 1378164161762451474) (lf 1004423672310235144) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 12839492374438441861204) (lf 747672308155727880) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245757) (lf 990899676335603760) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111115) (lf 117659019165736) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 1062930883168428052) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449927719) (lf 828739301008506892) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 9003002008747719229510) (lf 3227907) (lf 3227907))) (node (node (lf 30239321546759) (lf 138550143057966) (lf 30239321546759) (lf 30239321546759)) (node (lf 1486246157188947978) (lf 108858027065392) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7584210991) (lf 7748434233061047418900) (lf 7584210991) (lf 7584210991)) (lf 3391803))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 56628003266567) (lf 9297996778346138517550) (lf 56628003266567) (lf 56628003266567)) (node (lf 128656686538890) (lf 115455096930352) (lf 128656686538890) (lf 128656686538890)) (node (lf 16175194319) (lf 8117396136133673811988) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033287691) (lf 3441009) (lf 5033287691) (lf 5033287691)) (node (lf 59926403964965) (lf 136353267253326) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416773) (lf 1062958370959122502) (lf 16443416773) (lf 16443416773)) (node (lf 7986798679) (lf 1098993765584617508) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715081) (lf 92369446043676) (lf 10805715081) (lf 10805715081)) (node (lf 133603213598867) (lf 666609717040283660) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103322218715) (lf 8707610875103090622472) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 1062958370958917680) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 138549740404776) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 105014769303588) (lf 1548349) (lf 1548349)) (node (lf 1892551) (lf 990868890009763852) (lf 1892551) (lf 1892551)) (node (lf 3350935) (lf 9003074078436385194076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531660455) (lf 131953610063926) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16107962574) (lf 909832140035276850) (lf 16107962574) (lf 16107962574)) (node (lf 16175194349) (lf 9002956945263654748180) (lf 16175194349) (lf 16175194349))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125901) (lf 136354475212896) (lf 130303739125901) (lf 130303739125901)) (node (lf 118211661586583) (lf 1062964968028889170) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693419988264583224) (lf 8707755006783841157158) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 7748434236364146507923) (lf 102265050841116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 860290892316508172) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 1062924286098276360) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 9002902918560800620594) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638221) (lf 117659287601196) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135011022429847708) (lf 122609103093796) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 131956832239784) (lf 1062926485121531916) (lf 131956832239784) (lf 131956832239784)) (lf 3326229))) (node (node (node (lf 2617368583) (lf 3293523) (lf 2617368583) (lf 2617368583)) (node (lf 12416524455) (lf 119860995244116) (lf 12416524455) (lf 12416524455)) (node (lf 120410819158163) (lf 1062954527768805432) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 103358119936036) (lf 16577880275) (lf 16577880275))) (node (node (lf 774704907479523466) (lf 6420223621556246741008) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384971431) (lf 12818571300) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357895706) (lf 7748263089678137262088) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018041) (lf 8707709972986590625834) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838659591) (lf 94569274638376) (lf 5838659591) (lf 5838659591)) (node (lf 466985) (lf 1062926485121916940) (lf 466985) (lf 466985)) (node (lf 876645) (lf 7305793433487435923464) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 8117459206319666413624) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 131952938975276) (lf 188431) (lf 188431)) (node (lf 1459221260487139332) (lf 945847187588923430) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15772246187) (lf 9003001976861882023948) (lf 15772246187) (lf 15772246187)) (lf 3178789))) (node (node (node (lf 2751602697) (lf 3473761) (lf 2751602697) (lf 2751602697)) (node (lf 102815948431499) (lf 123157516910646) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045637) (lf 945863686705791044) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320661) (lf 1098979471933243428) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745222791) (lf 100065222246416) (lf 11745222791) (lf 11745222791)) (node (lf 7583703085) (lf 122604673695752) (lf 7583703085) (lf 7583703085)) (node (lf 1810525) (lf 74770012209160) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1098979471933243440) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 117659019165736) (lf 3959660571) (lf 3959660571)) (node (lf 11585104750433446281242) (lf 882786897200971796) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7315693605) (lf 666609713886167052) (lf 7315693605) (lf 7315693605)) (node (lf 1056865) (lf 8707755023276515573828) (lf 1056865) (lf 1056865))) (node (node (lf 8191210140627507527822) (lf 9298167914032467279916) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 126457663250566) (lf 990896932791222314) (lf 126457663250566) (lf 126457663250566)) (node (lf 139104127590573) (lf 8707628896098669903892) (lf 139104127590573) (lf 139104127590573)) (lf 3359023)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 10847144912192706764806) (lf 123156980039726) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12322920488879339913230) (lf 129755190755376) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 7453331363877431509012) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 3539313) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 131955623329876) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510330671253) (lf 945866978798223434) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 828753594659766310) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 94568469331996) (lf 5570207763) (lf 5570207763)) (node (lf 133053390676114) (lf 122604942032908) (lf 133053390676114) (lf 133053390676114)) (node (lf 139103053766813) (lf 6789167505832317108232) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224522429) (lf 1098989367538040880) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10478164998020038606868) (lf 6862972516317008347180) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723570860077) (lf 14965669924) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 8707610877302113878028) (lf 16577781959) (lf 16577781959)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3539273) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (node (lf 16107962512) (lf 1062954527366152242) (lf 16107962512) (lf 16107962512)) (node (lf 17248952557) (lf 828753594659684388) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887652997285959254020) (lf 3441021) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129753983303820) (lf 138555109113976) (lf 129753983303820) (lf 129753983303820)) (node (lf 16711868629) (lf 1062970465587028060) (lf 16711868629) (lf 16711868629)) (node (lf 16712130805) (lf 882798990016774186) (lf 16712130805) (lf 16712130805))) (node (node (lf 117108525670547) (lf 119857237147676) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418967) (lf 891817738975625228) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827031) (lf 8117369107938839773192) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 9003074055346641010738) (lf 974943) (lf 974943))) (node (node (lf 121506572181645) (lf 100067101294636) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 120952655151140) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 7231952416195958210572) (lf 1925227) (lf 1925227)) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3539287) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (node (lf 1089990970954121427) (lf 882808887433527356) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16309182643) (lf 115454224236580) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 8855193839290336739344) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664260750) (lf 860264503768612872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003542139083) (lf 666607514057605128) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 8707755008982864412714) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 8855211866882985787432) (lf 12282159239) (lf 12282159239)) (node (lf 12416630952) (lf 105013292859412) (lf 12416630952) (lf 12416630952)) (node (lf 942187) (lf 7453376393276635529224) (lf 942187) (lf 942187)) (node (lf 1827007) (lf 9002956965054864048184) (lf 1827007) (lf 1827007))) (node (node (lf 1319067) (lf 7896134299634698403884) (lf 1319067) (lf 1319067)) (node (lf 125358554259588) (lf 1062972118746890278) (lf 125358554259588) (lf 125358554259588)) (node (lf 13429788193594314408036) (lf 828743699055018004) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309861))) (node (node (node (lf 92918464454791) (lf 3162467) (lf 92918464454791) (lf 92918464454791)) (node (lf 837765199746654346) (lf 8265123229802647207990) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832804051) (lf 990899676537126980) (lf 14832804051) (lf 14832804051)) (node (lf 136905641205973) (lf 945859281344233508) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1187857) (lf 100065222246416) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 882810539452432392) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725718605909) (lf 882780298319003656) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 945859281344233520) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 100066832859176) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 909808494965243924) (lf 138001394393267) (lf 138001394393267)) (node (lf 1941733) (lf 7231790286609372577804) (lf 1941733) (lf 1941733)) (node (lf 17249018097) (lf 8117513256112264724548) (lf 17249018097) (lf 17249018097))) (node (node (lf 1315075283132653572) (lf 100067235512366) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 22012280900) (lf 1098983323848310826) (lf 22012280900) (lf 22012280900)) (node (lf 1135039063399415980) (lf 882786895388868628) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3195187)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 8855446057362144362542) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040714439) (lf 134148203995184) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 9002857866071852417044) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 3342709) (lf 13624270987) (lf 13624270987)) (node (lf 59927477755949) (lf 123159664394326) (lf 59927477755949) (lf 59927477755949)) (node (lf 12617996332616565440534) (lf 1062960575552520266) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880247) (lf 7231952430489609371686) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 100066027552796) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 1004396184787566604) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053717661) (lf 8707628889501600137224) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104127525053) (lf 1062970465587003440) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386186389) (lf 8855220876281263800364) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107741) (lf 107764957872164) (lf 8389107741) (lf 8389107741)) (node (lf 16175128745) (lf 8707628891700623392780) (lf 16175128745) (lf 16175128745)) (lf 3375377))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061863) (lf 1736788) (lf 31339370061863) (lf 31339370061863)) (node (lf 12470404365078758055954) (lf 882806688410271800) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7852679219) (lf 93461709930532) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049483) (lf 3383707) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 8265123242996786741326) (lf 1433647) (lf 1433647)) (node (lf 15034138836) (lf 1099008064269221996) (lf 15034138836) (lf 15034138836)) (node (lf 17249018101) (lf 1098971775351783466) (lf 17249018101) (lf 17249018101))) (node (node (lf 116558702747794) (lf 138548935098396) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925142) (lf 1004413776973873164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922204) (lf 7453313342881852227592) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105591) (lf 8707709980683172020280) (lf 2105591) (lf 2105591))) (node (node (lf 8117288054694580748428) (lf 9297978762848117375020) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175925887434800) (lf 129757338239012) (lf 175925887434800) (lf 175925887434800)) (node (lf 16040960235) (lf 9002839847275296391180) (lf 16040960235) (lf 16040960235)) (lf 3473693))) (node (node (node (lf 11208351879) (lf 3244381) (lf 11208351879) (lf 11208351879)) (node (lf 32438747488267) (lf 138553095848026) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970954113170) (lf 1004423675799896124) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528306159701) (lf 1098976173398310948) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3154239495) (lf 94567664025616) (lf 3154239495) (lf 3154239495)) (node (lf 62125695688749) (lf 1004384089891045384) (lf 62125695688749) (lf 62125695688749)) (node (lf 120410684874907) (lf 6936642379230459625480) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 1098976173398310960) (lf 16980599003) (lf 16980599003))) (node (node (lf 1543675913) (lf 8264925063722461151272) (lf 1543675913) (lf 1543675913)) (node (lf 136351858475176) (lf 747678908379611156) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990885) (lf 8117477194329896861704) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 8117450201319434911804) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 8265096202707324796972) (lf 1269911) (lf 1269911)) (node (lf 6912925767) (lf 860285396771553322) (lf 6912925767) (lf 6912925767)) (node (lf 13429788191944845590572) (lf 990873288056274964) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227943))) (node (node (node (lf 756683911430455428) (lf 3342691) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053944579064422538) (lf 136351925076026) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510330785989) (lf 1098986074036666436) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982863572) (lf 945863679390810148) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1225005488064806924) (lf 117657408552976) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 32439284424723) (lf 945830694914506760) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332555767837) (lf 1062924286098178056) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 891820483057057840) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 102265856147496) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 990873288258060308) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 9002677717688710758412) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 9003074065242245660740) (lf 3162371) (lf 3162371))) (node (node (lf 1315106069726666756) (lf 119858445107246) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1486246157188972619) (lf 103360468844592) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7584211051) (lf 1062930883168043028) (lf 7584211051) (lf 7584211051)) (lf 3359031)))) (node (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 113261912113206) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079631) (lf 882803389875388466) (lf 16175079631) (lf 16175079631)) (node (lf 13577380161132323242032) (lf 9002902902068126203924) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 123159932829786) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134423) (lf 990907379560972370) (lf 14430134423) (lf 14430134423)) (node (lf 9150697582724241866934) (lf 7453367402570055188518) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 860285394758287372) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1135030266232520860) (lf 882780298319101960) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513899808129212) (lf 9002839868166017318962) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730843) (lf 102266124582956) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 108858027065380) (lf 139100905906333) (lf 139100905906333)) (node (lf 16711983273) (lf 882782497342357516) (lf 16711983273) (lf 16711983273)) (lf 3522833))) (node (node (node (lf 882786900221427845) (lf 3162451) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26940786647049) (lf 1966192) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410953392339) (lf 909832140437930040) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 891806189405683748) (lf 16577896691) (lf 16577896691))) (node (node (lf 95118293049477) (lf 6346382602065745772560) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049810471) (lf 9298167936022699835476) (lf 61026049810471) (lf 61026049810471)) (node (lf 16644833492) (lf 630578717843881992) (lf 16644833492) (lf 16644833492)) (node (lf 16712114361) (lf 8707691958588081111082) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237015) (lf 8265123215508996046876) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 990896930777956364) (lf 3825655849) (lf 3825655849)) (node (lf 15101304993) (lf 9002839845076273135624) (lf 15101304993) (lf 15101304993)) (node (lf 2056439) (lf 8117450199120411656248) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615890572) (lf 116559775957036) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175930450837552) (lf 860288695038050342) (lf 175930450837552) (lf 175930450837552)) (node (lf 16040943819) (lf 8707754992490189996044) (lf 16040943819) (lf 16040943819)) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380184383498) (lf 102266795671606) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 51132995624981) (lf 891820484734795844) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681444) (lf 909828284765110308) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745239183) (lf 9150359758868735950864) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688721) (lf 747672311309844488) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191345281055680184474) (lf 8707529810309797806088) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 909828284765110320) (lf 16846250203) (lf 16846250203))) (node (node (lf 153935386165256) (lf 102265856147496) (lf 153935386165256) (lf 153935386165256)) (node (lf 32439015923739) (lf 860285395295158292) (lf 32439015923739) (lf 32439015923739)) (node (lf 133056612319460) (lf 8707854069482969071624) (lf 133056612319460) (lf 133056612319460)) (node (lf 8658034785) (lf 8707809062073997606972) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 9298122878036193493036) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 882798991828877354) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104127639725) (lf 9002758786880050085908) (lf 139104127639725) (lf 139104127639725)) (lf 3195179))) (node (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 117661569302606) (lf 26941055131661) (lf 26941055131661)) (node (lf 134704470319253) (lf 945864779774967878) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 1062958370958917668) (lf 2023543) (lf 2023543))) (node (node (lf 9731956873) (lf 136349106503696) (lf 9731956873) (lf 9731956873)) (node (lf 1378164162030886930) (lf 1062924286098661384) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 12839366271999406669852) (lf 6789149491433807593480) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180253) (lf 1062957271447273520) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 119858042454056) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 1062972117538930708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7986798631) (lf 846753699786424332) (lf 7986798631) (lf 7986798631)) (node (lf 3260675) (lf 9003074066341757288518) (lf 3260675) (lf 3260675))) (node (node (lf 56628540153895) (lf 100067235512366) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328519692063694858) (lf 122608834625584) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449927727) (lf 9002812830075578630164) (lf 7449927727) (lf 7449927727)) (lf 3506491))))) (node (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 10846928735012546469894) (lf 113261375242286) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 128657491845258) (lf 120959097602096) (lf 128657491845258) (lf 128657491845258)) (node (lf 16175194287) (lf 9002839851673342902292) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 3457393) (lf 2885902347) (lf 2885902347)) (node (lf 33538124898317) (lf 117661971955796) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295802005) (lf 1062972120894373958) (lf 14295802005) (lf 14295802005)) (node (lf 7986798647) (lf 1062970465587003428) (lf 7986798647) (lf 7986798647))) (node (node (lf 720655664502898824) (lf 6715371533333206204444) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102266796662930) (lf 1004384090159480844) (lf 102266796662930) (lf 102266796662930)) (node (lf 123709890977949) (lf 9002758780282980319240) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719037) (lf 1098987168514752560) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237020685) (lf 9150593959243499175976) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124077) (lf 122606955348004) (lf 4094124077) (lf 4094124077)) (node (lf 1892519) (lf 1062926485121433612) (lf 1892519) (lf 1892519)) (lf 3408135))) (node (node (node (lf 2483134469) (lf 3424585) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583082487942) (lf 136351656640566) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15034073232) (lf 945860937054306354) (lf 15034073232) (lf 15034073232)) (node (lf 1974511) (lf 9003001981259928535060) (lf 1974511) (lf 1974511))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 138553498501216) (lf 130304812884109) (lf 130304812884109)) (node (lf 135804116066455) (lf 1062972121699680338) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693423836756623416) (lf 9002902911963730853926) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1220629) (lf 113260167282716) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 846753702135431180) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 1098953083654111240) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 9002920932959310135346) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682637) (lf 123156845821996) (lf 121506840682637) (lf 121506840682637)) (node (lf 1135011022429847708) (lf 115461539381284) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 136354878750888) (lf 1098955282677366796) (lf 136354878750888) (lf 136354878750888)) (lf 3375385))) (node (node (node (lf 4764852231) (lf 3342675) (lf 4764852231) (lf 4764852231)) (node (lf 11342766217) (lf 123159530176596) (lf 11342766217) (lf 11342766217)) (node (lf 133605361377491) (lf 1062950674377728056) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 107756703318052) (lf 16577880243) (lf 16577880243))) (node (node (lf 774704907278172292) (lf 92368640737296) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384971407) (lf 12818571312) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439179) (lf 8117197971152999383048) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039993) (lf 8117450191423830261802) (lf 2039993) (lf 2039993))) (node (node (lf 5838921751) (lf 6715389554328785485864) (lf 5838921751) (lf 5838921751)) (node (lf 991289) (lf 1062972117002059788) (lf 991289) (lf 991289)) (node (lf 942181) (lf 7453367386077380771848) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 8707755016679445807160) (lf 2023615) (lf 2023615))) (node (node (lf 778263) (lf 136350985551916) (lf 778263) (lf 778263)) (node (lf 15302557893) (lf 990883183862710310) (lf 15302557893) (lf 15302557893)) (node (lf 9224444023324234301610) (lf 9003074034455920082956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195173))) (node (node (node (lf 139273) (lf 3490145) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 131953610063926) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995510293) (lf 945863680263340100) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576213) (lf 882808885621522468) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892706439) (lf 1179664) (lf 13892706439) (lf 13892706439)) (node (lf 62125695672337) (lf 860285394489851912) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332555817045) (lf 801715503818375176) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889558125) (lf 882808885621522480) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 123156577386536) (lf 6107144219) (lf 6107144219)) (node (lf 11585104750433446215706) (lf 891817739512496148) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7852564549) (lf 6567707499954620760076) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 9002902928456405270596) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805813393) (lf 9150666019036560490540) (lf 10805813393) (lf 10805813393)) (node (lf 126458200121478) (lf 1004423674591936554) (lf 126458200121478) (lf 126458200121478)) (node (lf 1135039063399416036) (lf 9002776801278559600660) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408175)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 131953073193006) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893198023) (lf 129749620613168) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 7748479269057321205780) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 3178869) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 136353669906516) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470204565) (lf 990902981514461258) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130775) (lf 882796790993518630) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570256915) (lf 94568469331996) (lf 5570256915) (lf 5570256915)) (node (lf 1089973376620322962) (lf 1004393985764278284) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103322218709) (lf 6936741458422261956616) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527069) (lf 990907372917112880) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164998020038606860) (lf 95669054717996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723570860061) (lf 105015306240036) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 765688905688498188) (lf 16577781927) (lf 16577781927)) (lf 3260685))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 131953878499386) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 1098983324385181746) (lf 1728595) (lf 1728595)) (node (lf 2105585) (lf 846767993437601828) (lf 2105585) (lf 2105585))) (node (node (lf 9887652997286160605188) (lf 3506557) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1062952877763674252) (lf 8043735292514105196622) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16711950551) (lf 1062972122370768988) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554745) (lf 891806189405732906) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117108525670533) (lf 123155772080156) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 1004411577950584844) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827023) (lf 9002812823478508863496) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 7231970454783723536440) (lf 909407) (lf 909407))) (node (node (lf 121508719730837) (lf 7822239236948668891180) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 122610311200804) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 7305739392490930634764) (lf 7315742795) (lf 7315742795)) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (node (lf 32438747504683) (lf 131955757547606) (lf 32438747504683) (lf 32438747504683)) (node (lf 981902380739747986) (lf 945860937725395004) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9224480056519836713138) (lf 120952453464100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 6420241635954756255760) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 630578720997998600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733373595) (lf 6272559592575707807752) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 9002902914162754109482) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 9150359772062875484200) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475176) (lf 81370236092436) (lf 136351858475176) (lf 136351858475176)) (node (lf 1594336947366314084) (lf 8117459179931387346952) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 9445859000902036996286) (lf 8707854095871248138296) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319063) (lf 9150512896649229615148) (lf 1319063) (lf 1319063)) (node (lf 125358554259588) (lf 1098983323579875366) (lf 125358554259588) (lf 125358554259588)) (node (lf 110016824881924623630630956) (lf 846758097832935444) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3326245))) (node (node (node (lf 92918464454789) (lf 3228003) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053944579064430763) (lf 8855446061760190873654) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14295916741) (lf 1004423676336767044) (lf 14295916741) (lf 14295916741)) (node (lf 139104664461525) (lf 990895278289027108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175854093) (lf 102264245534736) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703057) (lf 882780300131205128) (lf 7583703057) (lf 7583703057)) (node (lf 51133398294557) (lf 891787497707962376) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 990895278289027120) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 7822239234749645635624) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 945860935041040404) (lf 103916399583387) (lf 103916399583387)) (node (lf 2007269) (lf 7748299120674179547148) (lf 2007269) (lf 2007269)) (node (lf 17249018081) (lf 9002956971651933814852) (lf 17249018081) (lf 17249018081))) (node (node (lf 1315106069726691365) (lf 102266258800686) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 180324605132808) (lf 105015306240048) (lf 180324605132808) (lf 180324605132808)) (node (lf 1135037413930598572) (lf 909808493555744788) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3227955)))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 9150593962542034059310) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165199) (lf 860288695843356722) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186161) (lf 7748515297854340235284) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416781) (lf 131955757547606) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856248573974) (lf 1062960569982378058) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 7453313359374526644262) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 102265050841116) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 105012756086796) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520916) (lf 9002776794681489833992) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345131228) (lf 1098999263142838320) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230805) (lf 9150368781461153497132) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399599773) (lf 107758515421220) (lf 103916399599773) (lf 103916399599773)) (node (lf 16711999657) (lf 801717702841729036) (lf 16711999657) (lf 16711999657)) (lf 3440913))) (node (node (node (lf 10000375941) (lf 3359055) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 1753174) (lf 26940786663433) (lf 26940786663433)) (node (lf 12470512451469814947858) (lf 1004410481391730744) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986896947) (lf 828755793682972708) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189349415) (lf 8265105231896812109908) (lf 26941189349415) (lf 26941189349415)) (node (lf 136354475983060) (lf 1099008066416705644) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018101) (lf 9002812842170206535722) (lf 17249018101) (lf 17249018101))) (node (node (lf 116558232961156) (lf 8043735265026314502172) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 945860934504169484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193522637217886) (lf 7748461248061741924360) (lf 193522637217886) (lf 193522637217886)) (node (lf 2105583) (lf 9002857885863061717048) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939732) (lf 7822257251347178405932) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1441222253529727024) (lf 134153237332004) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16846266603) (lf 8707709956493916209164) (lf 16846266603) (lf 16846266603)) (lf 3490077))) (node (node (node (lf 13355835527) (lf 3277149) (lf 13355835527) (lf 13355835527)) (node (lf 58827831894059) (lf 131956428636256) (lf 58827831894059) (lf 58827831894059)) (node (lf 1744981) (lf 1062954528037240892) (lf 1744981) (lf 1744981)) (node (lf 68727597867109) (lf 846777889042399268) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301985295) (lf 7822194185559232315408) (lf 5301985295) (lf 5301985295)) (node (lf 3288719401) (lf 105012487553032) (lf 3288719401) (lf 3288719401)) (node (lf 138003407855771) (lf 7305577260705321746440) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 846777889042399280) (lf 16980598971) (lf 16980598971))) (node (node (lf 3825377289) (lf 8855220874082240544808) (lf 3825377289) (lf 3825377289)) (node (lf 16644513960) (lf 860280997248581652) (lf 16644513960) (lf 16644513960)) (node (lf 1925351) (lf 8707773004689676255240) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 8707746011679214305340) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 8855392013067104190508) (lf 1269903) (lf 1269903)) (node (lf 56630687883271) (lf 860288695306485802) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314358828) (lf 1062930883167944724) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3309863))) (node (node (node (lf 92368171745412) (lf 3178861) (lf 92368171745412) (lf 92368171745412)) (node (lf 1417261) (lf 8043735281518988918842) (lf 1417261) (lf 1417261)) (node (lf 134705007206611) (lf 1099000917779185732) (lf 134705007206611) (lf 134705007206611)) (node (lf 1117027414004498644) (lf 990899676335603748) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1225005488064806920) (lf 119856431841296) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 63225878470707) (lf 1004418174752014344) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057693) (lf 1098953083654012936) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 909834881834975280) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 113260972589096) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 1004423673115541524) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547845) (lf 765688905285795852) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 8117513257211776352326) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 123156980039726) (lf 1368103) (lf 1368103)) (node (lf 1486237360290619402) (lf 107764957872176) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7584211047) (lf 1098959680723877908) (lf 7584211047) (lf 7584211047)) (lf 3424567)))) (node (node (node (node (lf 1409359877) (lf 3260743) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427527) (lf 116560447045686) (lf 127005338427527) (lf 127005338427527)) (node (lf 15101190289) (lf 1004410480989077554) (lf 15101190289) (lf 15101190289)) (node (lf 1657395039200722992) (lf 8707773011286746021908) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 131956025983066) (lf 59927477723149) (lf 59927477723149)) (node (lf 16577650887) (lf 990907373118521426) (lf 16577650887) (lf 16577650887)) (node (lf 2039929) (lf 8117450189224807006246) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 801717705861644300) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232471708) (lf 909801896485978120) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9335178535360133824700) (lf 9002857882564526833714) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521223348365) (lf 1409068) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916332482716) (lf 122608834625572) (lf 103916332482716) (lf 103916332482716)) (node (lf 16712081577) (lf 891789696731316236) (lf 16712081577) (lf 16712081577)) (lf 3178773))) (node (node (node (lf 1105927) (lf 3195219) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 2031736) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605092925651) (lf 945860937456959544) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 1062942977795899428) (lf 16846332147) (lf 16846332147))) (node (node (lf 6346382602072256233604) (lf 85771570872336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142328842871013457934) (lf 8265123247394833252438) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1794139) (lf 6789032397843495747592) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 9002839863767970807850) (lf 16712114361) (lf 16712114361))) (node (node (lf 188423) (lf 9298140883638609985564) (lf 188423) (lf 188423)) (node (lf 466999) (lf 990868890211549196) (lf 466999) (lf 466999)) (node (lf 2105569) (lf 8117414143935113560072) (lf 2105569) (lf 2105569)) (node (lf 2056431) (lf 8707746009480191049784) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 117659287601196) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 882810541465698342) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 8117513225325939146764) (lf 16040943787) (lf 16040943787)) (lf 3473695))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 7822257256844736544822) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158341) (lf 1004411581708681284) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 945857082320945188) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892722831) (lf 9297933711458680799248) (lf 13892722831) (lf 13892722831)) (node (lf 3288703017) (lf 860280996443275272) (lf 3288703017) (lf 3288703017)) (node (lf 9224371956933029675162) (lf 9002677715489687502856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 945857082320945200) (lf 16846250171) (lf 16846250171))) (node (node (lf 153935386148872) (lf 1376296) (lf 153935386148872) (lf 153935386148872)) (node (lf 67623924949035) (lf 860288693830090772) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 9003001974662858768392) (lf 1876069) (lf 1876069)) (node (lf 1056889) (lf 9003002003250161090620) (lf 1056889) (lf 1056889))) (node (node (lf 1564823) (lf 8265123224305089069100) (lf 1564823) (lf 1564823)) (node (lf 127007486173319) (lf 1004411579963850794) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104396091621) (lf 765693303735009300) (lf 139104396091621) (lf 139104396091621)) (lf 3244331))) (node (node (node (lf 2885787659) (lf 3342701) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416811) (lf 119860592590926) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832804037) (lf 1004418178912763974) (lf 14832804037) (lf 14832804037)) (node (lf 8121147495) (lf 1062960569982205988) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520417976457) (lf 138548129792016) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619585683) (lf 1098983321566609416) (lf 102816619585683) (lf 102816619585683)) (node (lf 105181121531399715726983196) (lf 7231871349203642138632) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067180221) (lf 1098986069003108400) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618171440365453450) (lf 123156577386536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1098983322371915796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6912794663) (lf 882782497342259212) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 8707854110164899299410) (lf 3285391) (lf 3285391))) (node (node (lf 56627600613383) (lf 7822239238048180518958) (lf 56627600613383) (lf 56627600613383)) (node (lf 129207314800843) (lf 111063492804656) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 6936804515414115024916) (lf 7449731119) (lf 7449731119)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p36526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ac2705017875a405a878c0391f993f3e01d8fcea1df15bc33950ed82b643ae43187a9913a1ea2874c1190271439e2ac86728fef22743fb50e582e206ca871c817112543862418134a1bf1e8c44943cf8aea0f3a86ec5d90bbe157286dc05d0b220fa286cc0e501c2006229ac5210eca14d286bcdf31dde06146d14f9582f23e5286ac6d50a1a1c6a869c39109ea42ea868c3af01ba3fca867c389219b05940c64f6d88c63db2865c56d0b4d1ee640787b8a1931b5c1be4dd19ba639d46e8845d1ced14de2908536a18f00d41e650c58b0e169a861c6030c0215727c0c8631137227444d4cc1817606ea65cccc11f0206240c58cb89f03336c0c28cc69a7f161c2d14cc199aa33040c38d3e9ee7389c7b984611f01430639a873d0e2d42fe3b485e30e3142f677f8df708c23c4a85dc5210eca14d482a83baa17317142ae437f87560dfa3f1c8010fc525ce1a2833f12e542de08c8452a16b005403844b78a5a14a425b50b380a208a2858c52b0a5a1132857c58f0b161d3a856c25f06f942ae14a829f1af142a608c84509bab1b5c1bf4dd3a152374c22c8dd4a153119c2308e80a09b1da482650a78b0a0f92852c58704490e061d58380a1470eac36b8380a14305c40dc509f8b8a026c139509d8a2610b2167c3af059d426e84d8d951b2609fc6db4d959f1209ec6ca509b9b1e366c1448da4a1330b2c84bc60f0c16157284ac07f04b9289e19f8347144d424e1d5863f0c860e0a848c0292119423e044825ca11b158c1e2481790ba205a3d1c85d0f45210e2b48843107a220445187cb111e07cc1a4865ea1171afc1ab50898e26421e2408674a10b061c807904310321e9640087a4a107155c2ac86e29f6b16447da50818ada161c832507f8bf60b7406782bea0fb1d641dc4721817602d43908055003140f62b08021207941ee2b086ed0ba941e62b285b100fe40a412d8fdf0f891b0e83287670e9d1ace35986c30e9d41de168809501d2101283ac08904b53a561308263080d1fae45187ea9c633a5411f82391c613a5674a82331cb13dd683a85690aca3dd283ace790ac239ea839c55d0cc6179a838c12308a941be02b80e907d10c0e00c8fbb06060cd2836c091080541ae0b9816f080541a629685f1003205b40f247e5916a1f92833c8610f6722ac3d950658da61b442ae5063921e13ac4e040c98b7a184a062c0c5001e0322830c0910809417e2e084010db2157282ec6d50a1a1c7282dc091080d416636c844309bd415e2b685b90bd54156405886790d2219a829c0371f220062828c6cf02d60d92827c3ab0dbe4136300874ea09714ac1d586e10e9d412601d83caa08f19ac38d50458c9a048c18541bd8c7a15743468676837706ec0e681bca05b153c81685d4a08711ac085812aa083025c2ab8275207f05d400c503d853607d281dc101018140e636b874ea06f1da438b503590f21f22819c6eb0ba940c62a883e4a05f153c816c877114621b2815c6eb08d21982814c027053a07d2813c5af0ba1409614081f4a04716c414585d0a04302fc0c9819f03c9407e1b781e4a03b204c43cc89710f1406e0d280ff017d406637686608eff1dfc4488660a02f1a6c0a88334905f20bc4518810a02b18542145013905e228c3e25011801e0f2a807c567005a11ac1e2500d8c52188c3a7500b88c6043409550098ad207d2803c1cb0a6a1eec45a885ea00b04ac801c7cb0f4322043d05001905e228c3c54fff8d561ad43a74ffd82861a047fdc15d0d4e3fe63d68869113d3fde24481349feb07440e782cf0e8a0cda7f9c607059d3fc60a08683063a1a9c7f7c7f5116a226209dc6d509bd04d609d801102693fb67f68291051e33227f6ccbb052e33d203dc08f017d01e603d800d00f13fae2d08fe98d621b043a74fe78b0e091419285d780b208a22e9c5d70a8a174a7f2cf9102613f8e2d785d49fc3171404d84049fa71b7c1be4f91822a044c0f242cd875e0b323ecc52f0c22106a390c193033e02d40f281130fb11c7e38f87330e411f6606080190326067c7c847858f0a1f62410c85d10411f6e7e987da91071cc430f88b3116a220a40dc8a3105d1dde3bb881a9fbf228c3ed4fdd80023f6e2d8825a903b1dfc42147f18efe1fc23bcc77910393f6624383c8914b16bc1fc47d38fa622943f64fd78baa3f564178fd3914621da7e8c8a50fa53f3e2bb8fca9f9b15c41e54fcb891e0f32164c3af05913f260118021003a006c7e283cb1afd3f1e3e988a50fb93f162b88d7e8fa3228c3e84fc38fde1f7e44b87de9f83046423981389f7f21943ccc8890f313ef60f380b7036917c60a5814f003117b62f885530bd93eee0a6814900313ee636a817309bd3ede06782d901ed3ed602e82289f67070436683670dea1fe445a88a68cf701b403780188ceb19ec2aa86749f633ebc6c7829d1d653ebe148828f04f236527d6cd791ca20a2c71a4fab858609b26c4ce8b1ca60a5c6c44fa9853a0a446d34fa79b6203c469c4fa5822e3e8e321830a9f43073c0ea81b89f3f05bc0b984069f3b07440eb81b89f37119422c8f4c9f330c7c1a84f978ab20c041154f958e761ccc13283809f2701547c8c05903c93e3e01c83ce9f1b00dc09c4f8b9f163e3400e80211ac53e367c58ccd004e32e27c5c01f004a00ac65d4f89853e0a541448d8e9f0f0a2414a829b1c69) (ReplayFast.packedGroup 6 0x47763fd8804a3b7023c8ecc5bb04e146161cd9184a3af05c46ea51d58c8619da8e9c51303d242822d5c6cf0fcd16a62d485510b553a56308910101d20b3c74a8211042647461f3841aa39f37cc0d58da2a39b039410d82cea37f46fc0bb8306a39710a483fc61120fd47268808428a38f019c0ae51bfa08a46fc18451c58b8609ca8e1c1bf06cd1ff63fe818ca3832a9427b8932a37f192c26f51bd806601ca8ddc149066109ae164826b1f7546e68428072a36f0bfc86c51b582da04b40da51b3822e0c1a8c3c455092120de41b8849230e10327d9c24f1f6542ae3ab90aaa363436416746218be6188283fc0e9059d1f9e127907f0fce0d9a8d7c015026145568aa8838a35b05dc0f247fd8f6e1ff23f3c7fb0fcd46ae01b80bea353098416651a7841e0b2c164874503ba0cda880c0e9220146963c98818a3471d0c38e43cf80720f3a8d0cf91026d45d61d59174a33f00cc8428018a33b00d41e4519b8f52201c1de5199822e04da8cbc5530ab619da8c8c265232146563db880aa3271cfc899519185fe00628c7c16d02de19ea8c6c0b720d145860b29160a31705b40b78018a2c30e3c8b05189828205728c3c72b092d43e6194830a80d301a487c518582e2428a8c1c16d025a06da8b8c5fb019e217c43287e50f32221c83f917101e9460639a873d0e3945fe2ea879310fd45f62448136a2f71dac36b871ca2f304642398136a2ef1a4c3a751758db60dfc8b9c6470e9d45c6145861ca2cb05c48b2516f805202b28b6c05300e545ae36a85050e3945a63ba87c503e91a1e826838f0d0d459e12f87330e6e0e040eb9132a2cb097c899873f0701458e0b291618d9a0d9a8afc5bb04dd45762bb83cca2b71d9429b5159905221928abc20f066e07747f951559096125a8a9c06701ed188606581c10c4145464338532a29f019c875c53721d605728a6c0390791452e16482cf0c1609ca8a4c7a90f2d451e3e788189f7f3efc29b514584c6171a8a1c3b9221a05728a0cfbb066d44fe06b840ca27b1b84271513b8bc2157289cc0b90166006280dc4e309c210f428f46878d9a059427b87570a42217c43087f90f6622041b38365031a063c37a86f3203601fc2d886350216174443b8fdf0fd61f0c12d82fb0d0e17f44375137806e0302458c5fb05b622c289ac0dd2267097c16648b1a23e443c30e47b98f7222c2898c16b0d9e0d9a897c275055944b62c38226a25715d41e3415f8f52057a894c17309c1449e2c883e6a24b40d42ea4fb38d9a1bd47d988a70fca0afa891c17d0dc21382392c129031918861b3824d0599186e31087250c35446688c91219016219c29b511f8ec60eea88ec79b1015446e06e82cca2331d941dd511781ba440a88ac56f0b4d444e443861ea2231b54270510f901a2232886c7ad1015442e1e983f080eb421403a510990ce222a883c79d01ed441606e825f2207181c16651018c220b3287fc4ab07cd0b062ff82c0a1fb161c85950fb8ae20f1a87cc0f70f3a187a856c81d1029130e36584c2a15714cc37a888110c1426640588670a694216026804f03c91efe3c087be90e3072c438479d8f3a2232038c01300e141e62b68d3ea0eb034407b50739c8e159c729504d8eae411e27b8532a087117c6f650338c0e0b2a3ffc7ff10d540ae091864d0619409600680150271408645687a902b9406e37985610de91c8601b8720a01300dc8104303875a0c0a803c57320e53fd629090069fe30ebc84c4d95852636524b9c561205522ee2b490189173158481948b786863fc245ac6d3209922ce14d90aa91570ebc85648a9868e25ca451c29d20f122760169084912f16cc83a489183a63fd2444c02b201121a62b4902490bb00c480d4851805a410a407c767208d131629184c48f77203c3dd480d901e20323ffc80f0ffd1ebe40787ae8f3b203c3ce41cb90d2072a3dbc8690f6d20ee434883a905721a4428479b90d21e6a400c86910551eb643487ac8017200400547cf90021f3a3c9c8010f251fce40087f28f0321743c0485990ba21623c8c85d0f21211642e88448f0722243c148879112221a414c8891051212e44e884a904f22744134881915622a2427c8ab109d1fee45587fa90df22d44374787916a1e1a424c8b5109120de45a88368ff322d43fc47f5916a1fd243ac8811121215e440885690ab225c42a4831912e20c23f4c8970fd11e3644b878c8f87228c3e1477591461dd241ec8a310791cc645c873090e722dc398487191761cc2437c8b30e61153e438854e90db21bc2a747c390da153a3e0c8750a9d1efe439854e83971f040e547bd8f7e072a3ddc7c303951e263de81ca8f0f1eec0e5404b8f0e012a3c1c7890095002e3c1800a8f031e04005477d8efa002a3bdc77b00151dd63ba800a8987148c26144958a4a125224bc525092d1036293840c8a67148429950c98756432209dc52b027537561d58dd4a1ef1d941de508f8b66423a838c64d20e140a62b29028a063014c81850598a5641627f9c3af1fe543d601c83ca9fa70eac7e94fb98a1a3ee2879c03b1fb10b2e1d782ca85a30ebc168441b8a5e106a26dc52b09b50cce1d68332866f0eb419b4339875a0ce21c1c3ab07050df61d5837c86f70eac1bd4fab81263eaa254c52d09510cc61d68330866b0eb419a44e38a56138a26fc52b09bd137629584dc89c3)) (q (ReplayFast.packedGroup 6 0x118c3199018a61f2b445fb822f00564984632930f04ee07c43e588750f9a1e8c3e2883d021a4c4423186332016198421c81810dca12fc2788c6b0a721472988c2f325554c3e568822f075a0ebc9298bdb04f20adc467894313160bbc4ca859f132e0d04619824900ce2bb2986c3ab075a46ca12bc20304ae1f0a985c22f04622fc2984c3ab075e4a9a983c24b0b4d4c1622f8c3ea607117c32f5301806204048b652ffa49a32a297ec40f08514bee5ed92f9856e2fda97bc3ab075e16ec95352f5853a07c2979c5b111714bc626083faa5df07bc976d0350ba14bae148828517a14ba6594828317b54b9e92b81f0959b2b34011801d16512b36576802915994ace02891bca5330b742e84adf95c209e456f528b8ade12141e64c898dd63f8a5a9c3ab075e4b5a568cb5325322b449598c8925cd45f60d580c699130eb41d785870456005400690a5048e32248be8afe99134a2c97483eb19114ba61d683af0b0e08ac00a800d22f94b9e9598ad1075a0ebc2c3822b002a00348be8c74a5672b4495992d4a5b31aec2d052b3875a0ebc852824725b24acc5bf525b8902496a96cc157075a4acc57f52678ade1c4c93352b38d76289a568d2d5075a0ebc852822d048e4a2c95992d915a2055c1f58b66a5c71a7c32f4ad195a211ac97152d995da055c5b152b3a5aa0eb41d7858704564294116824725b22e542b48aed004207cc3e5887517ee005400692e70ad24ba40d592b2a5d304cc22b813308e6319431983470cbd4b9e2b48aed004207cc3e6879117ee2ca414780f101524b9603f808117b64a7c63052d9875a0ebc2c3822b002a0034852822d048e4a2c96c92e30046159c1f592df17354b8e2b38ad725c300bc96fc1f325bb1f3496dc81707894b6622b8136a5af0acc15485bb04e94b561d683af214a091461983ad075e4294122824715d24a2c1f58c38a5a718ac2d052d191a20b644c452cf875a289a966c69f144d4b2e65a846519554b262ab85eea58f16c42e8528787560eb41d7826f250e09b2962c2d912854b0e2ab85e6a58304443ba52bf8ae619c42ad85e69ff33fe40ad52bd8b72418295dc8750cbd4ae619f895aa56f0eb41a652b5875a0d42959c3b118954ac62ad8672a55f190408c847d08a14ab60068015026d4aae1d583ad18ea493460d52a984ea0aaa953c08f04e94a9603f80a8a5470404950c53908594a7e1d583af253b171404d8274a53315c494c529b8f8a07ba94ccb53075a0ebc2c3822b001a0f2a94bc5b307f14a563ba87c503e523ee47082db11f54a4e2ab8404a52316b4830508f86ca423a80ac40b01da4052947c8450f994a363c087cca5170eb41d792898b22017411552878aae004c11552858b72416a941c56503ea40d47f1528180e649fe00980c0891b00ec24683c8a4fb0aac063527b81021f343c880aca4f3103c7f05277898e416a93ac05307cd49ce04080aca4e315dc1e3526f8a7212d2936c1810dca0e92245c577091519763e588750cb949ae01c9254a4d314e428c52678d76499632086708917122c7c752638ea622da930c3ab075a048c326830ea4bf16e42f3525d8ae248ca92dc5390979496643c85cea4af490c05452558ada0f2a929c3ab075e3f625c0c3ab075e457a5a9cb53170149460d5839ea49f0b644fc524d8c860c22518c3891461492e03f80aca49314e428f5247802e04da922c6e50cf1490e3c687c8a46b48d40f94b5396a649061d686c706a148fe320923d8ade19da91dc033177548e61d6922f8d7e0d428cec6410e1e19e248bc91707162482863c71507453f66047826c979f12648544bc389322efe2c283e6977b18ec088843696a72ef41d68a270d762d4a5ddc119026d2ee62bb8485218d2d4e5de8bcf24722d4c5dc801b005e3f645df4bb9977a2f3c1d68a2724722d4c5dc922f177618d42b4869f045a07cc3e588750cbe115c91d919d00662efc09b845f02322f0a91dc24b177148e61d68a27177216749178bbb0c6a15a434f822d005607cc3e588750cbe115c23583c7177d48be5dc822d07560eb418490452366190c5e18b53179e118c015856903e61f2c43a922f0d3e0d445138bbca46f07d491ac65f245b21d43e54bb9875a48b44ad83af177227b2919c035079548c638883a0a45f0eac1d683090c62190c32f8bcea45b0eb41a6833f177948ae32090b697730b5c5dc52298d9a21ba913d14703e1112622484a8a2e7192c8b952258d9a1bd28d4c01921b246a2911c02b03d948862bb90f4a43f199c3379096a43b0b34167826304261572350c6810d41486e2fd82dd0c3d48662dd85e6a42f1a040a18496a42b05f437084dea427036406d8018a23b44741de52118732428a907c6990671483634481470639482e7388d41047a3bc2904d1e7018d481e8fb8018a40b11c425447b5910e1ed2829c08f20a52af627884ef157947e61a191f8a2c71fe48b1520386860504341831ca40348046cc82911af5480614e82971c8547fe6d9828f1cc547f636685f910dd47ee0a884a8a3f305048f551f7824204740f251f5887a12ea8f9c2971d0d47c620d8424a3df05040a18a62a3db003c0098076a3d71d7487551e9801a004c06351e7875605c40f251e582e20e028c4c067231143e67cb90f8a3c70a0c5c451e19c8a366c1418eaaa3bb06847c843bb86ce47741dd51df86ce) (q (ReplayFast.packedGroup 6 0x27ea12ec02b1596159414d8bd50f8a1f247ef87eb10f209745ed93090b5a155c2e786150b4109760858ad106b616c412c825d05fa0be42e782bd0576021c31b86390ec60c5618a887097c715cc2dc85ee97ab2b440f981f5045e09dc140925317a12ede15b8b58975715ac0179253174f09dc5a6d2dd03e928a651a83ad14522d742358c2f169a48bc60b4b4d96ba11ac617846108ce30a42b5802f15a208c40f987c910f22d341408b8f0dca1c3c6168b9b8b6217525c7c6bb0ce92d366178c270c822f545d39253261230b453bc2770b5a154c98e867894532b441d68a2914ee11842358467169a0c4c50d4b4d974e15ac0178b9b171e0a6c0fa87c910f22d325d3d2f717da2f8c5f28ba18ae646725c7ccb5188a328c5f486410d7e2e3c9844b4d8b5e2d325cdcb9b253e4c2464d8c3d0aa6156c35f867697372fb45f18bd717ca2f8432092770d7e2e3e2a98676969b17543728b4d17da2f5c5c2c6bf0ce92d362ea86e50ba2185498485570aa6156c33c8c4916131b1c2d04a778ad600bc5ab925325ee4c2413b8b790b5a154c2ad81f50f9221e483d85d5248a2dfa514c35b075628aa3a6c80d1141011604283ad171e2e545848b9b172201145148b4d0e9a11ac9178bb68e9b2e4c5ca8ad107560ebc3a68b8506b629da3a6cb9302161d32514c3ab008a2e4c0428b8f172a2c245cd8b9114522e141ad8ad1075e29de98d89ee945300dc92992f7261209dc2d685530ab628a439d86350c762edc5d3847d023242dc33c905d027128a65d8856317264c6456887430e760eb41d786510dda1c644fd902d040628a23a6d25304ee1d324dcc80d077921f63af83bc8f630e544dc474da5ee4c245d885ad0ac629da022c085171e2e545cd8b91008a2e9c58492cd07561d343d883a1073e06ac0d88fb9169a2eac43e8bb10e224a142488ba1158b1304522487d805a4b343a1873b0b92158c38b83c5102e21f23d8d2db16110116584874307561cec0228b4d006e06ac08c839f074604e4153847d08f21c5a022cb09259a042c562889310fa2edc31a80450f6121f643e83ab25b6494c1d08b850dca1c445d885630b62175413f8b88a63b1b942ea52db95a20a845c28b89056e0ebc4f84ac5805a2c241d587a3102e2b145db931d07420a9c96d531d8e224b6e8468bb0958b0eac428804503020e7a3d8c567005a0eac33086e5074a06043c3c12b0f4220541e240458c6a159c016838516122b145688277054e0a845d88b85171216c415b87b112e6011440c83c4808b042c56887a50fc61fcc022812b04b20bec0b281410f0d1ec601692db11251e1e3c387b1031d0116041804500154b3698e8ba708ae0eac9668bab03620e8c3898bb708d62d3408c8f8ca63b117c98cd239176d2e6e58483ab17364c6498e931f174e11845a681ab07454c7e98e931907564b341d181b117554c6698c931d97260ec45c45319971e4c645d38ad106260eac1d683af259a2eac0d8839f054227b498d8b84a59b119c5a6803725994c6622f8459176e1c4c5d54a1987560eb450c838912294b360d58fc097372e3c568831316122e6c2b1856717622edc97b8b8507564b341ad8b9326231c4415383a0a59b0eac1d68a1897372e3c5688313075a287c5c78b9b169a12245db92cd08e62e9a966c63515a20c4c1d6811105f61fac44792cd0cbd2e6e5c78b09263e2c245688313262200c4085931d262200c45688b89046a00b401f801300a62e6c2bf820d0fae1e8c98c531f82024c460ab8ad6942708242a582fa810b02149888a1316114c760ab807315ad4c66095818102ae03040808ad694ef00b41e2881910261e9443c812b072a1752500c3ab075e0e2c5004a13a4c22e9c5ca83ab075a0ebc18391b30612005c5a685590c62156c2aa864304ea2edc5c2931914260e8c1d081b1054e4c745d586eb1761284e5db8ba7172a2d34230874307561d3439d83af0dca4c741cf81b11f722eac2488717250a2e842608a771426093c4e9531d88c209dc1538bb10b624c7443e88930b9e196c30a869f0b414c7640b900ea6330eac2ad83af04ea2e145d38b95169a11845688b9326324c6e15b8b88a6330eac1d789f313de12441c5838913f6145448853138fa2082a988c0852622159c5ca5311810a0eac1d6924d176d021617980850ad615a4955530f845e2c5a61fc02f187e07ca985c01301854a060189280a60f004400b80c0987f4c2c5684ac9878a40742e84085a61e00bc986926115a202141188ac916de4c4c5bf845f0c6607cc3e58875187d4bfe1d583a101760e8a564cad1010a08c4987802f24c20eac1d681f30f9621d4564930708c24bfa983cad1005e08c496f4ac988d62b243188c3f8cbe1a7c9674ac987560eb41844085a61e4c34988926126324c6c920802f15a207dc5648c3f15d2021462483eb0ade30e435d8585260d4c6e98c802f24c20eac1d692b7159230fc042924d1891021604281f2a63349045af52b784924ada98bc6c706a94b4e2b692d2a6270eac1d6924ca6232b44117822d075a0d345f8530fa61a49845688acb165231945b1802b261e4c44989808503e64c561178bf6810b18cc231810d15a21f143e687cb107a1e8c43a84370872402c32f86610d02050c36584f102ce1d4c3538ffd113e010441581cb0eea021426253139652055c0808aeca033) (ReplayFast.packedGroup 6 0x956022818f0ad600bc0fd8457010a2b4412a831704ae4adc573823325bd095e153825d03fa15ac0178ad1075e095c5f68c1304f20d3e15b898884af042c15381fd15a218d41008257046607d495b8ade862f07f42b5802f16ae4b744ff81f485772264353425588ae15ac0178255169a07f46518be884ab07f42b5802f25ba4bac0fa425187560eb40fa81f304ee08b41d0866b069d080e22b83ab075a04ac0c08316831f07ec22b8045010a2b441d583ad18362ca45b1802b0216080c1898c3304a207f45ed8255057631c414281f50f9a1e8c0958181031e31d418bc3a30cd60d420c7c02b010a306c0858b2903fa2f6c14281f50f9a1e8c09587cb10ea1f143f5838515a218d43308973031d0aee0858ad1054e097463a8635262a080212ec3ab246109561d585690aca31d49888c7084a3306c5688b6304060c4c619810b0056312c1288bd50a8a151c2b28c7125ee2f6c140835b24460bf40fc87ef0fbe0962128cc4b18362d8c085802b08ae0eb43e687cb0f4621d4095818918d6120463a83510ad218d4971420395a24c54085802b05ee31d41018c4b04a20aec0f642518216115c3e287cd0fd61e8c17d812b0c760624632847718d5080e015810b15a2094412941fb808a0214568825d03f6306c5948b6303fa00ac0858bdb0406095497c825285f3005c06142f78ad218d40f982fb0fd61f1212ad31515a1094e12987c503e6151c2a182fb0fa60822129c7d10fd6284a101c04504062ca40fe8bdb010a306c0158acb15a20eac1d683af06260c5c619825304aa31d435f89ef0cea0d3c51f835f05ee1c44116875f18e21a8c2b285b1113207cc43787c50af61f0a12acad103fa2f6c231846918ca31ac0d8825504ee0a9c4448c7117ee1f142d8822f1fbe1f4444b825b18c2001493b84c70416156c226857f0932316a12ac3ab073d094e5688b2904a307f497d42039652080c1d789f2840707f45ed92f915a10806015856904ae07ca0fdc25d008a0214568802f0ad607ec58e8b0302160804588820316460c4c11881f30f8a1f443f582fb0a9618c431d820d166e00fc0248b2d07560ebc24c83e708a2155c00b82748407080c233846b167a2d243898b848407021458e82011622042c2b5802f15a20eac1d683af143e28b44f982f703f207cc3e287cf04050806085825115a20eac1d683af143e28b410089f284a3042c2b5802f08c2119c2358b37167a2d24320825116461afc844425195a20c4c11881f30f8a1f443f5881b05f60be42a6854b0412083412a803f00922cb424c83e3089a102c25f84c707fa2cc20fdc1fb04a22d74233846b185228a4617425183f60944233846508b22dfc4db8b6e84a307ec128825308c211ac4d78cb1193a26de2b786410d7619da4d7c46b08c2042c128856b005e2b440d889af03e61f145148ca9136e4adc57f80410eea022464d84c724d126de56883ad075e312418989ed056e304a4d7cad1045e28a4609425395a22dcc5148b7f04a608bc5ac425388be2dbc2b5802f15a207cc12987c50a9215e42bf881b16ce12641f083e70816005422784bf098e2dac04483fc84a715ac017863508be07cc5b787c50f8616b42d9927716d509460fe8b5708ce11ac5f28a2917d907ee0fd81fd04a2094a12bc3ab0f9a1f2c3d18875025649b43304253875e27cc4d182d317a109462b5802f174d07f6150925283f707ec56883af17de0adc4f941fb936e07ec12b856b005e07f45a9418f85f60bf4189835d031e465483e41fd84f2304a0fdc10b0ad600bc56883ab075e18d496e888903e609dc4d781fb03fa07e4501825104a61efa4dbc56b005e309c4db89ff84f22d624dbc9af15a20eac1d789b713220bd4100c2550401095e2b5802f0756095c4ff83c510321f3c60b8277050a0e843888b7893ff022456883af17422f8c0858c4f135e27cc100c56b005e07e41009294935f0eac1d683af14be27fc12789ae97c70eac9888c2c84af095c2b5802f184a2f8c64a828516a52f8e1d5931084af2e845f18c2d0ad600bc12b81f5194709e46064c4f8ad600bc613c27716a52f8e38882a717c521c60888870982f15ac01781f497430a145a14b5383ea095e12b87c4968715ac53bc02f169928a61d581b10e260e8a438c63b08710976022808504ba312c592802f0ad618e43e6881710e2315c846887118ae00bc2b58b610c721f2443c846108d6313c62c864114522f649298a77261128a65b0887118ae00bc2b586390f9221e414285b10baa1b942358c5908c2313c3208a198ade19e2438c02f0ad630645b086390f8a4bdc5ec825708c2119c2358c4f18a22e8462c425795a20eac1d683af143e28b44f982f704ad18e656881f3045e2fca12ec045010a074c0ec825d16522c7458181b3005e15ac15e81f50f8a1f343d1863884072b441d583af040518e60858ad114320c4c591863910e20e2456883ab075e27bc100877500fa2d4a101c20304021f043ba85ad00fa09d2438c3ad10a248bc5a44639875618de4ce838912190af613b828105362c445c08b4284bb01140428a2904ba2d8a15dc2770502494c5ed425d810a306c56883ab075e09745ed835b25f227ba12ec10b00561d0c39d92f7261231c42d685530ab615945ea87c50f9e1fac15d86e50e321aec12e42bb95a20ebc33c8c750c6a1bb43e082fb0406)))) (q (q (ReplayFast.packedGroup 6 0x15a400d800f007600d4086811119a6012c0fa87cb10ea1984372857108fe336c3758cdd021f18ac2f3404b84ee0a641418cd516d6333a005c54721f600d401d801b0b5a043c005810d199a336402587c510360d9406ac47f19b5012e2b4804a801743ec2a3810f0c66115c01a803b003600340058ccd19b215a404080d50f8a012a06ac5570b5a20f43e18775086e124c1eb8b72809740a40fa8cdd050616ec667400ba1f6151c0878457006a006c005835d19e1002e2a390fb001616b43198457003615a43d0804b20522e9c3e287cb0fd620f43e1887505fa0bec21c84370cc2197c36781470686148c373815d0d0a458c3d3404b8a8e15a487d800b0c66115c02588890f8a1f2c3f5883d10ea0bec21b86610cbe0d0c051c7531ff9012e01a8283051e349401a85bb1a11002e22b80350036012c06a85690f42028c3e7800b1112350414185bb1a1d028e06a8569006a012c08785570b5a18cc22b85710036211c44a87c1086e197c34f80a307ae04fc0f9822d0b4d04fe2ab87c50eea02049698d56814700342ab849307ce043c22b80350036353461281448017006c06a856908ae1e8402585ad0c661e943e7900b111207cc0c38283051e028c005813f03fe153c43a881d0cc2197c21c86cb0ea60d2481086f483ff08b42ab8571006a00340ff83d50bfa1f7c2dd87831ab91f7e68589af19f11e0e5b38d248bfb34e46868b671a750f563198457006a006c0068843086e124c1eb83e70289035601a810f0b5a18cc67880d5108220c43de836581024bc206ac457006a10e426087bc809715842d68633009603543e1404b8096006c2b08a030ab600d400887c5040a338c6738adf19d50d7661287bc840b0a7444440d58036043c2ab863308ae00d4006883d086e124c1f380d50eea0f5c6a68ba1028b11fc6a740d581020f546a6404b8036158450185ad0c66115c14580d500961f0a06ac28b0b5a1f1444480d4809701fc7ef90950096096a087c5ad0c66115c01a803b003600342dc85c506ba0bcc0878ccd19ea338c0868561051601fc50187df212a096c06a804b0f85035601a88770fc1012e41e8775087210dc0a280d5040a0f5c82887fb0095043e1ae82f3003600ec01a84570b8a16e42d686330ad21e0c3bd810d021e1f143e58ad319ba333c7ef87c310ea0a7445d88a3212a198432f85fd0d9a1d4c33f88730ff60d921aec03500760d743c18111021a334a3c1c4570ad2003400d80350c6616e42e2877b0f9621d432f86610ea61f2443c85ad0f8a1f0c41e8557087210dc29184930d960f9c422829d11721a14398c47f1a251a16342807f11461dd42fe814501aa08141eb87830e61211668a8d5100fe0f5c3ba477ba05207d41418d1486bb003400d803b006a115c2e285b90b5a18cc56c8ccd19ea338c673810d0ac20a2c03f8b6f06ba1f7c12d877b10f21f8645c87bd88fe33ca3bdc10d0c662104436877b086e051406a820507ae1ef23efc5570b5a1f843ef88450f0221b421b849307ae2d4a5b7c2fd1f8627fa5a9c3e719dd151e01a801b0076337c0868cf721f6115c2a38d61176e2e9a2a3c0351756356467b803b19be043487d84570ae2006c008800f085e16e420384bf184e3f7c41e843910e215342a386311a5e1e846a18b6f16a6345c84a83590619309e87d80350076337c086801b0f3e115c5db812a975700d401d8cdf21f6115c00d8bab184b02040868187098204ac3cf881b107a0fec5f1c54d08712f5631585e70aae16dc2da86b325a52ede0c38bab88fe357a5a9c277053a0a0c6b08d170b762daa3d0c29916a51e3e09587a10f1d1ef63c187bc974f40148144ba188c618cc08681870982402c21c8b79907a1e7a5b9c3e719ad2dbe2dd82a316ce48541394b6b86d209ca5b3c71516b92d8636a84da96bb16ec15185ee96af16ec2f54b53830a40140fa4b4d8b72101259ec4630c6604340c3900b0f3e1e8441e87cb0872222425f84c10506355c68a8b318b8a101a596c39d05652c9630a8b1d8a721092573c5af114a2b9c588c0810151145e28b81730a3d2c0e25e8aff8d1e12d2573d0150ba12b7e1b4830c958b1bac27d48a58102229252fc539151528a63fa8a1390060ee2501d019030a224c3d1900a93ff16c41459094935f0c7c114486f8d3647ea428c5530aa2103c1f287ef802610123e9c0810b5e3f5c1fc47c78736474a31cc0270042330a18bc26502f20dea15ec0370272095e00b80c684ab42b41e24251845e07c2101cfd10f8d080622c8ac483f7131c85b418f808a02140fd8457031e00bc2b582010406094458e8b03164a0af408581f50f8a1f343f587a3025606241c48b3d05fa11dc31d8b3684a315ac017845704a24b7431c42518ad600bc22b8254840715ac017845704a2080c12a8c18840715ac01784570406316412ad2dd17a9080e56883ab075e080c5b08bab16ae0d6c5db89ee840718d42b5802f15a20eb408582030c721f143e587eb10ea0bec32f83130d3e0d446184203821618d42b5802f04062f52128c56b005e2c745818b25057a2d2408581f50c6a080e3e287cd0f961fac3d1887505fa21441c786608403063c0fd8045040215ac017845725ba15ac61f4201808a063c2b5802f03f6115c0428255163a2c0c08582011692080c8018250840318d4085856b005e2e9c568930f0401) (ReplayFast.packedGroup 6 0x39c497d824919ea15c473c8e8b0e7e1cdc38c88bd13d21bbc1f58e871cfa14e420a8424917b39c439f87370e324bec745859d0492091416d82ef11a6242c30888bd25de26ac1ca931125e202dc486490b8aa615443098271119e266406f808f072a041c0f3890a931b226c44248bd91be237437783950cb23a1c45e88d70a2210aa469c8d323ca4c3c48583951331234e469931513320e2c4c6531581ba0b22469c8df0716234a988c8d125be4bc2987c38103ae0b22984c865110e186297dc6c70b514be61a38a3ea5ef0ec473152f5811e030a3bec0810ef94bce0098072a5e30374083839503ce2432975c1cd03ae041a96fc5550aa61cfc3a492df011e09c406380c3058e05c408192eaa5df1cfc39b871913394bae1bf91e706424b8e08d830aa5bf0e048f28179018d26764d5838b13394b7667a92db820200c406152cd83ce06ca964c41120c149b6172926ca52b050c875527780a60f92936c39314b549a693482950526361a934cd7d052e39c2922c415206148762a985512439146e29c851aa46304ac00480aca4570374913c1e7020d488e0858cf8a43b0b141139211802609c28fdc56525dd476e84b921ca2e30b9c8b84cb58ac232d287cc05921f122c63b188b0a0ef0ebc83b50038b02400a7c7c11f1f1d474e01392f4a35b00ac0f940478756011a8cec029078945962b18fe2957b13ac55e5163872e4592893c75d116d42661459098a073091c81c4f67829a3d9a6aac69b1aa918e6017863888931a4c2244bcf88e62f3a889c7650771437e15291daa1b711f49154fb98a563ee2858c3a902e20e0a53bc56b08ce29da84cc07f1fb5423e2638406a113452c13641399f2204e2828c4e70a6940ee0198136a07315bc35d90c4a05b16042c1874e86371a0c18d5021811e022c1665019802e004408181a7018140560b984dea00b07540e781b4a00716d42b6855c9ffb16241f24fd780ae07927b3c215066d3d8e7b28f670dd63d8a7e1cad1046608bc5704f8f83b607646b0d1730619357629780df03c935662c890649aab11c48fd4d4390aa2102696c6090ab9133e04c84cf080d344e04782729a1b1cdc39f87169a1714ac8d64cf98c6a0bea67bc2a5018533c60d5808f054246aa677c6430ce52eae015900503e524e6294852f17550d761ae893897c7212444c436589822f8c1b24ce784be4842410c8210f9933762bb8f8e97bf4a945ef4cd98062023c81d4cd788c6197a247c48f026d334e91681f299a319ac1d44ccf8ab615542f74cc3811e09c265cc1af0269153e23b854e996b1bac32d4ca38f264a9264ec117026131ae2418b6e98cb06bc28c4c598b7609ca616c76521320ef23becc2d02221df2627c033048630fe02880768bfb17f46504c31851e302a5e4cbc921b6320a616c4c110e1309e3218c25822e0c325aec71116b92ede145924b234a42325d5c101084d1df640e877c974f14a42968ba188fe12d25b9c45716df14a429684b496d71d742998b679f021a9a439c18110e52d4e31a8660967b0d247fe45fd88e617f2590c5af09820fd2564c52d0a5e0f523bfc77f1029280e2a892c8935f28ec48c84eb147124ee008844e926f15d445dc47f078d22e614592f2915f14b4295852f0806100400b88ad8ab61152453c52b0a5e026c2e284089147190c18648738dca1472436c89b0d4d21161778780908714b4295907090570da41cf47fb805e489c1e247e186720d423efc03b090e04da3ded0df0cc11e8687a81068f070e7438e47818ec617e43bdc6e707791cc6884861e8deb469458846e7a2262022365c2b704151a16296852b021204340858b3b1642193422a45fd8a5a14ac2a3454f8c8242c22a3c119089d1316294852d0d3e12ea1ebc5b908010f5602983e286bb24ec274893683ff1b840be838083070a9c062413f8b5e03562b18ac88097017489340478ed240e2005d0fb0a8e002c023803500763334086863308ae006c00780d519e2101c25f8439108e1e9402540d5806a00ec666845700360d72025d00b030e1ef2023c00b0a8e18cc87d8457003615a402580d50f4204fc17981ff008e0a0c44487c50f9a1f2c7ef883d0f4621d421c900b0cc2197c0c181870ea61b2c37a88af114e20ac3fc908f098907fe2b4863308ae00d400d800f20522e9c14e87c50f9a1f240c3881b107a1e4443c8439097e101c23f8ae71aa9011e00d804b0a8e15a487d845701aa1e8431981ff11121f143e687cb107a1e8c43a8439086e402c330865f0a46050c0c181870ea61b2c34086f5115a22bc425882b092e13140408781008e072a0ffc13f0036012c2a3856921f6115c06a87a1001618cc2b88039006a00ec007827707aa07fc3d1900b0e6209cc1b4847f197107fe2b487cd1126198437285ef0ef62dac6a0413f8036012c2a3856921f6115c06a800b0c6615c401a800f03fe09dc14e8283027e0f5614e82770ad218cc0c38b3d025617bc3d186e51126198209fc457027e1cc4139835905fa1fac44786610dca17bc23f8d5c83ff006c2b484570c6600d444487c50f9a1f2c3f5883d0f4621d421b900b0cc2197c0c38753027e0bec1a18ffc828b0124105413f88fe34b206ac04b0a8e15a4005863321f6115c01a803b0036003c06a828f19a103560fa87c5107a10e425f840719b2130406a404b8016151c87d84570c66)) (q (ReplayFast.packedGroup 6 0x7c43e287d1028a48246a84ea18aa64c54689932f0c220ad408180fb0ae215bc2af8749004207c43e287cd0fa2205c21292091d423de40a28f649ef30fac29c83c51ef211947be529b912e3f7c94d48db805e009c6dd48d391a6236c16c8994840736f40a2820303e54dde0a883369973120c65c53758eb622da469c2e511a54dbe01781f2a6274c4c3e25365802a01ca400c80111154d8632c86a89a2f345c688865921194d3e32c83c49a0b34541628d04a66b0e6c38e5259a4b21f227eec87710fe3f7c3e78fdd03e10b5616a9334a6870b147644825828e20920a2c57f02894cd69a189a8a36f047c8db531b872a41f2921d34f020d479625785a8909f213c402494da6be4cb44a64ea5804e3a949524fc5804e0004752d24303e13a867508ea51a093b368f282df1f8a4792752c3eb1d493b269a38d151d920fac7665013a0260fea977c02b03e106fe0df818ca4db12c409a506789ee41348338190a43b11ac5a1482b905649b44a682e911b50b9e1f280e50591057e9ae805d0c223ff2055c15f01560b9c98d92ef243946e624984ba87d312f425d846d095109ae99a826b144d02ae1f48101015646e41f4535984fe38da99fc1750cf5407e0d883a884d7154c13591a69f8b0b944b443e985ce057c1f48551203e092c2b88fed268e4d841f58fc5267d407e415890303d6407a90ed2011cc5407e9a8935e87d30b9c0af85530aa20fa41258571268e407c6619358a03f15449a38571058a4d624fcc2e513f13386172901e87d3057c17380ab0ae24d7c4158551020648741f4933d05ca338290ec551243a4d1c9acd35926ca0fac9b74ce192d20906120823519c14dce1728a8ca6b74c8c25c5355a6aa4d6a7e2c2971f8909ae1358d12a6e31d7c8a15365a6ca39e29b7ce3d04fe39f29a6c08d26994db604880c2a6cf4d9c73c51b9a5e600c49a692f30e961d24018885d23714dae02784a8a6d3355425d5367852e35fa9b0cd8120df0a5c73e482b85ca41ba173c33b02be02ac1c285530aa20b9c4158613083e0b949b0536584fe38ea9b1ca8d0b962a42415c0ab05ce20ac97d535f85ca4d7a9b0d32514294d060be8382a6374d0498d815ea6bf0b7c1698956a6bb0174113534185ca057a173c15f05ab0b549a0901e85ab0b9c16a934111c14d6e71f827d1b0d4cbe070932ea6b333d49abc27f19c54d5614b827f1aed28a63af8a28a6471cfc39b9322a66b075c99a82c8a6a7016c25083e6a36f0dac186426ba36e077413551b78e961d243a281e5236e0ce250ac2d3142927e616989f8a68b4c9452b501f85c60b4c47143e9a03e0fa2837c2e305be23321f4c6110e961d241f4906f00264d1280fc6110e961d242508ffd0026039480f53518c2210929a7c1eb0849057e0af89c4a623014402783389d0f1d7429b415f81564c441c28e870b3a4be40af533d9cb24cf4674534d833202fa990c03726414d1602d901fa296407c1644fc7801a4d12105cfc704154d2e8d29090a62302ac9a192fb0fae20ae122859d049215bc39f87370e8a18444159311016e0ea421293498a721c5a9a3c41500ba0f929a2c08d0332031a9a1ce732683184421452f3801e4bca99fd33f1cf120961e9910b092e2124412533f849633d41f58e7d248b1054901c05d214d057e2b8856f045a396499f8247248a38b472d857f0092057c3ebc2db131d057e0308e630c2e399415a820b0fae205c1dc8807201e057a514ca2924054cfe674824b0ae239642a98551267e184c20a933ca67f184410890a7267b0fac72d533b85b60cfc4cb820f13654ce629c8516a2b3456429b5337803e33b299ac36f012e452a999c36f04e54cc61dc886d90da201a997c08f05914cb616d82eb12854cae0d581349207240c994c1dd020d4c9e29a905522254c963b2930ea647143c38b5321835604c400b80be90574c5406e810706a2073c0f3882b06714c7e0a0815aa623154c3a4931501ba344c04780c7034a479c978cfbb06a139ce16d82ef119d38be0d880c4917b47dc22a40ab917a02ac73982951cae0b9471792ef8b3a4be2717c29504fe38e42a99269011e09c41628e2f046a2602739c8bd13521cdc055873f1ce615bc38c92ef139127765b38536936b1a0434189dd136a05441078336a5df15bc37683b11cc939ce39b873f0ade1c644d5856f25e239ca8a8c4111fc1242e3c88b10815715bc05549038aa615443a592eb020e357406e86128fab120425e478d8f1a1f52469c2ef11a91ba635f84bc81570cec39f87370e32240c14a9311015627a437486f10dda3a242ce89e70d5214e444f915113c102ae39f87370e32240c46986ed015502be34186a681570a5439f87370e322722000c0af000202aa469c29513924c441248245052a1cfc3788e8905b60bbc46992ef12154c4614a89a9052a3a1a481c73f0e6e1c642a987491ce615c4733931104fe49a471c8d13011e09c430882c7263a092467582e5263e0b8c1f589031cd2040c904d0a7001a016c904531f8dd62c74737531d85ca4c6e16f8980a633014c85353118ae2399c19d91e5049226a430b8ceb0aa24bc41f58e69082a0f8424c8e6d08be276425589e5261f448488952f18dd639bc16d898f25df184458e46f580521bd4848526d85de0bac46151e5938a3a1e1758948917b39c42b792f71ce21cfc39b871924da) (q (ReplayFast.packedGroup 6 0x285e56182db142d4d1652b82db13ed4d0e046808b03c91f5e02b83e4892f1a041e987d7092d345668a8cf4a67716fc138532d8c82136a98fc09703c94b7e857822aa58b064c063529b8b7a4182682cd050975481690284baa3ff267c16991ff13e121b61a3886ca43f13a451c4ff589d6059c7fa4dc99b9209fc6eb5209931a1a92426c6151099452e00980e5229547fe05586071ef147d62e58a40943b287415d8a20a27f241409489629f0309fc71c4de5a40247fa5b3c29104f23792221c50b088520e61a18f80892b3a1c3408b6687df0f4c0a1913f10721ea4413884b02b20fbc23084949fdf16042d240af9fde02ba8aac4470c9d41f62ac855b0c2521b6340875f072a21b483e41bf837e0ee2876c151097106fe403880b0f521edc0df50eb82821a0c3514f61870a3d827fdc335066605341134ff982f209c27c0ce871f021d74057418d89f206327f1c03702613ebe2df8cc2837f06fc0ad4f7d87ca21ba7bdc5391c093de62c085a093230b6c4c84f658b6a17aa696c60d1a5921260a8884910dd110e2219014932b487c99142bb85762652424c64d06712096308860708551c8e326855c8d5300c403b42bb8d02212415d46898d122092352c6a90e461a927b1c6810d4d36ce05585ea92ab024c13847b982522442379c1411b65103606b81470819063637987b903190b7e16982df12a90d8e36683628157267c05582d30c0e27c27b0c347264910361e9868908193d0e23684e292b30b7c16989589d9312ec76484bc9d9f1d5c8754ecb8e8a4d1c115805909513b2621e886e9a2b09e468a4ea79f5e4d52751c05100e53a8628691288f5f019c3d746a39ff21a8a74ec605084d39ce00b801501d536ce8768534919f36cc73982df05ae233a739cdb311860b4c4624db385d20b8c9624d8d82a20ce26abd32f2295354e48f81291491354648681291345353e48a8129143d35366a68d7b04f236426a6c28f04fa38da206d1550819352e0a18a4e9a8f079c6ae47af82861ebc4ca4ce189ee0e54993484d99c239ca3d7c84d0f5e05724cac143132934ae0ea83388637050418d4a1589c2136c0bb8450932b0f4c3408496929b1d8429b48db8a0a13823ebc1c5081902ae2b680aa8c333384469455f929a4d7c99682d713290b561c2932484d71f5c4d44203805e0f12055cd4d1d9a0b54055824901ba184492182450b3a15bc69583508157351c0558619051e09e414882d51d9a09ac46d85510c22352c93b82b5045a157c2b882470202080a46dc2d50c32154c2a88613083e2852135c2d51a8e02ac30c828f04f20a441468ecd0a6235342a886111a9649dc15a822d0abe15c4123826b0407363446d820284d7352c12393150b3a01bc06e85530e961cfc3a480ff265e344c33d817503ca046c1bf826b2689352e1258571058a352a6a6c9f90c31352e2a88ec89a8f0b9430c4d459f22054a695c0dd0c224c542a9873f265e344c0818d1703aa05447dd8321016e0dfc212935b0751345e3a587490e8a0ce4688c37303c9279634183430d4d26d63b093090a6d26ce3ac914293631d9487546198c3227123c2c11f03c918667668785049218623d6c9a70f5a05044cd49038d0605047fd47ad8ec243aa30ccecd0b3a18623d5c33f13351866766878525f218644e382d51d9a1e1412385710ade0184076822d01561eac308931502023f842af873f0e6e14e438b87ad120636b479c8f411e7e009c3769282920700bc0f887cd0f22240c6d98f4f03160002481c9c9113f1bc43768f508f5b1d149b8813d02820cdc4d647ab85aa154c2a8841f0c251866123856f00c21cfc39b85f30e8a1d8c48189e3068e26c49b8815d070a1eac3d68719110e227c4f286190dda1aa24d8c13d02820cdc4d849038ec60b6c12380610e8a4be448190eb027a050419b89b292071d8c39f87370be61d144ee8537264a218c43283851136221c38c86a90c321bb44da89988f0b271448182d50fae184406e8785248534068fa84bc9207340416a890303a21f5c30892429a0315440558ecd04964d1c2ce85710ade08b42a9855f25921f5c15a8611058a083c2128d011a2e351c94d8d109a2f0b1415a85510abe00bc0f887c50f9a1f247ef881710f2345c9a188971aad345e6959165112e345c4e34d2b9a6a341e4e3834113593406116802103e21f143e687c91fbe205c43c8d071a023ce444b8eba9a0f0fac7bc8d07112e34047a14d079d963b3c8b2934f138d341623984a89a030d1c99d4cff85b6264a644c57f07b11f0615b88968f0b154c0558ecd05aa4b2408180fb048a15c42b7822d0abe1d2415a8611262a4cbc6898d050c2e32249a892091a0233fc6a38d4b1a8a16bc0a2857f0fa21e143e087c50c6a07c4695801b06d24b7a680c02f03e21f143e487d110f214e46a681451a0e34046a88d029a9b354c6a68d4f1aa31bac8b24c898aa63b3412282d5262a344c9978611056a4b2408180fb0b3a15c42b7833b045a02ac2af8749004207c43e287cd0f921f4440b887926a2482474e8d51028a14e46444d518a72354274ec9c7211a14e41f5873f0e6e1c5c4e493610cb2227c7538f7b0f5a01041038467263d32267518e9d19123a7a6a8cf631fc63d826a4c17d02ea114a682c553048a4c54689824d265e184415a810301f615c4116855f0e923a846828d49005e) (ReplayFast.packedGroup 6 0x4d52445c6d32711221600c90d900a20b3a425d20910751a862fd898d0d4120ee3ad861e892f17e43ad861f110a222c425883b092d509612585870b41508e2ac85a0a84316142d048d791ae0bbc17189d69203268c1c38a2c91af240417288d6a83f15643eb541da7fa3bec78b846b1be5506e2338ef8a83315442ab85e8931b263430f54179df63c3c2308df2a82b170420043bb8b6e17a2169c2eb0bf2187a15fc5150e3d093e2cc859320c907061698387049e1d8c2fd9415057e07041dd54158fca200c88f54138b2a166c83254118b0a1692a07c23300824a3694681eca81b091497d540b847a474a790c10d02163c829fbc58125b14f460c3818b1bd54dde2ba85e6a6d70b1411350f9823643e27d6cea71f594d762e493d091b71b5446d431b86860c6a424c69b1091474e2b291d288871b642214ea18daa3a82964c69b26ed16462c8935ca3af16f49644449829611225eac39b23ad25362b68bd48e63014c9b5458b8e6225320afc58b02bd3ff620a8ffca7bb188c9ee53eb85d60b6c4a953cb868a4faa7d8c011002a01da7c4cf8927950ac69c382b09f5b3eb49fb8fb105063692a04c5810ae21692a03c10105654fd6484838912e93e267c493f4a80b16f420053f5a7ea35f41428d92a7eb0a749fa54038ada17aaa00c2d7141d4ffe2ba9232a7c7057488683b4844f014411350bd90aa204a821d3e3208642f29fed3fd1bee11946f653fd88d2119c77f53fb81ba041a4dcc58b0449187630e9120911b1d8c4dc888ca6131d849848532837f04a40df53f9868e253a9fbcfad050a3ec24a3c947129647e44a753f585160a7c71c46f3830a1bca9f9c589082a184a903d2071ec9443e23283c48c3b443c30e529781124a5a9f8cd791b96061c72753ef88ca2d0a3dfc0490f7d4fb6011813ea7d70d1c4c14e039c02381c22f8e0299f708fc67d53e98ad23c62113c58b044d4f9e78c846b1be941ce83985690ad63bfa7a6d3e708d611847a653e79e82118c79d53e3a7c642f29f2cdef1be637b41008df0a7c7118c2358ef884af004412b53e18c6619829efcd251a1333941428d08a7bb16049edc56d0b494f66162933aa7af0a748924d819afe0fac6c053a38c9a4e8a9eac56503e54f4e2b58ea4a2ff16c4145807f22fe02a29e8c5631ee93b6e76c8edb07d634629e7cefd1e0a0fac6924eb3867e299a755ceb31d553e1e75682851c8d3abe72482851d5d3ace7c38eb3050239429e6c2871f123aca755ceab1de20a1472247318ec21cc2373c7630dce447a544c4eb151143ae1a190eaa79736dc76282831ce11d363af874d0779388e8fb844e9c33388c22f8e18a2431d8c1de511982160bda30ec7630c39410e8218df0a193448487b4ff98eca4462752c2831d4937568648ff91ba94f2613080b305594f1e12f8171072e0e023ffd04d0ffe45829e2c39d20b94f0e20c8428a78316f42088400a73b1d2c3a485bf04ea4e7404981e4a77f142438b53bd893a054a3a6c74d0d494eee28184e0a77340ac43753b780920832392c4f90e49411e3a99046a76b143c38d53b3a54e0aaa1d9c3b327630b644f843b38766239a9d7d07d240e19da9d6c4a909714eae2da85e6a75317942ae49b193620062751c0311d454e9e08b8fe2892b1d7424a53a5a60e3f8a9d1c12308a54e862828716a73f34f41f58f4086831a0c1a08ac299130124644539b806201ca9c9c3dd00bd493e177924ea4ff003493f5379a60e0c328f5c1b9090606ca765c42309750ece31393790765285e2b985e693631d2c3a4811b0f090ece76583b3272626c49cd935a93630ecc97c8061027a26c48f59344936326c450b47838e7e1cdc2898782a737079c3a5918f1ab90276132809ca67f05e499f53939d964e4a9cccfbb06714e5e3b183b8a7274be41d98a3f272647fc9cc939b070a0e64030874b0e9203f4082939703ca0ab49cec097270d4e6e39f87370e321f5438e5399876628fc9c9806123fe03f4082874b0e920ab4159838507460dbc0f29397827a4dc29cac151097545668ac83f0a72704041d9539182a20d429c7c75f07714e3648b8ce1146147068e08aac87670ecc9c5c62526f10c660a08318a71319dc38b4a1185b62842998c0db00bd112e225864e95871d7c9984a6f95864c945148a6ea70f16fc13a53858ade3de29c1c5711ef14e060f380bb020d4df600b830ca6ab16241f05329839e4ca29a8c0db029a017a903c55126a94816009800d042a3eec02f43b38766189c765c41f26b5341624884b893bb13c452043b39a0a040c9be920501be18348ff80b3017202ec25e84bb0c4e1cfc39b93831d964e0424e8471088200649038719042a289c51f935107664d1416d8a250d0627729c1c38527033414081937d240a037c30691ff016602e425e84bb0c4e3b2c24e84410032481c10a8a27264a4d12765c86f06a23b2c125537d882a481631384249a0b12f425d862723fe1d1415682b326b6037c20a8107039e079c90283e909523414686846f088200f49be937f84ca0e8a9bec3850032017c10a8f679476289c99243039ece0c0a9bdc2ad05660e5c13a53798ada3de29b0c2db13e14d6e3a5873f0e921cdc8168f7926ab154c30952078e961d243a2805f240e12a29a8c911072a27ea96fc74b0e7e1d2439b92de95874c94561534f8b7a10129a3c0df0849))))) (q (q (q (ReplayFast.packedGroup 6 0x21e41d783ab253a31842d78a010ba907b61d58bf7014e31c40f692531652082416b82db075e09bc14b85ad23f62e52104cbf7014e31c40f6925316520a5c61841ed814e31c45fb8bdb175e09fc61840a797ee0ebc10480a717022f6c5d7827b1311029e1048bf707560ebc1298baf0b760a9413a8b29172a009c568822f04ee07b43e6879105ea029c0c08545802e003c09840a7972a009c1d783ab175e4a746308081014e03b407892f315d90bd61d783ab175e4a74630808104ee2d8c0c282d9014d094e5ca827704120eac1d7854517b64a742dd82a518c209d459480811652009c00b8bf715a208bc3ee8c1b05ea07b412987c5000e1f4410347dd87560eb418342f596522fdc1d583af13de2b44117802703da0bd4a078aed0fba03b497947dd8f9a1e441c480a68a8b0e141d583af049a0aa404f808518360d6c4f7420997ee2b446258c0b17b62ebc1048aed008208dc6158277054e2ca45668545172908265fb8c4b18162ebc5ed8ad1075a0ebc1048b95045e09e44a1898b04920cfc619420998162ebc5ed8ad104ee0a9c5948b9517ce4b94013822f18c2082c44b80490fba3f7c62d8fd10f8a16140f885430ad24b4c1048c7525561af41898c329857312c6158bf71896302c5d783af17b609f44c44c31875e2622615c3ab165249440c74c0b85462e025f3d29f013e2e54974802725ca2b445fb820b00922f2462d420b97b62b445d7822f04152f262079318975f2b4415b8bda96ef1aec88a4b419f2240ea57dc3771f1d10362ff840c9407447438c488fa7a235940c48d9a8fe324a454884f715151dd603f87748cc318ac2f643d787ae2eba2fec52d0a5e522a1ebc5fd18de43c41eb8c6f0bfb17f43308b4287af0f5c92e8afa8bfb14a422b85fd293a32ca2fec46b08be17f45bb43d787ae324c501852b0a5e1004201855320210f5e1eb8cb30ad22d043f8823d18151fc604087f1004e19840f8888f0f8a31bc3ba8ca121e62dda1ebcb41004e1984605823d01e215bc1eb8c930102223c63780a90fe21e2c3ba8ca116ee00ec7e543d78a5614bc4538be71d4a15941eb8cae96bb0adc2a24a03911e31ba3f8c52d0a5e01040218bc88cc352a43f886610ae6302c1468b5d18a9223e296852f07d6522c64146618cc21fc65f38279181519863308c31168119863308c0b052249ac6574661811e529c13b8c6f0cc230ac1b48c59295119868be8cb31942529413b94a908d600ac2b48c5906b20bf43f887eb0f96223c0f986610cbe08b4372869f1406432a8bed4a704ee2ddc605828f22f9438e22f919d21c64f82669c56919a64f828becb41011e00dc8be54a9995e0a4460554a798aa0a346054ca1821a042c65054a58c6a18cc650cc2b10863282a51c10d08c618cc21c4dfba94637f422f8dfaa94711ac2308f288a8b01fc105d4a30a8a150c105825aa94707c498987c50a923f7c12d5313a62607c2a50c59101d2480a283c17303d2141c0db50a197aa05c485081b7006e4662a4fc66d0cca1572a45c58507c105ee0bd948aa8db00c4a36549d8d7612f2a4dc56f0b4152663b7876b0ce9525ea42855d07fe1382a4ac63f0c824052a49c17d0dc20dfaa48c58524e9523e2b78670a91b065c09945b38ae616caa45c177003146568ca83b8a913075c27154878b0a12a289ec17d227910f621e850916c12a4e29185251525196632c94491559196632c8a40a90b1b6436e855c9423284455454838ad2116c37793e0a903149c2928a7ca8ff12645b4547d8a4a148454a4ab58132101a557c5270a46148455a84ab155d51ee2c186930ab951e62908a8aa8ef12ac54e528f8a46148454e45b38b7215721fed28f28e102262938523011216cc1fe54758aae17aaa2ed46728ba2b12a39d03d189941ee14d907aa74f06ac9d343f78a4e148c1fb41fb88f207ea67cc10b062633e2562c5230a422b12a38c5230a4a18cc2194b7996f2402aa37c1ad21c151b60488018a8d7023c00c54698a46149422f8633211a42b421954678a4e148c2d783f487ef02041fb5465895a43ea6a1c18728c2350c27e5463830e13f2a30c5230a4a043421a545f87ee517640d8852a8b7046400c42fb8c760bea128c56b04a1516633186691a5944ee1d686910e9d2cf62ed913a80cb019459e4b3181362cc2a2bc42101ba480c7f954558b32164c2ae42f980220be27c9cf930455514e93590f30369514603388c6a38b0dc48e2544f8c0e3fcca1fd43f059551362ab85530b4d512e8b98308a46f15a491b47fd82ca1ff48b040e1802603841148ff2a893196451f544785420312a22c6490c8a1d3aa21c6930e9e19242544e7588b639d2740c45f1d01510607082cca87f0384139543da14e16143eb805d1fe550ee2c38228a87318fc31e874ea86f09148625435825a04bc86c42c181ae0b02a19c56d0b414ea63b190c88d1b1a34345855c8f3b1d8c7db879d24350ef61de81c5100e1ea48e3519b867e466c8c4511d8bba4ea2800cb112002229207bd11d01ed50c61779120a21b4434890542f8ece1c5a395c72b0c3d43de1a390f6a85b06d44abc09f031d23362b883cc918b23144ab82d9119950ae1f09355285316343a75427a05a1682445c5530ab6222a9cfd4250b514e262c3824a9e934e7c7a4524f87d63bfa904d24f11f5231617782db1189263602582cf0c22) (ReplayFast.packedGroup 6 0x540e2388676a2d71dac8b555019b1a12ea651cca31069492e014924a8eaf1d5c29b54ff9b1a12e28cdc763233553f62588356a9f71b1c1254f819f0239c2a7ccd7d04fa38e26c9c279051e364aa7bd0c1067153d636a871aa9e7127c1f354f18c160b42a77c39d198153b60f48511036920de1e98836a9d704a448c54e9a5ca4c52a73c2ff070553962c382472165538e24c804aa42f170c6614be39ec62f8c90b54e1812244da86bc46708c23d2a560c6db0dbe51523dfc57f0f7d231627784f909ea2b02447c88f21ad0b5e16b88c49237292c1ca891aa9bf054434d83e8a9bb1d8c3bd54db8ada179a998c21126615366886815aa52b1d9494a50c98eca4322a6bc2a1238944263b285fb0a6e44249b7478592861e12a6ac57f021a1efaa69c73f0e3553463488336a99f1b5c1cc90bea99b1cf438d41bf8ebe0d1c0df4d4d83ce02ec9fd46a18eb61a82141cd4d0505532e7548e43050a3b8a141cea91c860a0c6cc54c98e8a106a1b1c0dd18e10bb612682f306c501a6176806881e71e5407954c7868e4c6a866c38f21995316212842d2987037c20d54c18eb203da9b7c76305b6187a981d13d0a39076e0ed874e8fe715ac9b742fb8ace18d417d87f3112a4c0aa5fc69106651fb618987ed05f53f463e890aa8fdb1fb47e890aaa9571494291843aa2d3009c04091688ff715ac3fd4a31a95628c27fac7571fe952f6010856525da07c2a5dc62b0bd54ede2b581f0a15715fc9db4fb38e7a1c621c6c38d1f6501963ad80649b8b1b348554d5f9b8a357c0788f16a44b0e3c91254b983aa073c0db54b785d2410aa5ac6bb24791f6607487d8a1c7159c87154b3914640ac08f813aa9631a4419985871ff552be324844c99c333844bf54ada9420b32a55c395122d28c65188916a81f0e8c15950fda81e43f4a2b8078a1fb503c2d4858526325044a00927520fe03a4308855521fa0544a5591331f620c34a068334a95720aca0794110b52161493a931920fe43f4a0080e9220218448f6855304e62b241d78151020a357468883790d660cd2a54c74f09a651aaa53c7090dfa1d3aa52c40f1699503ea078078a8d7511422950e5872e4392670c90919c22612a2dc499092116362c6869b24e902760bc809ca2b31d848ac501b872e0dbc80d851ca15713dc855540fa7a2082aa00c58d0d1e49d29f5c5c306e209d29e8c42126314ba6269849092a316d42db874e85b3231c16c8950a587154496148eba7a24ba447553d185d60bbc46353cd87460aa2688c3291a214ee62da85bb22354d3e83f934f27714ac62a992b0a7733f8416553a98c82114a98fc6630cd21572974c2e912d14b9683f8fe0a557014c018946aa22b16ec88a4c8385464762471c55b19050b5e17582d711c5238617482d711c1238e17488e2a4a3037c06c8404a3f7252417488d4a3bf19042d9517d8c0e0eca8bbc2b3011e0aaa485c2931215445662c826f01260b3a865c0dd059d426e2dd82a51a2536561c2909b1b2a4f32459c38511660a3493448b39166394414c8da4a18f019c03588c29b1b1a6c6c65011898e4e8a641c2631fe111de23b8c829fbb170426684069f97103c9014f5f8b321a327aacb312202100a746c0950826100a701c5590aaa16826a2c229214a01541664cfb806630fa659c4bf166132be428840f07960034007929307c9328620783e4992715c445d4c838c8231d6263845298e3083c1674c6f9ebe11ac7aa461d867e0b6c30e4c61a772405a33cc5530ab619e262dc2ef11d1315615b9098891706dc24581b2821f15b40874c4b88ca4672619c3ab054e4942618c1af218d30ae26390da983714b48bb4bf78ab215542d3430fa2e60c3a5f3c457026a50725edc5550bcd2ebe2b985ea888b054434d90170672083c1ab417782ee111426e4b2988b22ca25cac24727160b3a5b1c1e7036d2ca62b5919c95db00cca2d472b8eb6201c404889b110e1cac3534ad785d64ea23ddc1410f752b365688ad7046e2e22565c1d506fd28061c4911f02ca477a4c5c26d01264c7a4a1c231046634623c2ccfb1d19196616e85fb0b15185e7a68e028afb155c2ad830d1ff515ee32c8a3486bf4e8c43742fb82220bea18ac5b9080d0bd62cb859d0ab909666a281e484174faca008980840f155c2a985a283fb15441f341ed8aae154c2d040a7875a05243c280878d220cd2041cbf715a2250c576823700820bd40428c1b1652029c63881fd17b616c45d781ed04ee2b2c1d58b95031e0aac2b28fdd004206ac10581f126260e8c04380830f8a15f42bd86e51fbe1f442e78259040e185c1af83149287262c5008249128528060fe82f5010a306c5fb8baf15a20eb41d78c33062627b24a1c1fd17ee2ebc1d7895085eb07f40f680a7013e0ab20fecb9517ee07f459482f501e22bb44c58943075e0eac94e8c61014e31c456891d30f8a1f4440d8145114a316c205931885eb0bd44c5cbf715a208bc5ca494397ee0b5c1d783ab253a31840538c7103fa2ca42d781ed04ee2fdc17a82dd0fba2e52485c025030a02b23eec56525da474a17ac1fd16520ebc1d5929d18c207b413b80a718e22e54129d1d3004e082648587cc83fb029c63883af07564a7463085af172a07f45fb8ad1045e07b413b80a718e20b6c8fd41fd97ee2b440f68b95045e07f46258277014e31c42b281ef0f92)) (q (ReplayFast.packedGroup 6 0x389a608c09703c9100e20284030b82137a5fec10315b52fae84094da97bf07948c5854e877715b484083ba979b19c45d3863d0c7e189c5dac62f0a592e9ea118670974315940f741e383c63f5a03ac1e300e92e7e0f1950c8b13078c2c44b9983c654a25c6c1e32a252df60f1950e96e7078ca25495183c625425b7c1e329512d4e0f1946a96a3078ca534b4b83c6344212cc1e304b12d1e0f191a09683078c7f4498b83c6262a187c1e3061d2cee0f18b40814f078c0534b3583c6388a597c1e328852c960f18d609637078ca134b1583c64d0a587c1e328892c360f19438960f078ca154b0183c63e4a57bc1e3227504e60f1813895e3078c816404783c6011a4a6c1e312992bae0f1917295cb078c8ee4adf83c6479a56dc1e320a52b260f191f6917b078c8cf48b583c645d2458c1e3210922be0f19008914f078c45a47bf83c642ba390c1e30e411ace0f186b28d87078c361474f83c63ffa3a4c1e320191a160f1904e8ba3078c7f5454f83c63f92297c1e31f2114b60f1874e83cb078c0f2452b87124654867452983c6511445e44b783c6064c7f243f383c63f5c1f243d78012000c05442d5804e00946e642978b760a8c13795252245078e0f1854f15b60b5414b8b4705222c3214bc2d515b6078c147829717690b5656d854f03c62e3458d829d1821078e296852f07e61d240f1852b0a9e2d4c25b8b7315922b6c29482d519322d1c5be8cb7114e00a42b38beb059a22bc200807f1486329c2d68bcd0c66535216ac3f316e62d0c45883f316e6153c5a984b70a5e2b2456d85290d0a424440988790ac60b541eb8b250ba11a161f985630a5a1d240f1852b0a5e2d2c5838685166a00b44538b15059a22bc20185b114862cec03e8b0f0c661efa294c54f07e62b7c5a18b0d07e64d2c2944adf8a9e0fcc5a38b7d196e14a48d2900e95b70b541eb852f2a4114a61f98081005214a42978c3701512b563218ade95930fcc297852d2632153c59780290a52109c21280ed0c2a18ac5fe8c87052e424409f881918f61e4c4538bde94870144123912c87e70fcc16a8ba707ad24e681a9026908740a4013925687e714b45648c5f148614b403083f3105221948ad45fd8ab215542d2454f927214b625b82d507ae14a42968ba105aa0f5c63585fd15e22b6c580856915d60b541eb85290a5a2b5425a84bb0a9e11b434f8af70c66197c44a87cf0fe608ec57245fd95b62bac16a83d70a5214b4010823f096e2dbc22b847f08da12ec34f85fd18ee15a491a88430c660fac63f4adb95b62bac0ab8adb16a217f48798b9f07d62e625a9c2d518d60f5a573c7c50f9a1f2440d879110f22b9a2a7c2d507ae11ac2308b010a9e2bda575cb5315d530de07684268b4715542d14aeb95d614a429684b505aa0f5c23f8c370bfa0fac61d4a4d8ab219da521c5290a5a14bc52183d3149946be3639436991700348d74c77960231dc1f58c8a896f0b5425b83d6aa7f120c81d44b7890212da1b2c81b107a0d9295dc021047e334a1a1d00f10221fac31a92230ace403c40a8343257554f61428b9aaa630acc15682670745451e148823d29792e960198130915b161c2d24409915a10225c3c027246d2d4e294852d0d8e12ea505c56916a522c62d785b1174a229c5c347418fe615ac8a38202896f1aec25b47398d8e0d5a262ca9f1162282a16ac529147654f416a92f909ca54c43a08739098a19ac3158716898b14aca9f42d5898a13943a0852b2a7a54fc51f82d5101d550647f84e911ed54fe51c84e7146931a663484eb89d624d4274892c89d713ac27b8aa0aa7b14a4295921fa43e2902831d06313852a26a9e84f5151154f649684e7125154ee2ad85550bd554c6294852f08494c2e2ba85ea98d354c452c4c1f801a4c2a421c6330c6a31a44218c1eaa73114c32086d10e354ba626692e8aa6f425c8d84075806201d2481c75f120554d60868461086d1dfe2b384650dd61dfc846553388de43ea677c56f0d7a33ba90fd21f147554c648e84f114a154be6c68350aa5b05049f1461f8ec2187a0b3c4f102cd54ae2fd94dca85b07640e9942c9faf016c7eb5529a33e06d2a93d18b0369549604d85c504e12d8e0b8839b16c5548e94284070b821c72a90c62b1639547e0738018909f47a408344c3817a02d42f8416782ce130c427931a99ef023c67b4209851e03c40108209281548fe23e923eaa3b043421c551b8b0e161402f8018aa3316645609517a90a05faa8ad48506f205fa962c6d50e31023604692c498c3318490192c8aa27157445a85a081e703440a18067106e03ca883c067220e20eaa88c39d037554362c3856f0d6a3ffca1c94418b861572a14c587048e16922c4c58928513626a868d88a80b3f847aa94052881543e7ff85c3293d3dae37585d29b770a3c1488dba9ed3409c2e98f6b0dd63da2a86c28f0522371aa73c635246d535e09d83a283b707640ed533180da4cc29b7c5fb26dd250e1178942a77f1b549df4251805e09429fbc56f27ed3df621f8f7ca76f05d4a734fc3805e4eda566cfc3159931c63038c709897159c6255271890a49c22ffc08f29ad0fbe2ff83eeaa170d1c56143038d2a0c0aa84c75f13c93df62ac8f7ca6e30d1c9b8518986864622514c33f1451541e3c28e2b1c8608e467245cd8ac617322d5c16b0b5554166c782811af1) (q (ReplayFast.packedGroup 6 0x16141f2943d26a61f5c006914b085601ec2a08ade915f0ebc1618ea31a82482c6be8587011e15ac1f58f5b29c64d4c7ae88af1c26118408680c503022eaa7cbc03717fa023463d4ec1811e22bc0cf805915b538fe0a981e484fb18ac13e4e3da3da09ca6d9c5e919c70ebc162858719c5343e182855c99c7168462bc68d0d852ec6a9d830a84fb09f42dd827728052e4e8ff82ce91af235c255842c96131c0c586427d8c5609ec13b827d239209ea13fd3b90bd509f69dc8db3223509ee5848c5704fa09dc671926904fe09ec14a8e3f17623ebc661808f04da170c3598b930842343c2ab85530b4e092467a83eb222a39f271cd0a71d820fca5c9c27f052a338c62b827d24d209dc13d8e3f1986155c2a98faf1762170c35985a7049233d4047826d16122e4c687d0f11cf12e4e2ab83eb1a1e39f213fcc5719c649a4584827d04ee2e4c738827f1c723ebc661808f04da155c2a985c30d66169c1248ceb1c7a10847cb855707d639a488ac3e10c5e127c3424e3d98ae09f4671926904ee39c413f8e391986155c2a98faf1726170c35985a7049233ac047826d161238f47cbd0f11ccd38f62ab83eb1cd2343e31791150d09338e3158b099612315c13e827724d2343c13d82951c7e2ec46714d0f98ae49a413e8277172639c413f8e3919c73ebc66185570aa6170c35985a0961309f49af824918ae15b48ca827b1f2e437c9358ce31a1e0fac5848e3ca32b15b413e935f0492315c6758f9721be49ac68783eb1cd22c262c28b089f2f315c2b6827716ae0a4a7abc03925e93b0e45880729d8305c48f44e3b84f60a5471f4d7789420f8a149d4f904f60a4c6bb4d93a5e64b6a687ce6704f638ea62bc27d04ee0a3413c8291051e46546878ec518ae36dc7d78cc3011e155c2a985c304da1acc2d385a1049210846a090f10c5e3d5c34283eb1eb6127c1f04d7da1e23d5a687c279051a09f46be90df24d63b048d082491a1e0fac76186c70b0a4b4a6bec56d051a09dc6c985bb1afa46847cb85eaa34318ac9af5195851e0a4413c828d04fa09dc8fb8ec518ae36dc7d78cc3011e155c2a985c304da1acc2d385a1049235042ab90f10c5e3d5c34283eb1eb6445624f83e7001a4bd27cbc62323b216ec88a80972341233e56f91e884fb46544678f97240233ac9189235049643c4733827d0842480c1f58e6884fb3e5c8ca923104fa09dc66185c30aa6155c7d78b930ba148d613e82772462330c2e18faf1f2e46545c99256a46348047cb827d04ee48c49345201919e040413b827d1f2e49a48ec85bb001e004c04b826f0ada01dc90085ea9f2f233c13b827d232a0a447cb923524a6437c7d78cc31a82155c2a985c32532092c8788f570ba2108490183eb1eb54a6613b8cc30b863ebc92992579682513291acf97051e0a4413e919504ee36dc918cd7d0c56092c9af4f97919e0404147829104fa465413b8db723b216ec0078013012e09bc03b8f972403188c8d04f97852246541478db704ee09f45ecc56d16ad233e13b827d232a2f64467824b240235f4934808f04da330c675861921e218bc733868507d63e5c734520184ee35f4148828f1b6e350413b808f04da330c6be861921e218bc7ab868507d63d6c7cbc49f009535f62c391d90b7615b4009809704de15747cb86db06fd2f6613b827d23e609dc6be827d17b249a26bec27704fa35f48f9c03125e935f613b919504fa0a441478db717b34bcc8ec427da32a47cc5ec8e3904fe09f47388d7d24d6399c900824b19d618ac2c3856d172609dc1dd83eb246239a2900d20117b2465471c827d020235f2900cbd9232a38e413f91f71ce12f668f9919504f20a446c98ec524d63b04900824b1a1e18ac2c3856d17b209dc1dd83eb1d8648c692285d0a40348048ca81011b254806148919504f23b148fbc2770c5618628f9d19526be47cc71c827f0c5639c28f9d35f232a09e4148862b1d89479ea3a85a0a3bb1efc11551a5962a030a8cac3b1232946862ca856d0c5222d42ae48cf84ee233a8cad195051a09ec14a82931c6e398c86f8d7aa33f045c00c51959cae09e4148828f1d723cd486f8daa8de31bac3788ef2917f23a409488bea027228c1848149202545d63b39173a0ca1c5a2fcc5f90dcd3ea67298fa91e3144ee7258e4f1c9a0d946bc4f0b9e2a3c2c6d283651e2143de0c390550f99433e6c291f31c9d42c637f8af0a15f07640e981b4a10b521426d5055804a1e8c3c89230a0a716bc94c504f895a40fe08d8152a05b1c8ca5f5013a9a20cdc2c185a09e0b1d0c2704eaf9d5e3c12806ce4f1d620a1478a4ecb8d8e3b2c2d44feb9bca3faa804c56923593ffe2b28fc49fd748047714fe98aca15a47144fe58dd6334a588c02716213f5e2d790128f174a943ba878a8f1f00943c780009f272bac1854f91802a004c2c9951889af135c0ed4e23a90a138270cc37904e9385e2d3944d15e20eac13a479f87562b042964365821a061c01283650f3e04aa421c08110853736296871707560e8a0bcc179207d358641387889a2305240924cb78bf60b7441d4ca7a1620df264cce8720aa43da643c1e715bd0ffe1ff86dd2912106a63fc56d2821080e2b5820298f7016402a81e498ef18cca9a4c6b82be52b42c84c5f8326079261dc0330a9d30de61b8c3b1c4a119470b4c3b88b2116c70d4c379c32) (ReplayFast.packedGroup 6 0x4974a74907f219629bc05591ff0c1e1aec6c4842503d612bc2589373163a117c2328dc9219e2cd41488f7e85cb096413b86b913f203741d7807b244e0b9492186111d810b9612c89f901ba041c0f582770d7247fc86581f7041e0b9212cc6b904ee096412389f9219602ac84b93f71cf909e6929944a84b31ae403d827713f20ebc12c86c704964bfc21284b127b2345413c815716cd4f662ff808f27b22d0297fc3af220218442ff8b4084b327e406e83af0d7201ec13b91ff2196446c109820f042217fc97f90f103da1684689856f06de14fc12c906b0a594bfe03d89f904ee47fc88d85ff2196084410980dd075e1ae487881030ba236cc0f684bb097a15bc689836f259a39bc24e92ff1e861242a25c5ff1f5e2d024fcc6b913f151160f68cc296cf2d9c0d582bca8870b1412554399a2a09e40ab8b669d83167435885970d862d041d28de58db61b7c17a4dbd9a1a1b0a35cc59f00f61ae46de81b1084612ec87881ab285a066405880b70be24b326dec62b0b3e108c25d859f04ee47fc21184bd0d72095c2cd859500f60e7c1d5862f0842040c07d8dbd18361cf4737947b0b8e4b340be906c98370eac29686858d0a306a6dec5ff011e3b042964d818b8e51ea35cc59f0c56360406e90d118e2091435c4d819bca18bc13b859f23fe4d5c03d862b1d4e4ee4296842309761a6c1a886b8851f29bc1f5828f14de0fac6c082911b793d1e79f8d3b07d63d1a6f2c4230c56167c12382491bca50ae25d92c9144d39a6734898aa84f322c8de50ada01e42b463b52ff87524bfc8c6c0b123194ee62e193b8a6b34cfc2f881e4a6831b849a0515582a2079261dcc3b22a909e69ac8ebd04f2398a9acc29126b101d6018934d00e9508e58a80c69cf3004c73c5411893e12ea9dcc37104dd4d9e5878450a6af074c0f08106a6971da41d4534383c60f9a96ec5ff06de4b72837d2cd162a05fa147c28f20dd4cbe0f381b4a5ef1cf41b68338a5bb1efc5804d159a2a0a449ab4f438e023d0a966c10301f6079294cc6950a5949a639e836d0669495e02a8228910b004c442523586aa22a46f2523189760da4222520b8ece2bda900c2571fc547de30383af0eda1a3429647ff92121ffc4ba51d98f7e08a27c2c3270a593a8e7518f84a357119c61b51a1986e11ac7b94c1b8db61572442c00d11091a5e60d86970ab90b8e17188e6a32b156c13951559606124424d84baa29723f451488eca22b193c564843f02a509662a0853909560962835c4b90a82128c0f24f97961e12427c0c6df0ab93dc6a4291549ebb2c3c7abcac908a13d0e386852c85cb289c1724f319e62119c2348f409e633cf42358f509e5f119470246998b120f9234ac6990d2a1572760c49b094607941b783a702fe427c28484da9b935214270c17b09c12d9e5b38dc89b7717042964a6f9b764d9a35cca271bc90b9603d838505ca29ba357c6af0d7214b2751c46b08d23dc2741c5bb0ab939f6865873f0e8a01b403780dd075e4cbc07f867b13622b243274e79802e054a12cc1e5097209640a98e7195921242737c4a3097539b6251852c95cb2b940d081951c7d39ae1b7809718b139a61b781e49ccf1bfc385852c9b6f1acc1a84d7d87562d026a0d07f084d1df6020877c99eb405c25d4ceba8261c725c9cd311e5e0fac7984b21997e36b41f58dae81d7024c0754adba59212ea46bc1a703d212eca2d84bc8f7b1ef409542e1a67e0e0214ad2eb25990a4e0488405018e155c835827a84fb147428f94851e8509ee0fb8ad103ca3eec58040bf8ece1c6203dc27700f60a4c13e8db7011e02fc14a827b25b633aa13dc27704f601ec149827d1b6e2b6c17080bf052a3d5c733907f07d639a4a1e858507c210ac3eb84af172502fe13b829304fa36dc047807b25ba09dc13d807b052609f46db808f15b63d5c1708e7920fe0fac73e943d0b0a429c21587d726a600348a5854115be02fa170c277052609f46db8adb1eae01ec13d83af058635046be82e11ce2399c01685871d4633ac1f58e6929c64d4c7e592031cda39ac2058461211a204440d8b211cde374406242e184fa09dc13d83af05262b6c6db82c31a8235f41628f5700f60a5473c85871d4633d41f58e7d29c64d4c0258e83093e118446b862f0a5a03142e18d1302e222d456f855d034e166c2b782e095b70a4c13b827b01ba2b6c16780ab23fe43440808ec095b70a4c080827b04fa01ec56d94571eba0a546758e6921e20fac7334f5d820233d473e90f107d639e27adc22923163eec0f24adb8526040c080827b01ba09f46db807b075e3d6c67590f11cce0fac734940d00ba395c56d81571af93d6e13e807b052a503497b4885802a2212762d44d04e53b06a7d8fee9c77075c0e881b69baf127c2964dd1834e066c0f24db780f638ec7c042e180f6374424888e905c2258a6d9c1031f2d35f603d8dd7052a373a6a0c08f1d8246aa149c07b24d20a4c2dd8277051922be2b685bb1b650a362b694ba80f709ec13b828d04f20a44147827d1b6e3b14047807b01ba22bc86882cf211202ac8ff8fef29f61cfc01880ff00da4cfc4d8837e915f01ec148828d04f209f4762828f1b6e09ec6be80dd075e04046a083eb1eb6515c02e940d17fa3cd40ab8e1280f70a44146827904fa3b141478db704f609dc4578d7d20fe47cc6a083eb1eb6)))) (q (q (ReplayFast.packedGroup 6 0x7e41604a8995122a7454584ef125d4dce58686709ac700b46b14349869228fa9afc69318354d760a19370844f181c113535987560792999d31f0e313ae601b81389d47119c751493f89ce24fa142ceb91cae0a1479a531da9be12ea97fcc1b2a2d48c62f88fbb1dd11aa645886a89d7b3af41408f34852701ec149522b875a157434a8aeb1ff538f66168a3a86ab170c29640f986aa48ac1d6842100f609dc2c980f91f5a040408190f125fe3aaa07cd22b06aa1db43138af701f209dc2e18ac11a2609bca2782730436003c03b8e3d216548ae9158277020604041aa842100f643c42c992311d56478c97fcfc71a114b7676b8e4305363b8a918c27706aa48ac31392309f8f429c7e383f2a4631ac43b692530f3e2d042e18d12a4573eb407c83550b2609dc85992311f1248aa943c013044548c68e280e1277148ae3138b409aef078c6bb81e49f1301ec58b8c0d053a2e226cacff914752d2e4bf8c991305245e6cc8ee3053e3b5a222cd951f110dbe1c8891686ab0dbc211842101f211141aa91e300f63aac25d835702a2405c63088cf86d64b32222c0f9289a03ec081842304ee494c6618d1321a2233c5a58444919f161ca1d85d7119d0a4e1498efca3ff01ec9ef4d0980f63abc9e7829307d634228f1c07b17a230341428b889dd3160c34e435591520d547f6436f81f251341b7842301f212ec13b8fad21660d5c71e8feb06d2405c5134e3d873e48ac137436f820a03f4080842301f242cc7d68e3d07560dbc0f283571dd23faa71ec1011f5a03e413b8e3c9dd34e544544e3da89a38f271cc05f231536ce3b4871881f318ac13b8db3048a434407c807b1d5610848f18fd924a616548ff810321e238e49438d1b1dce0fac7744db38c5647fc8f190f104961084901807b01f23aac13b81f715a203ec6d99231250f01ec9e7829b246b339472483eb1c8d48c676b8d1b02ae37aa8f1c0f923c548061c88918a3c301ec5e8828117110a6603d8e4305023aa2143c07b23c2480414c82871c69480603d9504a27744ec6e54b8184ee2e047d751e180f647828ffc0f90202478e31590b2a3bb01ec76b8d990532390a859c07b116639146cd829d1de13fbe37f85b70bdd03e62cf80f89f2f432451d4f878d1e054a12cca65152a28342068a8081f303e47cb82770846096425d429380f63e1a12cc10301f609641a883a90742054456f42598c5e189c1228351075a054434d8d8d259a011c7c740f99fde092c2ca859b1f2e03e488b82770c56108421180fb0206189c31784bb052609640588199016e09ea149c1f715a214b4a3d869b0b8e47740068292a163289c5f84fef82023e5a7f6c07b29953e5e3158f969d9f2a947678aac9f5f01ec5e891e3162d3e5e07c8fac851701ec7548ee305163662147c02d1b9503e607c859525a503e607c828f01ba31c41a8428f81f20374638859b051e040403d8a2721ea515c76d428f81f20374638835101f203746388a271fd503e607c8277048a0a3c7ec842306d254bc25d42e38aca4fa2147c0f9049209dc9dc93570c4e108c14740f981f203fe97c8fea81f309dc07c85950b36092c31782e281f301bc929808f1fb203fc07c842326b212ea171d2871f5e3f641b78c1b02064b3419792dc80f701ec1714f618d2a0cd203ac6c7010d01c6018807100e93a9e0ee8fe7059d35f604b933280eb217403a49598d2a0ce21d3c59f06a10b7e5868f96851f2ed425d869b06a109662cd85950e7a504c1d340ab8d72092a03dc07b04b24c7203dc62b12b21db416f90d10b0e181c88b825900f609dc05590b323da471457b40ab85be2564a2b827704b21db42cc860721a203741d780ab00f6489c858869128763fb400683cb051d256616f8423222e02ac12c807b04ee51344ac923523da48c41394445888a12ea4acc0ab05be43442c382590b4e15c47f69457051d0b7e31582df0156189c753825900f609dc9dc895923da35f4136495980f609dc9dc80ab26ae2d0216fc42304b2256416f8f6100f538ce11e82371c653d6e862920e84f346dc0f240ab815609641ab86c7015709e406e83af04b209dc03d8fef03ce02c40cc80b71eb60b3c86880aa9eb7161c63d8f5a9fdf09e406e83af04b209dc03d91ff0b5202ac16793d9223502ae0558feea3ff0ebc88b90d10c0e17fc047858723d208a4317852d15ee0cbca269333259942c62c9879f0d860e9213cc27700f609e40d5920084f309e42b6825926be188c314807b04ee027c878818f2162164c8ff8c570bdd47fe13b807b04b24d7c31490b10c461b7e2db8b4084f301ec36f819903ce09dc12c809f00f643c40c791ff198609e4a2651ffa87222c48ff46dfa5fe15b412c935f0c4618a413b809f00f643c40c790b10b261b7c2ec8c568dbf15b431183a50bde1b7c5a050b18ada51342d390b10bdd4bfe13b91e904b24d7c8ff8cc31fb23ebc2ab85530c5e306c35885a6a3ff1aa4a1c46a78eb61a9a7c0c52f0cf53dfe29484909d17159c2b5935d1d153b062b786fb163539f61c186db1f0134562b78b0d0ce52d9e2a985d094df024420d49f9a1e2063a35cc58716010e9e60d83a68c1f119470042e592a217aa13fc56d2866506438586ff1635096612c856d0d7209dc13f89f8811b00dc04642918ada479a12cc6b904ee09644fc83af01ba0b94123806d00de) (ReplayFast.packedGroup 6 0x166c4678769114e504c5c686970c860ecc686897189ca38f2467c5cf28b6064407c834b0976054405d83ad119e0e8a2e7c62b0b9d241e25d8d8d042e08542eb8b3c90ff4dc476747b3804e4b9a2ebc4bb1efa12f22e7d45b01f206441a583ad0b2a166c1228627055a18bca80832315d65104296443f98c212ea1d3d45b017202cc7dd83ad26a20cc489c811f259906462cf80f9084212ec964869b042e3184313859b0c5e306a07cc3a70322175c21f945b0bc6241c3d98a27049607dc56887690842480c25d90f1017202ec372822d01f2185408180fb0a9e504c2cd86270d2e16b499e8f470aca173c43f87cf1f864bbc700443f8bae289c2eb81910976516c3d980b301720e9c48385f1097a10fc87880bb0b36165412592d5084218bc31380fb259a480c597855d23b608ac00a89711fc2099ca8a817f03b6340433e84db09ca28c45b5938c92e316542cd86270496480c87892d5097617c43178b2f0aba49f44b8906d02fa0e8a4b8cd8125fe171a4b6cf3d1e8a0fac69c490782021eca21fd45b017202cc2cd8595074e176c1529117167a17c4a3d843f09524a249e8824a8f67175ca2d862b05660e147b345d78b3e06462eb88a903221aeca2d85e30ed2093c38b87b30b32164c05d86b121c227e4430c6270d851ece0c886b10b32164c3d9862726ae1b0a3d9c1910bae1aeca2d85e3049e54a46d945d7920e25b4a26819110c2175c852945b017202cc05d85e3074e03ec2208b77299e33a4953927d070a4c943d945d7a8b602ec2f18769075e445c88290d10542040ca1d85870bae431400a856f258a41ba4b6c1910b2616644b683af0c0e54bc62b496da14a0e9ca2d81910bc6241c67486bb0ed2093c85f8717070a1394993897e920f0404430d45b0322178c1598385264a28ea12cc39904e906460c888a910c24344a72825928b6445c1509105032202ec1d38a312a26395c76b823d1a61218661d819111510dfe1bf83808883160c2c284bd097617c425484412a351ece4b88341130d13ae08f81e48323516c12c80bb0b2616640c883af21a254bca1d85d725be47da0c8c25928b643c405c80b30176027c2108c3b0c4e040c07d951909d6164c3b686b10b32306c51886bb03222d04568808518320c4c4b644ebaa32096407d81030c4e30ec210945b017202cc05d83850d761ac487885990b26027c83381918e86515482f87431fde1db4268948529f213ac29484b50a6a124443081270f66064448350679fde027c5a0898513f2049c8338906aa330d1461d54f9895a17c43f884a884732b4411c823515c151562c9876d2916429c1f9868f1f22076a483c33f120d2ba65688bf1046e2ba261dcc3b214a09641d38ce92a32516a61dc10104b330eca2d862b04b222a4a2a91051a9a503aa2ad0a5187618ac1d3945b19d20acc3ffc3851ce10966a2d8c3b0c5e189c358879f04b2515488b8d4d049a0d147f787ff13095156a2d862b056630ec31393570c5e516c31586b10f3e2d041d1938115130364a7c42598b3230ec21085930c4e4d5c5a0905f28b618bc358932904b24344a1e8d4d2a5e50ec2689455001a2cbc1e584b519160b7a12cd0a50b3230ec21085930c4e4d5c5a0905f28b618aca42862f0d621e7c1d38259270203645448ce18b860ab2544d12f28b509662688ce104b212b45448e999a723b8411b8e98aa5f516c13191169877516c61d862b05651e2e088878a987730ec454862b187654a6a2d82ad0d625394868876d0c4e54a495c901b95a208c411a8b88987749741d3862b28b60ab41c294e521a210843178627020a03f47f0952f1ce251345fb82ad1c6647b4a9493eb04ea160c34e8d15072e406c61d552f870a39c435895291c6738cc56855298a5a47b49f5552182ea4b32a8cc0bb19c1545e1a08a1aaa2722a4738d32512cd09667388258976b189c210948b093e2ed2a87c175227154360948a3489a309f426881daaa0b4cfc679538d94ca0d0455252df9f224b321d3c3a70699343e9c3801325bd27e604f89f886ff099c687837e89a3134428e4e71a71a4c920bdc17b003214747384b6b96d628fa7b9c06f0cf617c456484a89d23093c35e90be89eb1394275817709e933ce04b8274846733cc6918e910466393a7b6cf7323423db461b44f58a6213d202fc5f10932017a3f8cac916a513d63f884f309ea24d2a7cd3eb0559538ea09852ca9bf083c86854d5a406161496483e0a997290c9649490907320e44d654bb868e271aa56c10501fa079234bc6970a5952a612786b2a94f3a844ef4cfd8cfa2b0a674c7851c8633a411b8e2c9287190409247858f0a250c11e823b19f938ce5f8822f1721340e05880b7003133ce7198d03045e33caa44c90f072a2722a35c36d164945561d68515033a455425a4c878752321c1d0518d829e4632a2dc0f9133d515e586923c8f630e243d8544b8dae36ca4f1d0c913c51e9e39f871c82bb050c0ae88370f4d50e699289e2876f1d7c1db4d818e7a3602a0ccff9138538c67188d32a7d300cc7d88132a7bf07dc11287bf95a21efa9ecd325138503e631580f89e0b05ec26e439183b23c121b2c45d06c90e1e1c3839112494e561c081751f260df273cc3ad1f7600640f2811f06712d3673c81e48d5f005c5a6425d8ae609743574fef867e25c24b7c33f12dd1abe7f786ae83f3)) (q (ReplayFast.packedGroup 6 0x1b1435f80771d560d3421285e90f1741fc10545e9875a43f41058051a2021f6402892e91ea9132e696841a888b15cc4a886f70bd110fe15690d1056501de8f68eab25be132c7d88ba500f203f4082803300ee013c56f8c3f111a5154a6891b3026e12c423987df08ae00fc076842520fe09d421f88bd01063ebc3c5443f899600cc61f8fb1174a04dca2a84b11d56109483f8079111a03f40828077009e2b7ca6891b30fbe014c0308173032a11149ee843e888b109493e841b062a111415780f90f59223626580331f6204dca9f8ba500f203f40828077009e2b7c0298c3f1d560d5c1a694fd0d221b149888c4f1f1e30940b981950e7e156c2aa880f2572179c1568fad133a5062265d25d0995186e86489668997132c30d94550d7e10fa28bcded08b237c2265ce57099628d4a0e93fd0a72145a326d08f0ab631d228bc0f91c79132e30d8e5728aa01e421f8eab0676132c20f8539283a2a343c08a7a89971b1419d8691075a041407e8eab096a0544a568979208650743f884cb0a2e1cfc28c91550e31186ea2a86bb0c9a172472b807901fa3aac30d9043283a14e458e84b509324b7c9ee908f0835186e524896f111a186a3f8c4d70fe11936a2a8691075a3aac2b686370d824b7c9ee929328062d04a1486ff0c9a0cca2e7c5cf295910fea8a843e9caf0184a2a84ad0962395ca8ac34512bd544e18a841125d22bdaa7cc3ad1f76342c0f2816d0a39537e2568a36a8eb507451a545b9f46190c9acc11f02364d6418454559d5616a2a20c5bd080d3aa65db8ea8a7f33eb41b490b29b77161c86545bd8b7a36ea9e8d3d12839441613b9104989f0eb462753e9985a291a9e8c4c720853e467c8802d00523592958d3eb0565285e9588a16993b079c8724ad788d628d24bcca8b12f22b5c5464c4f989e327419c536b94163b428ecd21905510146028936b15ee4762868c25f0745327601990d119394e3608c8ba4a6bb19a4361531d920e0c3297fc3ad0d2225426b6c02f1ad94a4e96f94daa4ef103c9499276a5cf1d9c38d52999a0204ea921c3ad253142869a79242868711ac1a14f45868a25e2421c2631e8911de880909f0fb110fe76c8d9900523b8c2b1807901da3ec47f5843f1c86115c0fa88430f9a3b743c8800103024fa46f490a108d6061c77284771dc13df60178f7ca5bf155c2a985a4a5ab25e41758a8c9ac700a46b14d6d804e00ac6b652b9884a2cc483f938708351eb63d689c4a52b014c7fe416782ce24c293ec4250836490e5989493253947ee4e38c999932270a8fac7450e7e193c6965055830a415288bc53926394416a928faca1c31dcc82545a38ab2168a4b7c34512dd434e7728de908d63b623c5cb431af238d47208e4d00521e2a868c1e7117942d635686b712a2285a850ced91bd2118476f506fa9a203e2833c2eb1545406e2dd94daa01b074c0d94fef9702399c1434fd194122a3430e8a609f5315b47ad85a49f33425c1674f919b3a00946f64f7d805235e27b7d1cd23510b962b9870305c939267248e2b1fa220427b3ca8f26ba2a1a7adc55128e93d1610e855c86cb3b7c6cc8edd1dc20d946f44ecf8d2a45025edc55b17b52a7e00890b482cf2aac0b38a9e9d5f1d1419c4eab80ea01e2735c07b23f5395e51b9295147538ce0e781b28f3f1db43cf4d899b123ea26e2c07b2019360603d8eae97fb03ec5fe4903868e240a69cd1f5133d18de1248738870f0e1c31b4beb8b6e2faa698c5652a79238e2a988e285a71d8c1694bb780522eda67ac07b1d552ba603d90d285e301ec178423984722ba2670d01b1c650ffe30483fe84a301ec1284c61854639aa61dc4c708ea154c20380170aaa114a3dfc1f70f7d18762fd861c98330e6c8504bb580ea109257dc07524851f7614e87dc8ffb0e3c3fe49b388e249924a1c07b133d238617490c890c729045158a3b1b8a2462430c8e105b1209e7238efd053a3672211c07b1b9637d414e8d6488430d149fc437f82ea0dfa1d3c643128501d6211807481f30d1495c407595f616642c9807501f21a441d68860832344e499440758c562bec07c8691074e516c03a80b901661b1c59e407581f201d40a88421027a0644a2d932900c20acc1c28827264a26cc5534827904e0d144b34827a2b6218c1a2882712c2442c4b2407595f603e41d3807496d7189c31781da967b3eec19a4afb874e064407c835719e9233e7ad85a6874f233c1d380f9075a1a44a2d80bb01f602cc05c8fbb0206079408f91390eda189c7c8852c919f03e41d386910eda18ac1d688ce930f0ab44838274919f164ca2d86270b3214b45758ce10ab9134622e91ab1edd0e9e21083a6887f3b645a18e42874f03e421f84d10202516c05980b91f760eb4a6a83a706564b34313862f119d10fe31580f928b6134421f8907855a0da415948cf95f614b2326cfb105520dd459244d186ae064621080f903220d2c26882452a01173e3268d492055134607c819128b6173c05c80bb06963e6426881010166233c7dd83ad097616542cd82ab120e21bc8538015259a54545da49078932048c9a8913889a3516c2f080f90bb61a542e7926b257a178c05c80bb03220d2c1d684bd120e32742ca86230c522cf426882de919f064407c834b0976233c1228d8c919f03e4a2d85cf054e06441a584bb0d360ceca6f83ad0b2a) (q (ReplayFast.packedGroup 6 0x333274bc12f1d2d316e62d8a48a04b065c81245b397b64b0c2b985b32756106aa0fc0b5017a00620bdc10302f64b32a0acfe3274a045408992cca7e7037457d5359a152151c2ac8e229fe344049018ff1283e0b22974c4651c113d6670a84671eb11b163628772862f0c5c9cc50d9a1b20b32923ce7b026e3eec08b8338a45b0c84191837703b60792518c3ab146126e62c882231372015420d4e89897611cc1ee84a890930eb46c68849082a2baa3dfc7bf0a59038e071951e9c7338e409781ba90c728c44314e8592a24fcc2964e818e6e534a5efc01d19a507d631c856903ea48b4505422183763e847ce812f241e08845ef46af8e6a5332228c44d08a21abc50a41978346065c0f24e7b801e491a3dfc7bf0c252d262c18b50966f2cdc22f8b489cef179473ad0650e3527de51189f70c3a295a1bbc1e506ee38f26a4c6d5295d2956395912089e713cc7428a5498df2c3c8544a559cea39ea279ce891d0239da274ca4b09d22912273c4e709e62952324c73525d10df686a953883ff07fc9d1837d06f619246a4494198de384226ec17309b924f64a084ed12794ba639e87450d2d3a1623284591d094846908830920fa2dca908c381272a075c83e9210a3d7199c37b858922392ad62dc8ab4a34b4d6418550358b121572781c09b06ea09d22e0c5c120c13a660cf91a48117022c20d4e69891248f26cfd07f287925e64bc8b769a773bec69183eb1e0534d66618cf49823367c1f58cbc9743419438c49478ed233aa3f7c0931821173e2e9903517410dae4aa8e688663045c59242d986d60cc211cc3e107c6155c3f74237895e0f8a079c4650dd60a22077c62b0b9e1ac407786270b3e03e41d694bf29a2052467440ef8b9e167c16c84b1095e164c5bb85990ee201d430a841d0c4e14e4a4591eb04ee4ba407782391c6234ec74c8b41290a5054a0c8d35128e3e6c2d79513046d03be079897b119225dc76d80ef00ce0572974c075013e0904079c97b119203cc4bb51eba5d2431c03d8eda8b9f092c8f58075048223244c184b900ce4b242e75519944e4b2425c4903920626b2968c07b25a140dea099036a89b126c5b751eba5f20b6420e82410496513271ccfa123d63e7471c544d80ea23244c1897709561ebc4bd52b980f652ea7a9c45708a2185a7a7c6fb0e9d39c619f8a6a913f227c7a986ef1e9d35061ba92b89073242405288c885b320e416c83ad297e1a44a6881490c4e33a63b6879f16490b6641c859f00ea33a41d7823901f20b645f84ce99072167c07c8d41070a33a4738496792d625744b386871209350631588390b3e03e403a944d19d2350416c544d8b3e1ac407c86bb0b32164c7718ed71a323b9437686270d8601ac4b549479db23b9476f845f128d4fb67798ef10dd63bba700c5bd20b5053e0a78e00a72701d443052ed89324d5289bc5b125d932fe25682df230d20e6a15883894df022c53742898512423241cc62b107108de65f82371b15428604d90a09e5f06b489b4839849620e2700c0e7272520e641c84bd08ae09dc03a8615084e41fc4308edb081e251e76c8d191dc64fb476e49179e6238047978e06907320e448b86270c5e251c03d8bf10976546ca8c4917928e245c41cc4bb259220e24a3c24b128d0d5692983551a25251e03a944d097633a4964894700f63fb4661951ba0fe50f476d4839938e20e44e1551980f60a2c9dc8dd71db5236686488d8aa2700a406a55078b6203524a3d0c7128d4d7e36b839e9caf4a749af90b8851340742e642859cae0a2414254fd8cce19bc2ae548d962a0302a2ad4bf01f14bb62b292ed03e95066587844c9edf181c7b753438182024413485c69d374d0428e4e97825a46a269acedd1d2e08dc69a4d3b9a763a6c11b8ee2a62300341f35259a4b207c27b6c0151ed94ba67358d18916b42e445a909ea5bb32f40058d20a573170c371527d835a0312908c11b0615245e03d8916a3db0f9c4c69210a37701d421351b38b0a4d0a5becb7d0d6945563f881e48f0b039c8964241aa0e33a43c28240a1cf2bc42ae50d18ae234fa7fdc695066d3ec630880e905a135162c38d449f5f14b42c4869c9edb004c0bf8c7a9d7b3fec8524eab9a4a339414e8cbc85130a2414d8e369caf3af47314d599ab214b250ccc7b225915f689680150af91ad635a86ab0d862c3450c4e3d82360c32719c07b25b931d6241948c989f120428f493f918a13cc49f4c3f92a2536a61bc919072a29025d2c32106d60792521c7030dee490a4cec1d51c6506760d4819d03c9014603c810100a125e637d8af092df1a4473c495ba90a137a446c1a5033207923efc3ad023646ea3d6c55121cd13ae186907d1649046e08d84ea8f170b942f64077864a2f7a028ceab00ee014401985a91f6230fc09b84b10f161092028d25d00a1173e481895a80a3173c75585fd0b523ec402880770a721aec25784510cdb4b54268cf6d186e11a426846658552250a2e7c0771d56082c755807721fa01e402884b50c6e173ca7285e88b9f405c1d681510b9e21ba028d455096201dc755820b00a2539475585e9a0fe1092028d45500a201e4755807701fa082c332866d075a3e6484b821d16fa0b32028ceab00ee43f403c80fd28aa17a48f683ad084a1b0496f8051297e41fc2af898727ba544c20d405180a2290a2f4d1ed28aa) (ReplayFast.packedGroup 6 0x271439583b486030c848ca81e484f30c8408d84eb060209e2736c0752af913be48789bd09de27026b8c53f1cd926466b884911321568e6b88a34ab431cfc2ff911aab3f124494c4c99947e562464c559da64e295aacdd29d16620e64870491d82522472a7cc539283905ee2f8814f02f5491e059810301f60d44a7c913900ea491c212559989a2240410055978be212d2acace3d0671504624e8f568de31acca0846ef8dde1bc478c55939e2a1bb478b4d4195d63504296559183ce26924c8c07b1321563e35d860cab1b16a496f856d27ba4a4c3468b50ab171cdc39f8718ab1301ec13553d78aca4f5c8e955878dae1dac38c45898b120f9aac2c559236e483a306ce03247913a635b86ad12a2401c274860d0dee1d3a70cc41b013256140ed4097812e076c2e18e18a8b307640eb9458a99b037c5da4eeda99a29221afc35f202d275e03a85a884033bb47778ee704023baa4c8c99113ad3ebe37b87031f5d3dd60ed837906a93a2e7458f74a8b32b24a2c5305a60a312279ecf3d21ae38129afc71726be1c7aac2c4d9080d51667ab907d26cd29362a88a4c9e9f51647a755838daa2852ac0d06525cd243690089a7121a42ea8cac09706e6465471e54d7a8f612a2a44c0e529a5468e39d91a2a88b4f3c69d86eb1a4d4f6668393d8a6ab41fca225201a40252229a3d353083517e661b89c50bf226ea52dc2650136554a168c04b05a23ec49aa4409824210224d2c075268d111639e8733088913564d089a5133610344c444098132135420449fba42a535a36ec9fb05b6296a26dd215213e09cc36e84daa3a315d42f58f651eb649542dc800d23a155fe2f68f5b1ce94d1e9a38106aafb26a4a958988892f26fc4e389c5092e26ea373c5fb0dcd55ee89c8106aaeb06ac9d24e738a5239cc22a55419e422eaa8f0d1e117e5333e2b98cceaa43083c83f4f93aa423e4a74cc0c5006e3a6281ac951206954be23284591e2554b661689a6aa47440c92b82ca999f54ec33b46738ae6333c339546ba0864fa288cceff1bda3b4c88c8e46a7634ec447353b588ba3cea74dce9b07452ace29085250a4e2aca9acce7b0809424e84983a2a66713dc47f52bf806e04da1bfc01706fe09d28f5d0612a5d2d3613a8cf301262d3285ad54111f1044e09b8bbb02252966787845f1e2d03ae16180ea94a3177462b44e9a16a4afa273c4e909ce29642768a50904f01ec41344b783b212da871d27f23d539a635d8e6898eb045463a4f898ed64ed249ec73321c51f0e49e84e50f853c0e2e28f02993b02ec64e4b8197023e228d5c5bf2ae944560ee91149f8f16147e3506ba0d62c0a809c6432025017e006805e9d831c1c7604bcd8ade2f3225bc1cd096d46860489522871b01ec1c650e38e7e51aa7a5c767266524fe19f952c927b0efc8d047c3877e46aa1aec35d127e24f22fbcf4b1ea23cf48718db08beb17d42fb87c289d313a452348838eb6220a0c5d3590aaa42a20c4cdab031606246b45579a192264a4d5d18b037124364d5890d09ee269aabbc12f025a00626d5cdff1e66061c6d54113822612a26eac5bb1baa457a140ce4f05023ac2a7ac76b0a0a53d2052c0a5133d4b969729524aaeb0b1c4aa5573841e4b22390c1f715a21c82ab8ca41071628aa69fcd3f048155be51e82ef11cd55b626088f6a72b41241e385110375187650d89f10c3a28f27e9c5b707563f4c9ca956b875a0c8c4a855699b46393cab3cb871e2d4c0e98183a2aacb12c41e35563858a44b24dccfb50fb226e2ab0c01f2231557e7878df308c63c5a9acc54702e64d62a9fc2112a7d557610891a8aab73a049d547e18c6e1f82aacd4ff06a1555e0d081951161555629f8772aaa74e7420d52e988d24ba29b2c01126c91cc639884b8aaa3098433d554f89a2455624e849b22a90db6191836d0a595536024954caa97428415455479c9e1fec77d552187560c1aa36d285055107be32e81eea533134451a524f967606ca8f5d30728d93c1e38191ea9a4f3c1c9278d26931b0eaca9047e18fc226341539357129a1f842b682a726ae39e637f870b2a8d2636aa786c70fc215b44c685a90b4216142c19299016602e408180fb1cf20d42a66c2db13e54a669c590cb0ada16842c293572a9653342b685a10b064e2c9ab8b5105524bac2c2842501be106c94c8b30aa9b0adc9894913924624c430e8912a48f053c25d4ff185ce4a223f0c6c70fc1290e23287408fc307b4087856d0fc24e2c0f686ff0e16554a4c6c24511591f8697d86c72a9a1b1c214842d0ed61774122856d0b424e2c2ac85850b06263492385392aa21c6c98386d70daa0c34942841b03ba1f824c6ca4306a10b9e88082e681cb263407280e907c53a2674484bc85cf3fc4901855105cd491e1ce81e90a261dac86a9551250a02f420d81d701c606dc096924706a1461e2559186aaa7490c1a85551aa26533273cd2051cf1553ea6d86c703d955360f694daa3e303ec8f8554b8ada552637b87031635551e3638b1aaa8b075c20d5543a5ca4a72a9fc2c52351336e66d8df2aa7b3fc42c8552f9fc20aa2a94d02b092135c629c84d099b7336c0788d70aa3f07ac9fd551b9df23bfc22d8efaaa2741fc8658428a9a7440459887d8a837505c22e941aa99b0aa43b585390a821c6c74086d725ae4a74049841b020e10a2666c023005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x497407e810100a209240f5824700da01bc116806100ea03b42cb859d0ede03241268fe1095e0e4413b8b1d0d7612c43588dc91376501c74589b10b5a156c2e182670b7e11345a08af701060fbc59b92cb0f8613cc982812727ae3f1419f84f90ffa29724d8c0750b2e16744dd8fe11b920bd44e089b1075e0eb43a583ab04ea005c2278f930c9d26c603a852d166a41f432793c91361270639f874306e2192c86594bf169926ee2dd82a31cee179a4d6c33f14350fbe53d8a610d122a1a1c8c051083e165c2ce80c9095e3f8492e80fd020201b4037807516ae0e445c0841f00f607ac03a8b1d0d7612c43588dc91b7a2cd45a3941d27ca4d8c7854391819201d4028859d083e4c642cb84af1fc24974036806f163a1aec2588dc9128626ec4de89bf13820f4ca7c84310a8e3c02064c051048e4c543b7859d0b2e107c080806100ea12c425783ef0b920e442dc905f0192490c03a861c8723018402882490202107c92e85970b3a1dbc1239315096212bc1f785c90d621aec03a8b1d045a26b413b82a907221bfc2ee8613241618721c8c5c900ea03b4a6d8c3f17b64bfc0418391089a3f442798b37260a15ac7e28ea51ce213e45f249ada62a01d4a0185ed240e4bfcac08fef070a56244d643ef9f5a0ab44c789bb137a0fbc4df49ad927e26b224bccf5133d094e2b78ba681ff01d42d48249020203fc08080750b52092492e822d048e03b424b8d5709724b245138ee31dba36641298e429aaf01d42d4822d08ae355c20f8e03163a551c6ad86e50dd643bc4814d5ba5f23b746cc8e430b5e4f5a6abcefd0ff63942481ceff0ff6394a24bc0750b52092412380610202107c7f082ad00ea125c4e392c912051e9e39b87a69a2f189c688c74f28ad33fe03a8e9c99e715b462b9432994316146504cc788b2080a5b9c4670e811cc6296832316e501ce3988072994f009c0f84c9d81ca1f6264cc53923762c725e6c6bb1799321e121907e98ab178c3f04b6791da0d0447e4acb983e15cc21485ed1eb60b947b294f308352a26a699287080d28ce6ad800b198d26360ee84290bda3d6c7409346909f3ed44dc944d0951212e99289e090774f9c77e45e981b6213a217d07f0c223e121b9ce9f18aa3b1a18bc6c700ea0c5c1b9842f03ce489c9fd80d90bd201d40f682711f5a267a2f4c373085e489c06c81e727f601d415982ad072e2a2413a93870aae2d9a217c17b06e604d42a2842f0bd20cec4a18f968bd301d40f5841f27f607b41388fad00ea250c2558496885f05ec2a2835106e6091421785e900ea07b44c395008bd301d42f4442f82f60dcc1598c8b0a8a0d44879824500ea107ca8f842f214e07b44c38d8d197201d441d8a11288a2ab241dc919148221b451b45f980ea3262275c5fb10950de6287871e86e705ec01b80fb0206505425b81e501624bc218bc56d0fc2479a14ac1ab282905ee363807502f60a4441d817b82f6059c1598295128642cc15991fa852b059c0bd82b321660a5403a841f062e17e429c871e862f0acc4a1417b80ea07b40bd94031466059c122833b131905ee519817b00ea07b470180b302ce02e41a88fbb00ea1f84155824501f6040c92392cd09d60de41b987190e6a0c5a519c17b00ea107c58e498d884a41fc9aa8a3282f7040c07d807503da05eca018167048a0cec1a8898d190e330c18090cb0e7e2b2c68b4c87867601d40f69403262a28ce67a826b2af9263607d80751a26355c67a826b1cd905ee0b380750fc209144c680bb0e3e02e4059817b0979263608180fb02ce01d43f082ab017202cc0f68e03048a107c1a88fbb259a13ac4c6837322723634a459350929b461c25c44eb99e638f475790ca84f301ec67f89e082cf059c03a894d04f215b413f86ff1eca1aca13cc94d02ce09e41228a330d8e26940f3839f06a213ac1b4950089d70e1419d8fad00ea109483f84ea94674bac0f5876b14660e7c36b93489467144c0da494d82ce01d44a6856d1cf125360b3839904f24ca41228075055a550c21784250d8e41fc15680751c0607b41a882750026005c98e8d8d06722efc3a294c2885f0ab41cc932900ea07aca8f876b020e4e7406c8a8904ea1acc2a98b1a82cf09e499492eb02ce321c1d481d1036a14e44d2416784f225349948075055a059c0f392271a9a327406c8a8904ea4e7435981ec82cf09e44a680752652091419d83a3120e1b1c1a8920f0b4215c4a80803d120e0ab412f92eb03d6107c0838fe1242634442178a3f00ea14e48918a4102ce2464519872b263509e613c8245194e01d436384bb1c063dfc1a84ca783d6107c7e390f100ea1b1c70181ed04fe0d448309351194e12e47bfc151276d329e0f584ab194e1dac2879323277e03ec7bf4ca78742407c1d49123092202dc0588d0320e23eec56492f701ba25546534a33a6c2059a206ca1b146628dc20689f084f301d43638e03048a02cc05c83511f7609e425d93b79b1a46dc9664279816602e436383511f7609141509315054e02ec20f93b707461dac0f5807501f614e413c94f6a76f107c0f580b301723eec150824525ee4edc89c921326a22e946c6948a89d701d4ac484eb138d05ee03a842521e212ec07d817a83fb07f41e555a5a42e437c05f43ed8bf60fb28cac31f234920ee03a87e090031b5c7c443ed907620041f644eb80ea) (ReplayFast.packedGroup 6 0x4644130824d013609a41c282f50e46270427189f5226227ba15cc9430c3e17cc865898e8193032403a89c4819303fc0288249048e53440ea80fd00da01bc082896f297e0a0c080859d0b2e01d415694072322093404d8269070a0bd439189c109c6294c8988a2e800301d40648051048e0004212907f05710c1600080510192091c12492c90dc641fc51d82b98572442418242d580f622cc7fc42838506000416a830580ea3aca16ac28304ca172400080510192091c03a842520fe26d42fd82b9867e27f2141c2650b92014407f859d0b2e0324123824900ea0eb4964869129220ae421289b50be61b0c14142b980ea28f2141d25f298509960648a3a83df15a40f7414781062c8c5c893d317ad00060288249048e1b8c83f8147179203fca00806d1ffa0f44000840b0b2e167414181010192018403a80ed0d8209945f8844d0d8630fa132c075268a250c1f882a9105a0e144069112828f00043718051048e41fc12480ff0b3a0a0c08080c9045a01d407686bb05aa01f436f8e43268a250c992838505510006371814700021d2c94f94c28003014411680010492091c07f85970b3a0a0c037806d02021b8c0a382b90ff641fc08280fd0192099430495051aba1aec3a28457096a3dcc24e8e7b0c2d0ae6205807501da020c6d6802704ca18242088f3920022c4479f8791200e1f343e181f084cb530c5be809b0b8a42e4aa18b3100321a3436d83050895051e00086e300a2091c83f840b049203fc2cb859d05060404036807501da3ff4a008bc904ca020c6d68f390d86009c80081471e7d09965e480ff280201440368ffd07a204042ce8597019201bc124822d00c215ac7e1802f0f9a1e441f8882910ca099459186c126a6025ca56426580ea03b47e280a91622060403e8edd187a00649a286c309ea14d2000c6e30816014412480ff0b2e1674141810100da01d40768b911af6396401480011ffa50045e486c31cba4004731814797b63a0a000c051048e03fc1248e43128601d483f80c9268a38b40808d7b1722102c08280fd0b3a165c34f822d01da396c35d8e650002397c564867b14b60994134849d205a2d32000c567009215fc014845f0c660f144088819102a1ddc3e8883d0f2621d41ec814521560f5c000865b028e0ae47fa84388dc703245da46df8f861b8c3d98d9085ab03b4028822d02020b5408280fd0dbe1f0c3718bd71f011b8e7528d991b5a362c6d7802f0afe553236fc10501fa01445c88f8085ab1b7c7218d7b1c5a396c71b82d5254a15fc024878d0d951b7e37187c31d4a1b7a3e1c5690ad63d02371cebf1bc2487475d46df9b5a36d490e8d688507040403a827705062d5c7f5465594a21b7ca6d45f988d61d02279c2ad26fe45da270c943075242cc48643c181061fec02243b383da15b4a19947b290d0e4676c87fb1c85099e9c2958a81ff01d470181ed01920144123806f049208b492e80ff04ee040407e8105084a099c1c8856d28664e2c2f385830b0a530c1e082a31cce2b440418bf117ae2c8c61c8b91009200bc5ae439184ce014412380750192109483f810501fa040407f827724ba380c036806f0492501c15683910766104404d8b31253e006468592312b350ece20580ed29860ecc226439180a2091c03a80c9084a41fc08080ff04ce102c13b925d0492018407683d11792532c1c8844d9dc63b647218d991dba00bc80043c1aa960aa404d8ecf23490e4603a9345142245648fc8a6684cf03240288247049250aa07fc0ff00a2091c03a80c9020207b4a01824923f650ac7f540ff80a2091c03a80c9084a41fc03d85f8819301d406481ed04ce500c4a180fe84cf01d406481ed04ce15b42f3876b00a209dc20f925d049208b458e839107822c6c37b92f907df3b647218ee11dca11943fd43c1875a42c21c8c051048e0924064839109724b2403a841f163a07b4133856d0bce1daca19858301fa2e549c582772632497408081eb00da01bc1168a271dda0f0458d91551cce3dcc37b84d1135615121e0c0ed03be020c5918c41172212a41e084671f8a2d7c0c090e88723032413b925d00a20924116845707220eb40418a2707871fec5c84391895601d420f8b1d019207b4133856d0bce1daca19858300a203f45ca938b24ba04040f5806d00de2c6c73386f70daa1b5c4d5852925ae1514248426780ea03240f6841f2632497407e810100a207ac1238061055a03fca038385072215bc58e844d2a0a28441e184ab04ce52b409e93708787107c92e80510492091c98c80c900ea03fc1c8856f03d603f458e844d142212e477692c9144e0fbc0418c49188a31041e186550efd0fbe0648051048e107c92e931900ea07b407f83910ade12e408082ad03d603f458e844d2a0a15443098fe1280e01b403794ad20d60fbc6b8444d80da01bc1d793c9219600643a2852f15923dcc682439180a204041569407019203fc03a8e0301fa091c036806f00c216847cc904107221d0ca56813d070a01d49b88a1087df0ab41b887430e6601d470181ed097245547768f050dc63b0408984d0872301d406485a10b06380c07e8051048e3e647bc841f1fc203fc0f6931900da01bc03083ef07220eac0ef827509522c74255801709c2114a1c8c07507210fbe1c2807504ce0e46296876b2aa9099e1d68075142247bc9b840c9883e)) (q (ReplayFast.packedGroup 6 0x4ffc0cc92eb085104be3158513003206ec2a081b7025e05c484d816d03b2075c01f8ea10ed654ec172820d223649ac11086af230e1fc44c895988443144c00c812f0a8206dc1728f5b03b215cc37b85d0841b01dc214412f8a26006403b8cc10bc610a203bc03f1d4200642a0876b0a26107403b81bb297206dc0eb81d902da04bc2f28c550bba02f48c5820d04423c1c33384ca844354e4274822108361d149d6422180ba10541ee8ffb161a3eba106c5e52ab60882097c0190a82144c03b81b703b2075c0dd841f083a00fc3b58acb0ada55fa03bc41f083a00fc75080190ed6144c1c2839d07361bfc388953b025e075c0ec816d18c206e403b84ab23a2461a03bd53b2256114c268807683731f647d886111bae012a097d53b083e15040da945305f2426c8c3845301c713448808077934623a44f98a45149216ac516403f8032150428985b91f3e00fc0db401981c604bc2dc8f9f0a82144c00c92bd037200fe1ce828c8033038c09785b91f3e15043b58513083a00642ac953b073a06e473b9495250900660718411081e102c09785b91f3e43cc03b85410ed6144c2008277073a22cc2f2911d037215e404f9285012200dc7dc86d529ea046485492430d2e3e8c00c849315a2020c6708045007e3f0c3e287770fa20f641068c3906263082200c0e3025e16e41464377a8220792097c0e321e60ddc1be812f12860e7405d82ae86ef038c1bb837d8ed62cc482e93c50736427a1bbc0e30ed6144c09783771f72087c8d191810f4e38047ce82af059a4b421bbc0770ed6144c1bb821f20b90dde86d90b70da21c5a10fc39d128504be097821f255e12bc91f421f9f7204bc03b80e30d7618348cb841d0801051e85e83c4825f461403b81270ed6144c29886e50e3e343438b81ab0d921d0c36a86d1066242dc0978137aa3654bc52c412f830204bc280885310ae216440a887b112604dc0a38eff1dfa22e47564147a122312c78c4137907a369c6ce8d97163236846c78da50ace18d45de85b10b9a32d434085f5110504be0c08efb1e2a3ac45db91ce82273b8c6cc8ea91db101de096851301c612242398fb902261f1c3b581471a1a1c5c3a186d3218204dc1ce909f032a04bc25884ab0a823a34a2081e50026054c10f807710bd087e83b9105133d051e0718513091211cc7dc8113026e0e7435041378a82144c38f8ab50371044e94281ab0e3d038e3b58513028e0e7409b80bb006e02d410f85e30852044c09684892aee038c74082219cee0f7c20d4113828e0e7409b821f0bca17742f180bb085217dc2a0876b0a26044c3a1860d0e35044e01b92bf0a5e12e420b947b0225087e0a385f7073a1dac289886484334d9481d4137828e0e741598147073a17942ee85e31d42144c2a081b902da0df47ce8fa10bee22cc3b581371ff6086495684890d5e3a0473b821f0dc6014c70c8428843f4ab42e48e3907be10a46a6861c843306e40b78fa12aee0ecc25c4137828e0e742f285dd1d42144c2a081b902da0df40ec8fa10bee1dac09b800d025e12e4a3d84a91ffa356209bc1470bc60e742898541037205b40ec8f9d1f42049c3b58137135612ac2448f891cee1b441bb8221043e08641058a3d135a47bca6c45f78d761504258851318324ab475084af0a8e051c1ce88b30ed61b9438f8e810e3643cc2f185dd0e861b445df82f521020cc402880ff0bee02ec470c8eb1db517de2fb8a3512be3e6c71848b3873a144c45986bf18aa1c7a459c39d0ed6144c62a88658f06468c38f848928ad051e4328147052301d4148489d8dc62bea0a3c6c7028d21960a386c70d9d1a86258828a85ab26fc4e389c50d42263a0a3c14705aa20b603a86cf947e267c473807b05710b560a38291933e28fc51e807b05a90a2e3158290828f0a2c8798ea10a821dac28984b1095e4ab473d8c1918b21b3c0d5862b0ada0a347d486b1177e54ec7b2822d12a230940f0841b085203b44cf81c1028d1b3e289876b0d9e20b43a186bb0e3520b64a8828c8d9f1ab435741c1947228ac51e89ad0d9e0704a5f820f13e10a2e41684b11cf61dac28986bb0e3e1c5c29b81ab0da61b4417a95150516267a416c82d10bf06ac97c88379fd6267a416c76b0a261c7c38e87a72346122436b86d3066212e480b8e7b144e09cc142899e905315042899181234612a43fed18d1f410b963a2874b1d020b943d3437d8ed6144c23990db06f91ef6013927b194d1ece8e291ab0a591e5635f91d4850f0a1c447890e8f1b28fc4d48989019e23423b2c17d268243e40f246e78e761d0c38d46e3a31e014236fd22d2349188e3b4856f0dee17643118b0921cd196e2b7852d28264dca30fd045242a46fa29bc71f238a50ba29acadf2b2913d617782b889c707dc568935c889b3b846f48d991db23b4444e8ee488972bdc7c34425a376109221cc2ef0e5650c21f8c3af0ed214b402390650426513a1dec63502161ef2182c34511c1033e06785fb05ba441a16ac34714a90ae6033875f068e0ef407b428381a241d441b879484d316e45d74265872e44ba082c06d00a103fea2a93ca81fb35b46b1400180a201bc07f859d0796000413240c985b61b9a000c3050506041407e810100a203fc2ce8597048e01b403782490eca0004a5f896f29a2075429b885f10ca1fe444382d50192442415c82ad280e) (q (ReplayFast.packedGroup 6 0x3c7225bd1af1e39114602590171fe1109e0ab83f3a1e637f21f6c4c716610f7e645804d001a12dc0cf88b087bb1da441541a78ade1aec24081a7291d0f46296874f232e06f21bec48920750c9e369914485ab130c4ce42d1a12e4e1a10fc7670b2e16745d0421780024e02106c019097905be00c816f03ce02ec101c0011349080639a8fb282df05bc0fec019085906e60ec900c834f1c1437c8b0d21cd066e1d6923927be03ba0b7c0750032109c2f1839d056605bc0dc851521f618143b4839d013e063c0cd8d11217d066e0b781b90a2a43ec04f818f034e066c05a86050bc60e7436b86d31fba07f40f2841b098646ca0fec0e9255106e630285e30ed24f141ce871f0e3a54442b790652342161471d841a82df05bc0d685e3165906de2b78a4d0b4d05be1ce87690bc61c741278ceb0e3e15bc862816f036e422c07741b7a0924884a88416fa4ba178c1ce816f1d2209241ab416f82de0e74ac586010c064c7c3d385150c0e0aac8bb827517aa190c91e416f8ed20e740b782b319d6504c0d689f90a2a345c85f416f80ea0e7400c816f0a2a06dc045824f0b2601e405f80ef0d56138a045c075011506de2cc84bc82df1da403a839d0e3e1c742b7824f0117431401fc07901dd006600c86bb007e022c289876b0e2e093c00c4097a18e346200cc08b00ea1b3c0b7803f003215043b58513073a1e0c0db9181012e0aaa0b7c08b007e00642a0876b0a2605bc1ce9511017a06dc38f8ceb0ade2ddc5fb858702da54da0b7c82d0115059e2b2925882c312ac774412f8dae4cd2089c5712189022e01f80190a821dac289812f083e022c0dd81b52a22075c0ec816f02e6044c1df92711a1a430438b9441238a106c1e88161220218647d68a3f13520fb44c44161896212bc1e383c90aa24c42089c0190a26150404581b502da05cc0b781d903ae05840dd83852a221f1c097841f007e1dac08984b1095e3d3c22790c10a6e1344a2080e303fa26f2089c0190a26150404581b502da05cc0ec81bb2a221f1c097841f007e1dac08984ab1116059c7cf8203041a1bec10081b90c3108360ec81d71a1a553a101ca8d151e13d447942018df64ea40dc93e52836080a089c0190a26150404581b502de075ca8887c7025e107c01f876b0402115c97c820d0aae154c2ad86090da645cc0ed86510d3a044c844860903ae171ca788619220a0b52089c0190a26150404581b503ae5444097841f007e0604025832708360df488086190225083622b80190a26150404581b502da05cc0eb81bb2a221f1c802812f083e00fc0c081671f3e038c30c811306a20d5c10682172b0908363b594fd22e615548c342018032144c04581bb2a221f1c01f876b1116267c0b38fac83fb1c5c26886c9151a29c450487e711e5038e16887d8811704bc01f80190a821dac289808b01c6087c0fe93c5073a1e0c05e81b70e3a46840eb918b0da6106c1ef83dd263e53f425c41fd807e144c0fe91810f4e1dac00c8541036e3dd409785072342075c20d820109560b4425880e30ca2107c10688d305a9083600c85410a2607f40db803f23021dac3d38f7519e90806289803f03fa1e9c09780190ed615040db91811eea4404097841f05f200640fe85070a261dac01f871d0da2114c8d0808b0032150428981b702e2141c097841f0401080e5468a09151e033c47942018c324f94100941b120107f609780e31e9e3b02071c12f0116107c01f80190ed6144c38f8d0d21821c5c1c2839d0736087c1aa86d50da20be48c38b5301c5022e20f803f0ed6144c1069271229a00e41ce8d0d21821c5c25593bf0186307c3a181fd1c02022a097c12f21e2144c00c854104050b962b888ac841b00fc00c85130376488438f416780321504289839d1a260832097c42900321504289812f036e05c40eb876b007e46043d394b9037653bc0808f75059a059c17292031f1e0cd467a84d50032150428981b703ae00fc3d391a30ed612ac8aa882885cb33d4120824b1289059e28980190a8206dc3b5803f0e3a1b440eb918123461c7ca5c86bf02ce14d41a84167807e144c38f86bf003206ec2a081b702da340c08081d724060d449028356825f10a4097801905ca087c08086c706ae3b040b342e58032150428984510369080e26581b4825f0e6c1ce803f0032150428985310dca060409784e9036a087c10185a9045a0fcc2d5896d1e8e3b040f6933d05ca3d24689850110b6215c3e7887b201234c46f045ab8a8200c40808ec287e716141f942038032144c2a084e9036a04bc1cd839d007e14c43728181095e522c2d580511e8e25b499e86bb25be0b94689850110ae205443d82031a623aea2d5c513043e00fc35d859d0b2e1ac46de44e98332132e214845183ae2272097c12f0851100638b82218da61b4417a421f8032144ca16412f825e070625892f8825f0e6c1ce80190a2628d409781d502e605b497c9515095e113c26888a30d5a0cd40e087aa825f00fc00c85410ed6144c0da8fbd020202c4a1692cd0be23eec25c80f901561aecad08716807f00fc10f812e841b35f40da403f8a260064106862b025e1c4437f839d00ee00fc750822085cb3cc47bd860f1c0d0886a9d8221096212bc2289298844310a4a168221095651d2110c5410972253424891b501f62b22106c62b025e01dc2a0851328a6) (ReplayFast.packedGroup 6 0x368c78b8d2317be393a2d5c1bb121d0f4635d8d1487831224374813500322e12193c1dd066a495a142c99f006e4db419383c107a212ec14280c5008a067c9c88b1487a34c841e0808f018a00641e8862b19e90f462f68cf4850b4c8406280450782023c01b936d064e1224241819f162a0a14315898c850b0afc97c8591050a27221e0c03701850c9e25684b1008a3a6460f842d084a07745df8627083506b69f686ef2b2504ce0d6871e810b182c19340738e6a1cf43a283d0808b51bc04f90f3010601cc0cd8045010a304c5218c06810b02140d580730e861d2c39d874718663732042c073078243cc0998c51013e02146148cb10e761d0c38d83af0b56482405d85c68b57494c2f68be519561bb42d545c798a21cec3a1871b14610f0687980830336027c022807315a209443e6881700f600dc1e08cc708ae11945dd8ca88b572b441d583af056e0d6c502419b845a0144566413382662b440fb83ad00a243cc98b80ee8267066c929822d00ea01cc01b809f0b8e478c8788083008a3a2c7e187c50f92030c93e8fdf10f2024409985aa8b8f16542cf92d2833716542cf822d25a609dc03a8073013e43c404180451d163f0c3e287c91fbe21e40cd85ab09ca04ca2d5c0750c2a2b442d5902719563034797808f0f822fa22d5cad1192a323c5ff8f2f00fa023c5f082b71fb5066ea70929f03560aaa099c09f008a020c7e187c910f201cc745861502664b2c1e04133a04e3dac9638c9b253e2fb2039c0730e861cec1d7805121e61aec0cd85a880e72b440fb92390b561aec24492390ade2b440fb8747006e092c0998073097a006493245ab8002092a099c037026600049b24591913e3cdc79986eb1e69163603d90cf1b460a7478a45518032529a29ac02d0f0d144e2b986232a9113d69b2939b097a3e34027804d03d2317a274d2231da1138e9c2856f0c82430a26ad0bb1475024e04987b289870c5c1ab44b795d61b7a227c5b1205e4b1a1c6c5fb0b960e3221dc5c326a61b0ca428d411ec110be8c988aa884f18cc66b438992320e2451543f1875e17642ef862507e21924072862d220241fca448c9d08ee084c0be88b50736437438a864513f50fce314856d0e922bc47af85a6876308c463b42978b0e090212dc56f25b108c6319887527c2197c3a9815717c508be2d490c501dd057e2b48021047e07ca050c58d0665017e11891ac800b001476a40098b0a04645e78499089e155436c948b082a1742002c15f1d26395403d822f01423cb42b280050f8a094497783f31e45001602f8f27052e39540508f2d0aca057c749822f00f63f7c3e8883d028a3c946579279081e3c8c75b802f0b62426412d8da9000a00248369313097e08e42a5849308761264794405f876236a472a815f1d26017c12884c280bf0ec46d4829702be3a4c72a822f00f61f143e68fdf0fa2205c44b81451d6e3c94047858521e23c8c9808427214e32641f08f2b198e3ca43eb805e884f0ec46d480a11e5a39543e4887921e23c8c03d815f1d2608bc61782970f8a1f440a28f2526021fec2b290270c2a16bc2ea881b081641fc1fa895309da092c18b92a11e550ec60508f2d1caa15940af8e93045e01ec0138ae723a50a5e72a80a11e5a15940af8e93045e01ec14b8da923a61f343e4879110f20ec4793905316210ec672a80a11e5a057c749822f052e36a48e987c50eee0adc75b82b500f630bc93c90a11fc2026c8a88f2527d6102c2bf804907b2124c1d88f230ff6115c5a084b88763057c7498e55045e474c3e287d121560c44617925d1a5e109c6db8f1c85bb159403d893904a10a5e0af8e93056e3adc04782b51caa0284796856500f643c479182510f9221e414b8d2f02024b6c15090a11e4e409c30a82dd11f50a5e8788f23052e0fac79242979caa057c74990f11e4609443e48879056e3adc0508f2d0aca01ec93c8f2705b6409a050c15f1d26028414b82b5056e437c75b429782be3a4c1d88d2f008218ac2b68e55052e3c8c12887c50fa200bc2b5822f00f605149898f250af231fca7d85a0876339540af8e93052e3c8c12887c50fa23f7c050822f00f604040188cf71d6e0adc0a288971e4a2f247934297a4d6028672a8da9004e057c749822f00f6028414b8f230ad6094475287cd1d6e1e4405483b100fa42849a78c82852f028403d857521e622ec8958dfd1e56115c23781871e5204343c740a19caa057c74980f11a5e4ffc79182510f9a205c117807b0ff6115c0768c2f01423ca46fd8b29237a3cac026804f2049028672a815f1d2603c469793ff1e4609443e687910ad608bc03d80a1249645bc3de8eb700fa3c9c2dd8315269e42848478296814339540af8e9301e234bc9ff8f2304a21f343c8822f00f61fec22b818101424e346fe846712163cac78f87152491057e0af8f230ae2132c69790f31bfa055c25b415f9daa057c6d484cb1a5e03c472a823d00f63f0c3e6879107620fac7e58f24876336a472a8b111e4d057e26a83b1185e138c792920309d23f9c12285911f6a52840af82cd111a17fc15086b3085e4d2c2d444e989c63c9402e858707ce480c1d88ed500f630bc78e901725123fc430885ff0542405c5a08d0689c70fac26144d59a5e132e1238050898743c479143b19e3e3b541d8824509850ec678f8ed507621ce478e44c38762)))) (q (q (ReplayFast.packedGroup 6 0x73c0ee811b0642428c18345198fce147c28c84bd16061d9c7a192c48fcf120462787050df22c0c29647c787be46f203ec56500f9024e0f08092891f00ec24743df808a0f7a3e0c563204d038e07480e28f6718ac4a347ab808a2ff2350c76b0d4103f61df80fc81d70154075478f8e8624f23c3ccf7031301d40c44783833e011462f474b83be44523a4d34301891ad62b786b48afb15f48524747833e235a379c56f20251bbe1168d3e8dd316d47e946e7a89a4d9a371c70712f11b7e02289f88db343d49ca46d1808a5052367ce770e3d180e2ac86028d5b1b5c28a839b101d1aae335942e8d431b549d0469da31e4baa34bc07505660624154427384de09cc75387ee8bcf03147d64545806e06aca46447b807611ec87443e99072252218dc317069902be057831a854b124451a418997b20fa40f58189054a18b21f4c00107d2179c2a281888bcf1a5c2f383e90bca22b234bc189115e179a346c49f01c9179e0c4907f27e6131615284c48b972d0483c4545875e172c2dd8317049615b467143e98312179c2f6825f07d10a8e1518eee87d3172443142a39dce39149f78ef28313406c5ec87e117b2437c000932907d2172c15186e71d0217942f385bb0b921a3439986d720ca09d400b8545164a3d84489888f0312082c2cb8a268d1b1c6c973876b284a34fc1058b4a8c1b24640c4c1891b5636c40c28e0487d30fa4262c5bb05190fa630683ad0e121bf438a90df0b9616ec2f28695000214e426283e88c1b437c306865580024d5a306c6550bca139486f85e70b761724346850f08fe1f843068b510be63de425680012b1a092c02589f7122626d47598a252b3a1bcc59043e9a6523a141f4460da8f61832346c6550bca16ec34b947b0d1a12e234bc5390caa1f845a885e70b76146425a84bd0002563417a824b088e454489e8d0e8cab16ec13880170e2a2ec46ea462d80024fea2f3d01b02de2f621b5c5bb0546302c1b545cb800215cc2dd901b0dee1c0c5ab82a526ae2bc498f851289b303747cc44c58002179486f85bb098a1cfc36a86d720ca172c13a80d915f61614a6144c5a1be4d5c2dd85e50d1a1d9c2e4852d25ce17cc58e841f147626d451e42c78b7618aca0182a50ada338c83f84c1058e10a40008afa898316ec315856d19c6544a1c6c75507190fe62da861287eb03748ed43d78a8a467a17ec7630eb22aaa07acfbf01e909661598259055905ee2078c98800b37641fc8cdf0152386c0028b7f05fa35d41f58e1d0b0a05ec710840f23ae170442885d082f705ec71483f919be02a470d83d705fa35d46fb84c100f60fac70e858526a63f0c3e488790ff6115c07d802316fe459437283f50a72374428f43f582f638a40548e1b07ea389a17ec3d701da0fe466f84c10152386c0bd8e290ac63a941f58de71c3a0bf42f344c1800a13021ebc3d71c4202a470d83f919be008c0bd8e29000a0fac70e85852542389c31683f5098308b411f85a90d8e381a1fac5af0ac607c43fd87c50f92206c43c916509a213b424c83f508160f8217ec17b1c520fe417e43d787f2337c0548e1b000a0fac97e8e1c82f70fe466f856d000a02a40bd87e11c362dfc1f58e1d18fe161412585a1248a1952104d0650ba105ee4a18df680ef17b4214842d00ee0312054c20901520fe40028b7f1bee10b4212907f041605ec1254209815215c41e5800f1bb243c46ba83c707f2337c0028b7f0b0e16846fb847f08de1b0425686b11c4e3894216842525d64ca46a383d7288231a4a448e212b020824260838509890f5e82c949685fb337c1048df6815315c41e3800516fe02a4714853f09622c6c9698f790e7a3d6c961816f0dae399c1c48e14815315c41e5800d078e02a470e858521fd02a66ec85650ae20f2c008800f001a43c46ba83c7000a2dfc45d84ab0a7e15042588e27163616a42d081ed045a161c8e9807d1bba1f1471087d1080e136420290ab08260c4471f407d8102474c7eb85af053a1ef427893d6800b0fe466f8df70d2e35d4078801d00f618ac71486151bb208f47f4940b0f8a1f343e487eb0f221fa417882b5228e3a941eb80a90a9a16b46f3807d04ea09c41ac890705fa001234bcdd90d2e43c470d469787f2337c6fb823d00f618ac7f4802103e21f2443c8e2900ea18545bf90271c420fac70e8585194249e49a98057183e49fc44682aa8d27107425e45e7a4f238821fcc3f924ba386a1fcc6930002014411682471bb237dc6ee82510f8a1f441fc8e1d028a0ad490443f980a237646fb82471bba09443e2881b0d2600045bf8053252a2f2498c8585273638842058d75010222941fc8e290b5a15b467985e68d270004349824700f11a4e31786271bee18ac714925d1c361a4c70e8ddd00a215fc024807b0c2a2dfc11682490b2a166c6ec8e071f860b743e28e210fa242ac36583131bce001457590b88d2718ac7148df70c2a43f45e48dd9048e388416e8ddc8cbf00c49b646498c563ea2322c40f257918b603d8df68c5316e4263908f2782005c2298b530aaa1c24316925e8c4715b49c585a116924b0a30ed39b250201340278dd08c1f07dc568927f00aa01646e8460d8d1a12ea143c1bb050d182e3358cbe8c071a4c7b8460196b2118460145ff80f647822fbcefb0e82393a2fad42d05bd177e2cf84bc8b972cc4a3645c79e1e) (ReplayFast.packedGroup 6 0x15fc6ff82350fa21b2c6f190ab062637e40d9855703c20acc953837515e218bc29f842c846305a46f58dcf04a21f14024857f1bfe08d43e886cb1bc608c415981e0846337ac6ff82351b9e09443e287d121560c4c6fc831100f608c4822882a846337ac6ff823504a21f143e890ab062637e4024857f0d96378c020818519aa05a470992a319321854302862f05ba2bac85c8e0c83c306cc0b481e11c2507660c28cd51bb637ac6ff82351b9e09443e287d1028a524496481d883c32134a9282dd1c1907666f5818519aa43f46ff81d903bf167451341d98b0a37ac4a18deb1b9e061466a81b302d2384c15582b322ee4aac0ec85c51c1a0b7430a920883b3157413a86db06fd05166ed82b520fe051498c8e0a830b06146e741d3a8963b120c2cdeb128605a413b8deb055608f40c280411f861f2443c81b302d2384c93c87fb1c1a115c3e091650c2a1b949508bcd1c22119400241b39bd606cc0b481d3280e33520e9c04103661a5c0b482ab03a638246e7802f1c2609dc11e8fc30f9a1f2440b887907d6382c2c292791c1a42348b284570dca2f349a98005259a4ba499c8e1083a706cc0dcc57121ea1a5a0b4cdeb02d215b43158001285210a483f920882d3335402081690c56188c0dc8e0907d6382c64c86b10d8210545a88c3e82d305a40dcd26b0aea37ac4a18deb0d2e0aa43159219058e48220b4c62b02d106ce4a18dea82d338246f581691c1a06cc0dc81d3085223ac90487d920fe54841099275048612bc5138dfe83a737ac0c481010cc906e66f5807b084a10b420580ed031204046f18d6b252e00a465141b382d238347048deb00f606cc212842d081606246f19297106a1f8c3e78897056e376c2b688ad045a3f0c6e741b399aa38240d9841f07d6382c2c2948b095e4b4a0d9cdeb0852482488086110b76130408741699c1205a466a81b903a606cc21441d38b72107c92892bd15f506e621281b3881e06120b4c1690337000421641698b7237ac0b4841f23d6250a0b4ce111bd601ec21488eb2412104411695130426373c0b491df1059063e020861c830b0fac70541699c12373c00292e90e81027e12f82cd0592084439f809f2a1e0e02085c1d505b1034e88691c6815f0e64ac340ad84be0dec0eb842e813f097c15440839df6158c78a407f84da0d541629088808b33fc2164041808a2b440fb8041248201fa020c3af008202b416b86df1286027c02283ab03a6076404185e324aa003c96b847f28a60e8a041c0410dbe250c02282b321e6027c022874307561cec23f8485010502b61d7804100ea082a04fd0fb0089020e85787170745010605680830082304c022928b24421a9400788a1101a027c1c283b6813f2e0458b80411826027c02283ab03a607641d7848b25ae0612056c08317e2010460986bd147d01065c4809f16b215a4015808317e22b440cd92b720122b843e287cb0fa220f443a804117de49846018633021a118c6698427086e1d4c11880af215501065c4809f16b2066c80487cb10ea1f1441e87eb0fa22b440418bf1256e2b84020856900562b1c0858635244602b4601846319a64b04a8e8bbd084e1d4c0b482310f76034c0a240ad95a2020c5f892b715c201045c4809f16b2066c80487c5008a15a401583ab075e11bc8a68b17170245a45ff929d0eea2f4204fd0f30089020e96780831826011419d90f316b21a7c5688b8919c215a480487c50f961fac43a84271806498467c8bee81071aec967407fa4ba092a022c1df008a250c03f8655075e0f0c159407f813e1ed2022c07f03be020c1d583af17e62f4494e8bff008a457c929826f181a2c5c2d68563015906160c2890e815b0a7c0cd8b890f7a0e549eb4045875e0eac94e8bff010609dc0c78045162e00a4040880f030202b43c887cd0106066c0f0418f97e60eac1c48957037101fe03f824d03be2b440e981d9075e063c2ff809f03660aa4487834f030901fe12681df010601140cd85ff05520dac5c48b171f8601fc3e6879122de0604407436b95a20ebc1a74185830a2d620efc1df075a0daa1e1c62b24110eb61d7818f013e19549d8436b83be063c04f8b5901062e245c0921d168629dc60984570c02499c60341e19f862e220efc1e1075e074c0ef83ad181a0dac5e88045162e020c5c4856b033600a45c081f10f9a1e4492581810c564c345f7838507560e7c1d1886110be1f8438883ee875b020c0f08b890ad6066c0228b1700522e040f887c910f21f3440b87c51036049c1d583af2122115c10c8bd1253a2ffc3de807d22ca02042d783fb0302301c37284bf0a3508662b5802903e21f3440b90910f9221e43c887c51fbe13e475241e180f6011432a8ad103ee078443187f10b3e066c022865501062b440fb92b504960eb410c8a2708ae0f0a431c0450caa0ebc9044861875630c23dac045031d00fe03a803e89f3408c84c89ff24962e6c27c8755219a1ed490d485f95a20c4c1d683af13da032451245298c822f3a0b9c1d702e614a23eac5390d761f52428c539090212d241cc5871d7920b6704882b9c22383c22c87fa8d3b02ec34e932e8f2b12043ca48298c5e189c68a47bb8f7622844f2480f87560e245f947f190c23fcc4754185830a2fca326c3ad0d36229a23acc3b08ea0f3400780110c991876080861c8fcf04043e3432183aa)) (q (ReplayFast.packedGroup 6 0x526a0b0d56f01a208c4303834b037e13940b0820f05b231c447190332a86075c0ee80410b2a166c3178e230d2a35044ac4161808206fc272833d0462181c068826f0ee20a7c2f1823528261c5ca2b8b0d02c10a7e19e8351053e0cf4137841d04620d2c315943d281e289c1c4928107462e4a14fc0d10b360d2c87a862b281d09be19e81bf09ca0d2c1c4823101a20d3c02086070ed2178ca0987170b362c3414f8424837f0d2c1c4833d01a208c413782d706820b6415b823101a2083c819824d271e200c3fc81bf1182249449a80670d9a470c9b841bfa71e200c3fc823101a2083c819824d18e2075caa181bf14560594898836722c22a8436493bb15210d0619e8a2705ae0d2c1c4861500f64e3c4038803100a226c3fc888106821d7c4f286a52a1629744918a6b0cae194c33f9225089e45821a0c23101a2181c67e823485af0cf451f42b781a208c419d8a27234e455c13182d684df0d2c1c4833d0c2a0344118807b056e09bc55282d9144e4c9a15bc34b07120344118837506820adc532437586960e2419e836ba5f24c921a7ca2723824e3c5b3880710161ea4433915b231229921a5c0d10462097c8198213041e181c89981d7220210943b8834b0b360ab473e93071f250d2e2ed85e10c0e097c899903303ae084c2ae8c1b0c8e39f219ec59f01a10c4e02086b285d70e6404f42dd8cd2198c1fa42d9841e238c303823505af166c34a42d581a208c41a5820f0d2222448ab82c72add027e06e809e858f03748d3820f0fbe0984865867b28850adea90842482d70104118956f01ba03440f3816b12864e045da806f231e52b430882430a5e052c34e94890a1612d20b5c94300820adc258823101a255bc0b581e701ba4e0405d806d231e493c20f84af15ca326434e416b81a2079c11880dd234e083c05389432aa205aa15bc041046255bc06e80d1056e006417e89432702458c030918f295a04f400c957125f2450a15bd56f1286010411880dd01a205bc9c0916300c2463ca56813d25f255c443f42a9a7360aa214fc0e923b509b610791a704c245020b5c24b01a102d611880b51a9a55ba05ac0d10462181c05a816b286a3a5c1088ff282d708c40b780d10b3e092c87d820f144e19d42bd8f490d2650f205ac23102de034405a859f049643ec1078a27046203441258211045a01ec33a857b1e8239947a487fb1786185a05ac0d10b3e08c40b78d4d01a202d40f484ab083a09b4a7690e503ae55c47f98c7103ee05aa136c231016a12ac20e851103d2181c6a680d121e202f4077824303ee083c8c1838502d7452c033826c816b08c414f816b008208c406890f101de181c05e824302da084405a82c30542166c25d91db05aa41a422483a70e8d0a7e118816f1a9a034414f824b0c56166c0fb820f055a289c161825f2ae2476c8a584431926487c7d3429f846205ac020823104c203bc16180d10c0e18ac2cd82b3007a476c25d85f1033a18bc2fa426f856e2a92136d517150a2a643448a68848755748d8416ba2021092068c16b01a21a7c2d4416b80ea09b2068c231053e09bc47586070eda16642c982d71192090c3488af7058e1e7ca42897712ea25f429380d102d6019c16c84af12f6050c6b0910a85b30a7c13788eb0462090c16384248487090c16b875904de0a7c47585930b3208c43038e6b2a460934131825f23ee25d4a42838b12fa44c43fc880301f20ee216bc243053e09bc47585930b3208c43038e6b05d21d6416b952311da0934131825f067a47dc4779485071623dc89887f914250b5e14f86c704de0ba4475829f0462181c2cc85930eda2bdca428243239a0b1c85382c90472010447888f507a623dc3b682310c0e23cca0c84ed086232647bb42c9895a0d7a163c0410b32164c3b6860715ee5214348910129a61b1c21d424384de090c47f82e9130909be16b853900ea3b3412182c7000208c406e938104de0bf416442d780ea3b3412182c7000208c406e938104de0bf416b82c985920b6482642d780820b5c000823101ba01d47669381053e07ac25790f10bfa1aec2588f571d7219b216bc24300ea0b1c000823101ba3b349c0826f05fa547c16482d70a660b66435880d072a54541dc42d7859209bc27b82c684df09bc48442c9a0ce25fa163caab05d62612121c95f058e01d412142c7853e08c473588eb0c0e16642c9824f23ee482c1319522853f260c4eb829e856f24cc53a868715590a7e17488fc84df0bac498426d92be0ba4473424385d628f211cc4b1084908d6020876929c508c61188075276108c64f882db1479082e00882ff167907869c9820a83b742cc44785aa83b31b5c1aa41b38082475c2078185084a17046bb849f0a7e076a0c2c40f047105a694e9552828b32cca8e40498092382487880491c1235ac0a2925d19a905166e781691c260514a058dea828b373c0a2823d1bd505160248e090ae2051445d8e10828b012470487c910f21f3442c81691c26373c14e81b300fa383487d8457028a18542168531030a001437588b909f632cc6f14185809249c470441458f9221e40b48e13009238247b59271000901260c28cd50996061466a86371bd6376c0c28cd5036637fc11a8dcf04a21f143e8814503b2382c8558311062637e402482310aaa077c54f830a809301040b48deb1b9e09443e28e0b0092) (q (ReplayFast.packedGroup 6 0x1040b945cb8082172a18dc04106350c86020832084e7010413945198082146233dc0411051151602085448877010421d4073808201ca314c0410c510f4602083d08273010409c460b8082182a27ac04109e9130e02084c28413010410445138082144a311c0410c45002602080088cdb0104aab466980821fba332c0410d51069e02081a687e701041f9465b8082196a038c04100e1195e02087648cab01043fe431780820c5a14ac0410529194e0208cf28c8f0104398458980821622180c041060112de02084b68c4301045d2461d8082213a300c0412b1917fe02086f08beb01046a045e1808236f2055c04101550db6020836c8bb7010481a45d7808239ca2e8c04114a1170602091548b7b0104a4645ab808231ba2bfc0410f7d15ee0209210832f01040cb454f80821b9a299c04119d10cc602083308a5f0104a0c452d808232fa295c04128ad146e02086e28a2301046e8450b80822862282c041187d13e602086b489ef01049b344ed808238f2260c0412365122e0208f6c88c70104a20411b8082046a0cec041033911160208444889f01047ab444980822232221c0410b7910c6020878a885f0104a5443fb8082399a1e9c04129590f0e0208fc6877301046bb43b780823d0a1d7c0411d810b7e02082de875b0104a1143ab80821ae21d3c04115c90e5e02092cc84ff010413f439580821a621c1c04118ad0dfe0208c7a83c701040f1437b80822e7a1bbc04117310dd60208b8c86df01044a8436780822dba1b0c04116a50d760208b46869f01044c5430f80820c3a1a5c04116490d1e0208b1a8683010458a433d80822c3a18cc04116190bf60208b0685e7010458042ed80822bc2175c04115d50b760208ac885b3010445e42d7808222c216ac041114d0b1e02086c2856f01043a7429f80821742137c0410a9d094e020852c83cb01040f2424380823d7211ac04106ed08c635d847104a5089e02087690daa2bc201fc6c7007d085e1ae8abd118a2aec27b8ab88397505c2fb4175808241f4587416b8ff6372a0b2d43f1f3105860208247153e0c3459282270bf9056e1b787b1121d05062a9856d1a6a42ca068c041168102d639e868480db01ec036899e813f037410b406f801e005c121406d813e05bc020823100de034405a820f18e207744718607239a548403685950b3625642ae8aeb0ee2175a05ac06f016a1dc4118809f0e664f1c3a8806d144e55c49878a3a816b0104068823100de181c04f8141016a2214030806d144e01d42ca859b048e367c92e91bd273641fc47190331fe610942ae825f03ae0774ab8882929da2c3c59786171ecd05060368350822b534c212406f80da08c4068809f02d655bc02080dd270201bc8c787e106a252b49e48fba80db027c0688231022a0cec036833d02b603740a09163003255c417e83b882b70cf4ab74115813e03442cf816a80db010404f80d10462045419e816b2ade03740f3938101760504036806f167614e4a93411581a2167c04f84b101a208c40b58141022a2a8c17788f8822b045440588670ead02b61cb80ac822b0454520414181ba4e046438bb4822b05bc04fc115013e0b5450d409f822a027c0b0807502820bf41188175046a09bc0b2815b14d629a48f78a630d9a531c29286811016200c0e592290ff218820adc16100ea050404f82fd01a208c4107815b0ff2200c1dc833b11220b1a0adc161046203441079315049a08d403a8141013e04540ba815b04df0bf40688231126224d44918933125654841a3938f0a4a1a0449391fd100508d60b080d1046208d4107931504be28aa11ac115143505d608a816101a208c40ba8a2b04be4c541078a1a82eb09bc0ba8115013e058403a814105fa034411882350772248c401820f1b1a1fe41769314846b09bc0ba8115013e08d40b0426f8282290211ac16501a208c498d880b1006219c3db87f90e4a45841269315041e29a45309047095629920bac0d104620cecab98a26822b027c0b0807502820bf411880d1067e0ee440388030fee1fe40ba8115049a2464515815ba2c2290208ac23101a2058419f807502820bf404f83b9100e1fdc0ba93cd02c2050404f8231262a034410880b9016644e408a8231067e01d417e83b9100e1fdc98a81f7241a0374081804103ca17c451b4115867e058403a814105fa027c1dc88070fee08c498a81f7241a03440ba815b022a0e8c024891929be54320bac25f226a4c5439f81f704220c641798383267e05d489c92ea813f05840688231070a027c1c4415b867e058403a814105fa08c41dc88071006226c3fc815b262a093412f950912662ab48b08a7482b707dc5148a3e828308d4188823101a20584175838900ea246451e8763135a05041dc88070f521fdc13781f71452483451f8a37095a54340ad426f862226b403a8a3d0ec60ee440187f9100e226c11880d105d628ac98a90cb049a062439b873f226228e41379509147d09be068823105ba50bc9df84e52a1a14aa11ac23101a20584175838900ea286c10782d5262a432ca7492f9049a06243a28235126224cc49293971016200c43387f91d0e44c4497892d11b61a8428294b31a5508d60b0823101a2286c10793150312093416a92f921960bac1c48075147a28fc515939702ca202c40188670ff23a1c1b08a3b05e62654a7f41bf8f5a) (ReplayFast.packedGroup 6 0x11b424c8ab6853b07ec292852100d251a454a846b15a62dc41f5947e840b063c64c853900ee1c942918b7b15fa0fac6428417082a16149a985110a32303c236807b194a528c42387cf11122eca0ffc53900ee1c945b48c7d190a11ac0d1806918f107ee011802d15a5009e0128b2b004e2c140128077168a00b4392846b00d22ccc29c81a328d22ce20d1c5230a4211b42638ab880d3519c417908c804f009403b8b451616068c59c853900d22ccc2d79467103621dc013406988f2131c6328068834700bc0128077168a51a43924069804a2c9c23c85230a42131c1f6901103f64f0458981ff163e0cf41ad853b14f1009e0128077168a1c9483d8cb9164d00963928025004e00a4a3484090346009c39280250ac20fdc2908069040a18a45b6847914bd08160148561078a205442b8ac510321f3c1fb8c9120520a72034c725004a068c01380290ac20f1440c87cf040a205442b8ac500d20a763148bac80d300a42b083c5102a215c56283f70a420a7464840278c4a54cc3128027034600943928069191a51c442388410f9e21545628c91091a2db41028ba280d3189401381a3004a1c942928521195e11d423d90fb00d22a5421283ff21f613eca38884710821f3c42a8ac508fe121c5d6820516e913ee2568c7d07c62f142b8858728f652142d0847f07fb2dac26f4069895601dc35081a3004a1c94293852514fa149420e841f11ea1cbc0e487270a4a2a6c5438a970dd6140c0348c9f175a0ff48e9447b95264a3c25590fa88eb208c40f87cf103a215ca388ac508ea327c102848d16e1009e0d18725004a009c312429d88da297a013c527114a20cc42b8ac5103a51c4290829d193e009c5d6429d8a7211fc54540278a4e229441a87cf0f26009c14e820524e62dd40c0847a881301b460243e38a4e149464441a3834615d411ec5390477148451d41a388ae1c94232845b08d2068c63390f316e1068e01287250dd61584293823b047a43cc5b48b4f195e068a11ec0770a4a148462e8b650932151c54a86a1153508ee87d8b65172e1bac013829d17f248ec577940b1042149c2928043047a0f642a4869283472db414e87d2804b01dc0d18c73004a115c87d40818102149c29183e2804b01dc0d18c7321e615c45bd88bb004a32b40c3823a87c7517c27d423b80ee43cc5bd87252a6632945bc947083471c942b380770346321411d8ca50932078c64b83f708ae11949378cac83c7126420783e3156610242a081e2847701dc0d18c850e4a159c22f83f728e2325c40e817b102a312c65641a38e4a01dc1f58afd0c6e311c0d18ca508be51c442387cf181e01ec11d8bb2834701dc1f58afd00021c942b38645195a14e423686c308d62dec9c691bd006631d40d182d68d87148c29083f71572131c64b464580ee1c9429185211896119440a885709fa06040c3938d16f511d65d18bad08ea2ea2314c5230a42131c29c8a9c81132f740448c628c4b01b45fc457580da30222a8c6251ec901de03b843c89f7148c2909462898b01b458c443d8c560a7e2b6828d1eb63d942db829e87ef0fdc417919c84f316dc06881ec80ef01b403b423b8ad208ec65341858932061203bc0770e4a2c645c58569004e09dc13c8c09126e2fe460b87c50f9a206c40b83f7078a300422b845f0c52301213cd3ef17f215d4895904908ae2d6c87b888880ef1c942628077054e01b45e98b8b17ea09e40808ae3004221a43e2881b011230043228bfb24d60fac5fc427980ee01b45c582a7098a2f4c13b862b24d610b45fc8c170ada1f1440d808918024a14a7a925e80ef18ac82b80770c5617b4935827917f201ec2a8843d057a35445b2427980ee03ec08187250c5617b4293852104f2300403d843d0e761b0a21ec5270a4a10f420f84ab139910f629185250a42276c21e89de84f301dc39284c50c5617b437285210e861d1c212910104f2115c5e980891066207442b947109f630142368c088e8f149c292841f095629f23a1c0fb0206149c39d9479083e29ea39dc35d08d6250c5ad44fb8a46148427d45518a4614842a8469588ca11ac5ba40778c5601da04cc22d0e810256a52840f012a026434a84248e6322947ea87c08e4b01b460a40e7a37a013c74480e729911bc6033915322920562373c0f9010e4f2a2e1c5c301a11b8e69c8a3c8b93142408a430380024fec1d541ef845a0624000807504ee15b493580b301721f84125858717d650cc34f83031fe2172435d80d120064eac31886e5267a07bc7a4430380ea161ca1987e10606400c06845c980ea161ca198beb054e18ac2b685c90d76034436085f327561b3c75984e50a724c2451d4653814e481489c43158c5600042b685b924be10a421684110ed64bcc32983150daa0bb21c5ca2d0716292a36fc06d0db753e451a46cd92760f2217ec6cd07c20bf40b8908282d31f640b446cd83c60f8a365c1e3214d1b0e4e5841f13a91ace35993e48d730c5c12546b58be249ba359d50d12511aa651f8a29143d0d761ae8033006e041a352c07500020c5c2d4469d8ed214aa34cce2b1c9a35e47258e410efa339234ac54107711a4e2b2912503e11a26aaf867f1be2116c00246879a32390c77280210ad2334c0f98edf0f96411443a936a8d0b23a4524919b143d1a0633491c48cff557c22e84691e2505ce328871e8083))))) (q (q (q (ReplayFast.packedGroup 6 0x65e320853f0ade2e3c35d88db0daa560c1a3849b16d505ee2309460825b068c0ff812d046a07ec29081ff025a065c8918a7303462a2c09380250ca21ca40e18727154e05ec0cb806d03f614842938a8103fe04b409381c7039244a439f820529861bc447c4205804a14a4102419783f614842938a81004a081432081a3215207fc09684c904aa147c1588197053a12942b985b32186106a158c419056e421a14ec025040a19040d190a903f6149c2908a8103fe095428f81af154e13940968197094a05443ec841b1f4a28343029493154629cc1c68e7b0562270a12ac1ff034604b411acea102690816093812d03f607fc29081a3151608f489e852114e60094328872903861c9c5b084dd154e05ee0bd892e83ff148c2908a9d03f70094244812d024e00942938525031a07fc20f81fb14f907fe093818d00da071c0e486f10a4a23d4096802503f704d475084af0ce9063603685270a46071c0e48a7f083e1bc447b412d834604b40c6806d083e049c01281c7039214940fd80190cea12bc37888f483f7068c09a418d834604d401281a3025a006433c9358828f006409a412d8a4e1484540947d028e009429185210822103c096818d21b621bc536418da8fa049c01286510e5a071c393852114ca21bc80b84d3056e0cec3518aa4825b1044012812d21b6134c09380250ca21c9c290818c825b103ca3e8127004a19443938521251e04b4254868f21d62a92096c12d034600940ea813b171d06ce29385230a4a148455f841d156104b629c8c99082204b409380250ca2148c3938521153a2994266818da1d60adc552417b871e0632096c025185604b4a40817b10dd04b60128c2b081e04b20d1c4890049051e01287d5004a309c7d2814708fa068c00791988347436c32181171f4a42a434d81a308220d9c29f86b71a01068e21284052932110a0a3c5270a4648545498a7f081e21ba096c86f10a102060408b7a8223148c2908c9116da350c6464081995a020464b410f804a49c4312409188ba518203bc63b022252aa02fc5b90a26043a013c5b7056d009601284c521e2009403b8725004e06cc02f809108ae04b45958c7318da11a422d8b6518ce2e5c0a387c5207a4cac62641478eee206c0a3946718c5051e08c803726da53840c2872118ba0f8c5e0412d8122115c02f8027004a01dc392846508be1a546568b3f193e2eb409687c510360faca33829c825b40f49958c528123009c048805f00461c940d183eb107a04b4a3880770e4a07ec0a3806d181d07ee03b8cad193e01a40c28c908347024402f80230e4a159c40883c4825b01dc3928c81028e3212048c1b3004e009403b87250a4614845958c7318da1baca2e8c6301221f1442984ff030253840628b6504ee068a048c02516561c9403b8c73004e31b4a2e8c630dd606cc2918521025a13fc0c094e1018a2d94048827703f62252096c72500ee31cc0138c6d28ba318c0128b2b00be06cc42d88590f9e224c04894e103560d6a048c725107a51c4633877700ee31cc0138c6d28ba318c02f8b650122061462e40918a4e149402183d90a9625ca02fc1b3004e009403b87250a46148402f8b2b18e631b457786eb01225174631865f21c609dc0c0812d09fe2d9442d81fb8f9e068a096c5230a4206040c9819f09fe0b5c429881b107a0224a388aed18cd024602f8aef004e31b40128b2b03661c94234845b16ca0244633405f8366009c39281fb00be119422f869515f2327c048d1bd271a013c026878280bf07ec0d9802700ee1c9402f8cad15f207fc5ba8bad005e01a4648809129c206ac0c9819f0e3e314c16c86ed025a292a0ffc077004e32b40d98725005a01a464880910cbe49dc13b8c8109962f1c1f188230f9e22245d6405f83f601dc39281ff005a051c57e80770e4a00b40a384cb179600c42b38637188e081464283e310461f3c02f8bb2840b06cc8b641ff836607ec0ff80770e4a2ecc5a78ad9158a46f4959885300a62e0c3bb83e3173907fe03b8725005e051c5bd87e715f907ee3928027004a2cfc23281ff005e2c2a0d9c1b3040a00940008ace836707ec013802500ee06cc5958c7318da2d9401b823504aa45e4633435ba8e62e5a12ac7250dd6148c29094711082215427f81810da108d601381fb036600945958b6501f6040c22b835c8367009439282350366119422f8695167e327c01b91788367008c39281ff00d2040c07d8147192206cc1f58c80828f159c0a3423580ee2dec03b8025168a303c03d8725195a119401b80fb02060184291852504aa32947e0847303264e0411a89d3088e274212ac72500ee32b423280230ace0954a3841fb83f6055c0fd802706b630d41fbc6c70d490d6e00f8725024e1a542b3806100ee148c1e28811107a0faca51835b190a32946238499062e3b2a1adc7250ace0f1440a885700d22b1464f829d9922078c64041fb824e009c39281fb0d2a00b40ff8205820201b457141ff8e4a159c0128077168a2cfc0a3c147158907ee0128b2b02022bba044c091011e0222013c0270c49068e4448b96804f009ca378027031e08140bd81a315a60fac5b441a383f614e403b872508d6068c0ff83eb15fa51a457a41ff82f601dc3928c8528d207fa102c027031e07ec29c8725040a0a745798b6d07d611ac63c835b28d232321adc5250a42) (ReplayFast.packedGroup 6 0x30c0d885151b12108c87d8ad7104d04ae061870b0dfe0bb49ed80c30dfe17641f94111873619a41618c59033a1c5a049c73d2772024c16740c382de267c0618111279603e43b392ff02de0a32088c111018601ec03f8019025604b41e793fd12c623a41828a46825b04ac27286af1d0238ec088807b018604b41ab8ed70532426c86f86d7008e172c167412d8d5e3a040b7807f05f2030c3b3862b21aa0dbc985852c8257044403d80c3025614547708eef06ae0a04356909a825705bc03f82f9018600641e7812b025a50749f4412d8a1a114c315953a82570f3ca35411180f600644b881ba8187030c088411782de267a061c1170e3e1434272958b057e05bc03f801920420be40618039025604cc210812d0e320f74a96412d8e6604b2099d58b0ece04b61b089a311a252dc4a2412b818600e417c82012b1633d4095876703b202fa095ccf50e3e13940e9807b16960d149f490430b46114a08bc20102de04444cf8cf51986569416a8206822305bc859899e821f01fc0fe4101a836145ca0b407f80fe045c244807f022e199c335812b0222043c07d80b1016e079c5b184ed02020d441ab812d03ca11240b691811a0608549cc412d80fe045c335811100ea0ebca5c4101821e01fc08b81110cde19ac080807500321bbc09693cb02661ffca5c413380fe045c33593cb00ea19bc087810101761bbc07d812b089238cc4a2412d820201d4a1241178256044408780fb016202dc38f8449022e04047dd831a822f043c07d812b02221c7c22481990736343486080b1016e040405d81e700ea006408b85590ab6155468985e11f76446c51386ef0156157c30d41178256044438f839b021e0224860807f08ae03ec05880b70176079c00c86e5030213b459e812d01f2045c7728ed11c8637a42b4802b077904b608780b10256044486080b701f6079c38f839b09da2cf422481991a1a040405d8019015617c41668537097504ae08780bb087901fe088810f01f602ec0f3807500320d7403f83cf025610c457f8cce8257250ca3a411780f61c7c1c2807504d64f64ad0942e80ff043c05d811103ce306407d80b1003212f43b381170332460403f8496822f043c05b80b10032565c1cb4111821e145405b80b101f61ad4288410f8002489c00c94cc81232c0c1db4089835604ca040c41703c901de9748f58804b01b477b40078ade0c642ae4003847a000c012856f0b0a1aec2d080750c56001c040862f0c4e0c642ae8077210a52146509015001a1d2203bc003004a15bc2c286bb0b422ddc313862f0a4614840d9849f28ee196a001c003173a000c01286bb00ee496c64040778006009435d856f00ee31f4320950280ef000c00390f118ba009435d856f198e204441e817b00ee2da4611848923a90206012847100d3126425c405f8ade5082013c0272006017a013d2c3004d017e28986f7056d009e801856f2866009c2ae40438ade15447ad8445056e50ca001c003004a11c44db40038812001c001803925160092001c003004a017c5b284890085017e02f800328c220fc3bc83e3178200942b786bb207250dc57781571869017e00184570086017c22e823d18d9010e001800700d201dc41f88410ef220c41f180891782010c0488aee8087001ca378037004a149c292804307b215e45bb856f0d762e3c2d084bd09721ecc03a85410be21512034c127183a045c00392bf00bf001c0128cdd16c9000e001845908c20fac034800700be001c0809365021d01a60038ad328de2be202fc18f16e9000e001881110321ddc41e87cf28c20202001c0250a4614940349461086a10cc00181090c620fac02f8e6915a5017e087805f211a2dea087c37d004901a6423883f0f9e1de4034808187c6001c01280810d7640e40008b55091213d2048c101256502061f183eb15ba00942b786bb00be431457e8ad9045a00bc9ea4069907e1de41f183eb108e1f3c012806915ba15bc35d805f218a2bf41168563235a2b62034c02d107e1de41f184cb00be42345e5405f831a0092003c23b0a72020403484c5021e009429185210222001c095818709fa214c42b883d102a0244848812d0d76017a096c069190a078c652412b847614fc034812d004a2da4207856f0d761614a4585a10b4e12ac24f81298c4e196a003c4c5021e01a40968025000e1aec02f8b7b212204a44084007898a043c01485270a461494290818709fa214c42d88570eee1e9440a919d0a860f64003812a82230204034810f098a04440c28c81032e1ddc18a8811212232b20c2c23b0a7e01a4012840f00a63ff41ea9031046e0e5418c84ab155e1b54338411195f22eb40968b75021e15ac0c28111188608fc8d64185825a2dd40408069021e1f1441e83eb28c232040c28c9e8223009435f810f0ade50dc6048251178d0206087811108ce118464f80810049065e01283eb07c62be481c8bc682531ddc1f583e315a640e45aa4111804a04b40878b7508b22dc4040c64108ae52d2034c23d025a131408780250a4614840348c9116da061c233811109fa215c40a9091192e1aec3158513046101a611e812d098a043c0148025025201a4040818d8d7618ac2898a16825308f4096810f08ae04a45ba845916e208f411d8025032e0632094c457047a08ec08780250a46119c2308c9f171e065c00c81291259)) (q (ReplayFast.packedGroup 6 0x240c7258e350686550c97289071c81065e92e82470c5608b430a827700f6065c0b68fad0846209c972808b1b12403c23588110e82206c6bc8e4b1ca222942d7840b01e632642c6419784ee01d46c9418da4ba0924036862b00ea063413b8fed23e63faa0c6cde91c863b6490e808b1dc904a631384890157167c06d408d8b3e166ca1b824700ea065c0c68037050a12f425c86270a8204a404682f925ea4364055418d80da167c0c684bd083a480c3b8859b286e12e487982470b2a3b6c3138a270d360d7ca428252831b065c879859f0b3650dc123862b0912120c0368457045a18540d1818d1d16042c413858d1b123f241e288190f9e057c728923501e63f2c2d78e4a831b115c116818c83473fac1c84197a1e6167c2cd9437045a09dc0d181b1097a115c0cb41b1834643cc2cf859b286e091c20e9203035701b476d41a38b3e4be20cec075274905ee91a93cf1a76349c5a186eb1df24aec68e4129806e08540a890170682467a085c07b1d55022e045810b0c5604a4244848100ea364c03681da8217042c045c277011608b409484570c6e2ee403683910d764be2085c6370252022c31586bb00ea05ec0d190390b2a12ac20e92f30cf6122423884810d7615bc049866706ea0e7c774810b080606720d1c6bb207218dc56d86bb00ea05ec51381a282f700c4979934d10ba05ea0d1c08b0c5608b409484570c6e2ee40cccfeb032f01b41c8408b977218dc2b786bb011504a635d81b700e752742b780730ee21aec094414f8b3e19d2087ced31df23a3c3f68ef481b71a7433a40978d764fdc0f68e03034d020e2b3910e80bf15bc3218083039a073c0e881eb00be1b5c832830d0022005c1e986bf0881017e04b807f01b6020c0f580750c861d9c02f835081b71e5438e40978106073c0e6807f0e1e1bdc0c48381184e053a041c07f00ea190c08780830e061bdc0c480970af60c84191956b0bb6036c1c08c2703121c3c0a7c3970d2e250c14340db863e062403a81d7023e13b406d92eb26a244e42f5412f829e109206dc2e100a1020e03f80830f2a1e9a041c08328b6190c27686d700ea12dc905876b00bf19dc02f93688107190c087807f00ea036c097819722720aac35f835103da020a0cbc12f00fe1a5a097c99f0c86043c03f827719ea04bc0ee80fb27f20d3a097c30128b5043e26c80dd2329025e69680df096d020e00b82ff04e901fe04b8075025e190c8db807f072e0cb49fb80c280ff49c4036809700fe3fdc0768643236e1c4c38886e51f22043c0cb813b02022cc40cc81a3010624620d1cb311b4a36746c78563211a16c440988791f5a1752041c18701063ac48bf8f1483333e446fa8ddf1aca37b42b1917e832f1c440cb902a821f190c8db87132222043c23893a2821f1c4408781978732065a087c713012e01fc7fb8643236e44440d4866b025e067419186430cde030c186801705a21c4404b807f055a0e7a04bc12f0e261c1c38886fb0c8601c404b810f03320e64613902b061a52cc00b81a30646191c231806d035219bc16882ac8353040435941a38e2206641cc8713296640ac613810f012e01c437d82ad166201b4080819d0d561aca0cec06d25f20d920ccc711012e01c40cb839e825f190c926839925c646dc388812f072e065e9fc899e825f49341cc899f0e22025c92683691f59043e321810f061a0044945410f8c8604bc00883990aee01c40878cd122b904be1cc836906b2025c03886e512863eb40978cd1091e35446fa8d651b96377c2d890950fb634c2097c6430aee043e2428676812f01c404b83990189025e321807126f10226195858f04520054187407180e2043c28d816f128601c4087908b00a202240b7807f025e4f2c7198096825f1aec038412d8d1e0b1a087c07f003210b431580938126043a001c0030f11030e38386fb04a5024e03880c30cd6199c337812d003205bc3d98595070a0dd433e809300f652ec5619438812701fc03880c30cd605bc00c80932976236415c89e28127024c3b480710b2a001c061866b003204bc0ce8350825f065c03880c30cd6024c333866f0b2a0dd43b48007025a04bc3d9816f0032092c0d18feb1fda06640d28fab1cde07920d1c0190345065e03880c30cd6024c2ca8769000e115c00c822d0c6e49740cb81a3944e067632684ba832f390c3a08ed8831b52ec1c840c3818608320c2cdf508ce3c52096c09300e21c1437c8515025905ee16b939a82db05b41478e4682db00bc0158dec825b0adc295407182de01c2088c9a71312234432c89a880e304b428a807100fe0064088850d147a28e451a899f147627c4473876122e24142038c0710b3e04b428a820c82674be47f583ee82230444096c071021e022481b412b8ece100208bd101280904460b7811100e201fc00c909d084a0fc4a098db2822301fc00c8825076e06a4380870d073a143400c8425220241fca699489094e0442074c0e90851030e2cf810e812701fc00c804480e301c4044c62b021d01c60b780710112030c09581a1035e343408b8fad069a0d5c90587670d020c94049412b81860d5c38f807f017e093c84e40c382de267c03880892a2a3faa038c0710ed21d9c2d4407182de030c08b8739025604b438b810f0da60e6c03f824f026601c48788d1301de31ac6844133a7963faa096c12b022e) (q (ReplayFast.packedGroup 6 0x3c4a012c0a9004a01b478b40258c2a08b40108fc30f9221e4002859f0ff651242e940058c5602a4002806d1e29001611680211f861f3440b802f01060012005c4730232002c25e4005804a18ac01080a90b36167c2ca822d1e3200148be87fb08ae116425e8f830ee203c2012c22d004202a4001862b1d461fea010c0a9000601042cd8595045a1854010808d0126049c0368efb1c8e34746ce80cd297a01f42d685b1004a1574756863d0c7e19041fe8b3082ab1b9433d4127800618ac0aa409380da024a005c7710015043e0548cef00fe1eca086c9b308e201c4983800a8127023401081270152000c020859b0b3e18ac11686151df6391c77e8d1d02da15940f887c5107a0334086809302ae3b62086c0030042049c0b6862b1dfa391c04680a9045a01d430a86e500e21ecc0b394470b623ab2049cefb024e26cc0498cef02023be476989dd10e103367238565024e05b40f887cb10ea3bfc37589730a9a059a049ce47024e26cc67781012a81023601080a90006166c2cf862b045a01d413b807b104e0a4c06282f91c8e3bf4049829b1dce391c2b28181024e02344d98ad502023c84066408d9df63bfc3758a408043000c3158075011a008413b807b104e0a4c6f6803725e90236001806d1c8d00860548003008218ac087841d021a023407783c1004205560368efc81e3046400540219d1608b430a80210c7207c43e287c91fbe21e40788fe11ed103c630a815500da03c20aacefb06e636e2010c22d00ea1854aba806d1a3a06b4010928302ce4a4477b410d80060432087c10f00da02a400180410b3e18ac1168efb1bda3bf468e808d0aca008407784bb097a07c41e0849308ae11cc3e287cb1dfe3be441e8875177a520c76993a71dcd043e0548003008218ac116861500da3bec6f68efd1b3a02348e980ef0f920f0443c80f19ed63bfa054c0030152120c08780f1021b01b46f640f1845a18ac02080030152115c236848101e2043c29c807502aa09dc03d88271c5e3bf477f8d1d021a40f4773415581e200ac29c822d0c56000c054845708da12040878e8b03e201b4086c7cd0f461f1441e802b1dfe043477c410f81e202a42408457000618ac1168e8b25c10436319951d19a6402c25f887281e314e4315800301521204236848308ae167c036816d1c8e39446e58e531c9a4234408883d237231da066cbab0a6a391a05ec0bd007902a629c85de80c700ac031400b8a9e13dc1b08e230936135a001d0f30082166c3158595045a01d47e690f121f654cc64992711f16115c81b80030016019c06680a900da23fc78986eb1e2102a603a80f1021a4214054956d021e39fc0318e1e81e30ab47d688d4815302a46c4818701e201b478c410d80ea3f84598841d290a0632078c06d1ffe394a066c22d0c5601048798fcd21e254cc93890fb08ae000c00580670c4e18bc64990371f16166c2ca8615019a04340788dc6821b04340aa8d86819b35bc6c180cd1b8503c6315903721e203c40aac075021f1bac47f410d80c6108c086400b9f16002c6648cc519963f9465d400b801601b4690410d8ad207c43e588750c2a35cc3758167141616b40878d6681e301b46d340cda0121f2c43a8da11b821bac4b9854d00f6059a031d0090f9a1e8c3e2883d19a6528c278900a800743ec22b90f121e601047c59271192654cc7e6862b045a163451981971abe336c0cc80f10ad24024086863319a62eac91b87c502ae018c0aa8753107a4a3421b8163019a3d8c44d8002832f43ec0cb84ab0c561074a998c9324e23f348788041146601d481b90f30b3e068a0d8d0090f9621d43e687a30f8a20f42b4810d0c66334c21b900b10da109a0d1c06d11fa23fc47888f51be61d4c0ab82ba832f54cc64992711f9a43ec22b90f1008228cc315858d00ea43cc2cf822d034623e40cb88d48347357c66d819920121f1441e80f1021a18cc8dc843681e33c3c0788dbe833336140788e4e832f43c4159838506d5063e175931c831b42d480a88c1266623e20b5c9870c9d04fe01991bd0cda04c2073ced91c863b942fc8de88143013422440418082497404582490b3e18ac1168075014212ec25c853908ae364c09992b90331028612382490b3e4b24513804100ea364c124862b106d010612382490b3e08b4315808b24ba0104156813f09760acc03a92f30c4e18bc2cd8595084a41fc72b93eb04a6127c07380a0827f14e403681328083189c317925d0116167c03a8031031e4e6c02783df027e12ec25c8541092216f402082d6827f01d49cd83df048e09242cf92c9144e0632087c2eb0ab9028692e862b045a185403680a1021e04fc6ce8efd1c8e1f7404585af0b6250748218ef707da3ab209fc06d08d604fc0458e52827f18ac036816b08d649740b68197045a18542b591ad0f9221e489b813f01163ad20b5c08b27cd04fe22b806d045a18542e787c10dca053c78693d11661043e050806d032e4974315822d0c2a37b46fa8dcb1aca1f7404582190b5e50748218ddf07da37ba050d25d00da05b40c68197045a02840b58dec814301b492e8247049218ac11680750c2a04fc6ce8efd1c8e474c04587dd0f9a240c89b85cf20aa15342d685af1d5a1bac5c38ef725ca551c979934f130e0fb408780a12a2d04fe036925d048e18ac11686150ff63944045813f2a0e) (ReplayFast.packedGroup 6 0x49c46d390fb045a43cc237847f1aca36840318da2831303440a7416982d210a20c2cec9115105ae31084ec82cf059c87d406380c635e20b3c5710b0a3f340a7800d095a2efa0b1d35102ab05240c8414f8b4e000c2d0414580da0e2477741439bca0342097d4d5240904a62b78fcf045d049e51f896512c21ebc4634125891608a2087c1bb12310436013866717b504062c280f481fb1c0c12940f584b6000c5bb40f180da37a2017c45701e21342014c029004600bc65d40f3951226e2078cbc30932005427b86c1096503ae1c2806d1b29036e7d6844919e903560019514819b050c0338282816b093c06840a98312446a053c5c305e9027697c8eda811b01b404085f300ea28ec2c58a3c810701d49fb808100e6000487892eb00ea4e0c34f85710b021cdc3a288bb21e64cbc711808306de4c2c895900304ee54cc22b863100da26bc89d95671b45020e0408073011a250c05381b90ae21d1400088bb1a1a020c0e890f121e64bac997873f0746027405486091a5a54cc0b540a98ae201d400088bb1a1a43c487992eb265e02344a180a70b0254c430940a78ae201d40009409117643c48798081014d02362b880011176160487892eb1c4602040468424814f3434975932f062e510c15684e0811b15c403a9383000222ec68690f121e64bac997869f010234b487d8c690c62163422b9568810743c400089a5010301d4046841f0b0201d4041808124060f848f280010d71024e03a81ef27b50206041800100da020418b80a68103020404980b901f602ec04180750b5212c405440a780da14e40408093017203ec05d8083083e1d1400080a704da02a425880ab944e3b6a054c1eb02721b6a053c06d00ea02e494d80bb03d61cfc83e935b096212bc09c844f142a06a2049c08103d6107c2c0800100ea4fec1fc86130b7e0ab2041c07527ed020603a93f70126020c03a8081083e00041fb80a70b524d6c125944323fe0a4c90183eb1b01029e049808300ea02040008539096212bc05380fb23563eb2053c943083e2bec94d8a3529f204dc0c582bc814328d42278136812701d4046408380ea020420f800127ee14e4046809300ea02049fb8d0d128607ac2c0800107ca0f843eb83b925da020c2f484ab15f6064c26881ad13b1024e6868943288a2722046d3830ae25592041c00107ca1f5c1e192270bd1020639b874506de500a03ec58b0192264a039c4110849016e8eb800a807f000c01f4057a4fe013c050403f80ae1b1c01f823880af189c87885990b26015c315876d00ea13e436380d1007e52142128c9900f2150425780ef00b60aac14a86de80b714bc87880eb00b6029c95f95a280b750ec07c92ad122e28d202bc6c700ea364c17c876d0b261664878862701a21ac40778ac100b614cc02b8327220501a620d87d90f0900fe01f862714de43c42cc85930eda034435894850016534c20d81d703a2199428580ee80b71cf405a835480af08942be922a80831d7407a403f80ea00fc87987c70082067c0c986c701de012c90184a1010101060ce803f808212b4025859f21e200fa020c075229a015c00a930726023ff42cf876d002a010412980112316164c03893530b321b1c5e1948501de04942fa953c80af015c8a6876d1ffa010412993010006164c2cc90a70d8e2efc9a980ef0c3a10eca9e4057a29a01d4315805b00ae014c02e927f08921444077805d00a61db435f871f00d212bc0974069896a150420e850705f9010639e868f0b11009686e871680430e8c48383a88017094ca428462800b0e2c354400380da18ac02080250016000c03484230216055c7f540038042009400580fd000a02a42cf862b0b2a1854001807b084616347d6846700e611c431786270cf6001c37285ad0b8a0a24785407380e60012001c083000a043c122800b004a008405480030082167c315822d0c2a036c8be84e3020201f2041c005021e09140108025001602a4020862b045a185422b847100fb1fec07e806d1c9e39446e58e411c9a423434c95070c76204471a883d0289002e0128005004202a42cf862b045a002c03e80830ff6115c0c2917d0155020e03e800b000a008411686150ff6173c22b86e5029d01f603e804100420094666800b000a02a42cd859f0b2a01d430a862f0c4e001c08685ad1ba6035203ec62b00da3942034c041004a01a40128005004202a4315822d0c2a1fec22b8185029e1b942e7406999ca372c0ab8e42804b04a4002400b80f6001401080a90006166c2cf862b0b2a08b430a862f0c4e04a4003816d0b5a002c0128e511b96119c0aa8288804b1854116862b0b3e02a4010800502521654313862f000e16b418c807b0fe61d043e48457030a21e4a4786e50b99002e2d6807b1c9e3c543f987c910f2072c2e686e51365001605480030c5608b403a800500f6002c2c68dc51c9e3c5414d8eef19e250742fb400b800a01ec01080a90006166c2cf8595045a00943138741283a002c09b4025800a01ec13b862b01520084020859b0b2a18546728e511ca6008c07985ad0b5e16c42ae8e4b1c6a5494303809b0c5e0cf426d8f54800b1854315804100420014012806d19ca394472980231ed640740414025800a02a40368e4e800b001411680211f861f2443c87cd102e000c020859f0c2a00943fd8f6b198e01b422b8d2700d2)))) (q (q (ReplayFast.packedGroup 6 0x4c9c48e402b8206007e06e82dd21e2185a002c06f03aa073c1d5819f003e00ac02d8165033a3f9c0ee81f700b2004408e811b017a05bc0568113000902f651f80f11aa61d6c05e8113919a185a05ec8b7143d016602c806f033e007c015805b1fce06740fb80bd283e03c4083ca3f1aa61d6c45b8d4e817b0164037943b03aa073c1d5819f003e00ac02d819d0b0e50cc0ca406f80de083c0d4406f8292054400f802b00b605940ce8fe721a2168c7a98a3480b701642c3800321da08a2015c01f00b23f9c0ee81cf0b0e00ac03a80030eda166403c912d0452181c18881510652090c87d81a28057007c51a801f02ca3f9c0ce80f100b2016c257802b2876054c2ce8011023a0f347a6402b80b612bc0cf805903ba073c0a484cb00de55ec015406f82ca06747f385fd05ca3d4a015c311005605947f3819d01e208b4107810680b7007c02d81510969016e0b28fe7033a03c402c81dd039e50eca72859d00b63d343d0842c80b7016408e93bc80571a7c00f8165033e09dc7f3819d01e201640ee81cf03aa0ca408d830b207e411418394e50756062c318864b095e339c9e3851f0056059c33f402b81e2147c26f805b042e00ac730405b89be085c73092371ea1007e02d801f0996161c7f39353022606aa00fcfe700b206740cf816500b6161c11481490652073c0ee84cb2af644b422b827701e2075434f806f11d6007a037cf6f2206181c05a876d0b32210c020800f0962161c05e82df032209f202dc05b147e06a41078003099605940cf8fe7033a016409e81f700de1a0c18e87f51132052c89386a714ad052e09e81f71fce01640ce819f02ca132c02d81a9041e28fc0378683063a1fd444c80030956052c527875f1ec5052e34186a680df08b40788003144a1d6c0a58a23095640fc03782ef11ca107c50e414b800628943ad81cf027a06cc0a5818b229e23920d9c495144106a6001822d099605940cf8fe7033a03c402c81dd039e07542c382f306220524194957b020f4824037cd191da2390cab08ee480b7000c265845702ca067c13b819d00b23f9c0ee81cf03aa161c34f805b05e606a40a4957a80b7167400184cb02ca067c02c81dd039e161c10791db0d16413c3a587330e7e01bc9a984b1085a041c02d91f0835303c40e781d505e60ca4904801f9a323b447218ee5003e539a0d1c0f5029e020c34f8d3d1a5234cc17d8d36833f132c0cf800300da01d47f380831a31067e0cf81a30d7610c4a9d84a3065e3ba20d1c19f07763f9c0ce80f10b0e4f6ca1985ed045a1a7c06886e51286400c7218ee50c6215a432e9008833f132c2c393531fce067c03682e51db5067e2c384cb26a63f9c0cf814f0ae2068c10795891db5068e2c3819f029e15c411680f5033a3f9c0fb8a3f034201ec07341a193524dd44cd419f845a161c07a8fe7033a03c434f894300b2390c772802b05c607cc3e287cb0fd621d42138edf093a04740a98311065213a20cecfe7033a43cc2c38cfb26a606aa0cec06d048e3f9c2c3935321e63b6a0cac2470b0e0ab40a7953f0ae200f20c5d13927f5059e45f82ef1aa505962c380f4824f06540d081e4805b00b40159336822b155c2a9814e821b36ec0a74041a1e215c4824923307960f1c007810d0082059403a80030c4e18bc93888bb2a66059c0cc811500da076c96e91c51f5a431a08ac6270c5e0664001807505660ab40c581270b2612c4a428114824f066439e814f218a0a5c83f82cf084a077425583371152049a0ccc0d103270bb40a7418ba7d6034470b41658ae20f1c0b284b10316064c4af41978ece4efa0c9c5710082062c45692330481062e0b28597085a023421285710796003c006818b07ce530c0c8c6c10d62002a0c5d46502c9061e9c485a882cb062c020c10d0ae20f2c00790f10d8e053ca1b85810196544c93886a5085a01040b282ad27d614fc1a34165a1e215c41e586c7029e1604065810d0aae50dca8992710d4a003c096c2711f5a1e32020c0cb0d8e15c4878810d0082053c2c094372a2649c4352842d05661b6490086190dc63bc2065c6c700060d5a041c06b28a1018e51e80c913e101062b883cb001a01042c28ffd177e04b40a74041a4e204342b883cb001e0f1c87880830322053c35294370aae160c0c980410ed6094c065855900c5032e12c83572826544a031c0830ae20f1c1e5800f021a06440a785830d4a50dc0c980410ed6094c00883790a1e155c20380710dca43c48e28fad121e032c0018429081612ac22a806d045a04342b883c708ae48cc82490f100c6065c0c385c6819715c41e383cb001e0434041819121e2053c2c186a5286e064c020876b04a60de48e28fad0aae1b5c0b280110f1e48cc2d4835300da431c20e88cf1b1a4b740e785d6808315c41e5800f029e155c2038071021a48cc878842d084a000c3ec841b04b209c4065806d1f5a418c0cc894f07d2230c020894a833322ec11941979bea37bc6e58d650aca1f4a0c9c2270d4210b20c8c767062606449df86d3080d020e0868571078e020c9918044832310bc25894c4831715c4919939e821b062c801862b021a09e49bb410d8ae20f2c0c59003078e18ac086800f21e210f488e85870b06544c1fd869725ae2004216418b8ae20f1c315818a831b4eac13c418b8ab2380c3458bdb058e020c258804480c7) (q (ReplayFast.packedGroup 6 0x4f0c1b6416da83a0c446c6816d09821d0491a419f8d8e033c065811104fe503408a857121e643c49c188bb033d05ce36380cf019604443528172833f55541d0812106a240141b68958832f032c36380cf02221a949504173867626a44688439147d04461d781be819f032c02140978e3e42cc0cb404380da1b1c14586c700861a9495081110d8e045404b8cc32166033c0ed40978d8e010c352940d2395010ea0693f70086544c04b83c10d8e04540888cc303b50446a0686c7022201b40b982670595044667a86c7067604444f3894313d243244f08539035a19443a64111928633d4a0686c7067604444f58755033e265c2fd877a833f4c5483f88dd108a273a088ccf5281a1b1c088931520fe0b2c21593850a72067a088ccf50d8e55540888539033e4fdc1e8419f86761a940d6843911bd044619d957909d61944352811082e733d419d86c702e6448439594dd0bf6265a0b9c6c70676279c86489e10e9a14e40b940cf8d8e0f04352871f035a266446f89eb019e27a20cbc06d035a2722044c7350111050613b814082cf073c0b341058cd6065a02bc10500ad067600b820a810b1774042416d82da44620cac06d09a9063e4dd8b568317112c1294187839a51620bdc7450bfd059e0ee865482cb17942e841538b82090a094c5bb0dd104760148051284e01c48de811d0cda0f7c2b691d8823b000c2f640a5814a239a087c0672982071406940ff991600441eb403b8076246201bc919026a00da01dc135023900dea8680f0806701d403388e6803701b4447810e802300ec036803702ca03fc1598cb902a604a483982770066006c008800d02ce08b412280031c064c741a895590622363422b8bbf1206551c0bd83c50ff639220bdce471dfa1bac0fa8ed282cf1ce407f416581fe18ac3f041538d8e03fa094c3c101ff04a401980ff049600dc0b28011001e241c183931d041e054a094c03301fe092c2c38003006e059415682b3001e059c2df94430c26099409a81290b3a527c23991f482cf00cc07f824b0b0e08b401b8165056609dc0b3820f02f60374036803b144e32e41f7417b806603fc125803702ca0ab40b382c304c6097c107800305660e14036800f001a0dec2ce82f519c60e8cabb83a7095e180c27384d482cf00dc0b282b3055a003c9f580d1025300cc07f800d0496161c1159017177e00dc0b282b304ee01b401d800f022a037413281351db6120c09440ff806603fc120800d006e059415695630022059c0c7931d0e6603445fb4167806603fc1208587001a03d4a1d803702ca0acc13b806d0076405c5df8edb02ce32e4094c4730251059e01b8165007601b401980ff0482161c00680f52876405c5df8edb055a558c13b800d177e01b4019803b09721b0493785ab025304dc0bd40ff806e0594156806d006600ec008800d0252558c07785fd263a3ff407f8eda825300dc0b282ad049a0acc03680330076004400681290dca01c41cc816701a202d43648969120a28044ae416784ee16a45fb861501de4c74a1d9017177e4f3c2e79234825300dc0b282ad056609dc03680330076004400681870b5204a45fb861501de4c74896943b04be405c4b58bbf02ce511429c8966830f1aec068837112d60e8c0b3c06d006600ec007800d2aee06bc4b19445178604da0b2c06d006600ec0b293dd02961aec35880d102ce03bc12093dd04ee1804949807107f61b5c9fa82a282cf05942b6862b11590596019824b0ada000c9cf8beb02ca01c43b3805b24da10b20b2c0330006092c5f5856d273e4eac0684163859e0c940f241538ab6261a0a5c56d045d04f6348859d058d017e12283170d7a03741a887ad00be483a091c73d24d20cc419a400b8822002a014c001000601e200ec0290c7233b400e8d7e82434d7c1d4411daa1a0122089c06d1a3104260b194d0820f1d9c30540fd8d82050c358835481d3050c1d240dd8ade053a05ec6bb0ade4e7a056c0e512aa47b2051c457283a42dc09b409f8dee03f2022c5390089016e2b6808d0331016638486fd00b215b40c940598dfa14e40688045811a0112013c0271c06198c5ed402d830e50ca00fc16500223f3400a94e501e2007c732933d1cb2012c5e18493215a397a00fc587002a5394a1d822d003e016403d80f10f8600b43fd8f40805b01ec00a943b045a4bbc3e588750f8a20f4a72802d0b0e08ac15a810903ee027c02d8d331a52048c69b863319a654d40518426813f539c17b92631415016e03d810925de1f243f481f700ce0bc43b181b10ff63cec0918f1b29ce22dc17b405981e200540088e431dca346480485690f8a1f2c41e887500b23b6476d83eb07622f0c76f40598ae2053c1e6869f08de109c76f401f802a0594a1d8587000a08ac00f805b00b101be03680e680b7115c00180f1229a3d34090805b01d2079202dd019122d01660b28457002a50ec0018587045603c40fb80590b3a15b42b88f4d147e016c16182dd097a07a4083405b9fd60ab40d040598b0e053c00a8165003e115ca1d800300220f3448b8457085a12bc937401f8b0e03d400f402b9e7a435c9da401f802a161c11594e50056016400f81e704ad016600a94e50b0e08ac01580dd08ae03c400892eb0606489c0f588cd00b20e148ee8d508057115c008809f0056547c34b8385119a0166078891709ca) (ReplayFast.packedGroup 6 0xf4044c08d01a100f62168571002e16a404580512a3e12bc02588e0805f12bc350942f096252bc09a86171469005e0448017041e007c001838500c5005e05780890ada005c156801f00ba15c40b7876700a2022c34882c50586098410d83b704a61b5405a8135007a00bc8d48b3d0a82046a017c135096a0b240178a34816b1d9c34882530daa0edc05a81491f76004408340b58dce048ca944017802e02260ef80f8802f005c07d801f0aaa017408184ed016602e4150856d167a1a448608451222d005e04480b5041e167400185710ada15542a9816f2542005c8609017066a12e425d81490d423f8c8c340b5803e0a84057803f2392022a057c0250b510226012801f0542161c0b7927f08524404115401f80ba15b42a980890b3a0acc15592a7041e289c2b6871f01120acc122855300ba0aac953820f2b1608441238003045a05bc37280af003e10b41bc8c5b0d0d007e3d5801f227102be22b85390a3102262b682ab0aa6017415992a7058645dc38f82010aaa161c0b78089016a040c05c84ed167a049436a86a1015d02d62b6871f004a4a82044c56d05661c7c155816f19b2154c02e92a7058645dcac58587011208a405a9307018214f4065842c8183562c0b1817f0daa1a846d9842c816b15b415982ab02de336436384c2815f14247a584bc8113473418d860e80bb161c2aa808907323e542b6871f0aa6562c05794cf22ce0acc216810301f602e413d84cf02f20174a624017842a0ca419580170732241c0ce871f22724a8200bc30d2056309400b811f04b20e5c950959e811715542c387670b3a44b485294b1002a0c34044c6d70732280a034c691214901160228188808f022c93880ee804b0094020800300a2032c077402580ea01c401280c5004a161c07a8041016a000c31380c10c5601a4023808903a6512c9be408986d20222023c00300da01c431586270ed201d47d68d450656011c0b080a5218e32f2034c025000601b42c380f5008201c431586270ed201d40528da51b3a369c6cb8f7d0c6a1dfc6d18c9900d201c438c80791b3501a603683b700d2103c0288c10804b02d4001858701ea0104313862b299e037c159808906ae0092044c76901120cc481583b72b3d009605a80030c56037c1598385055a161c07a94cf0c4e030403880e3083a00941db80691662142428c4069937201a434d804a804b01c43b480250daa26bc0ca40e38b0e03d42128c990d42150486081252796001419a40df8b0e03d4a67800300e218ac313876900ea49fc9838229225a0d2c065901701be511c962871f2912326206fc2cd22020c9c64c90c0816b189c05a40c18ab2156c2aa838317ed029e1cc917a814704d46a980f0812f084c83f40318062000c04b409f837a027a018c0a3006210b2051c7e1014615cc018842501be09a422284311eca05ec20d404d870a01e438d40318ada00c40268096806300c4051c0a7012d00c63f085eb0bda00643b58b57006203142148129070e440430c80a51b3500c63f08031012e028c053c001062d028e01885ed0bd616e438a801916ae54ec214839f2202448c30c80a72256028c51a40a7896209fa04bc0cb0fc2192203cc3870dae480202bc135117e03c2029c06b00ce232a027c00300150136001802680631c442f785b50e220974339400b80a20004214819b0a7e091c83f800b000208b40cd86370062038c92e804f01ea013435892090a7204ca005c19b0c6e002c12384af09564b245138036809f0004979803101c6155c2cb82ed025a4ac4156404d848e41fc00092f3045a066c31b803101c6497407a804d096204540968987056604841998a272412039a026c0f5048e41fc00092f30336002c01880e300c212e42ce804d0a7245d404b811d01d101362ce80f5048e41fc00092f30c6e00c4071925d055a0acc9f58121033216fc4c3833300da1a144d690d2801700c4071819b000201e426592f3009a1dbc2ce8597095e1ac4a48842920fe002c9bd82ad0ab616fc053400ba5e64d940f480610a72002c1bb811d2a89013600092f3099600c40718115009a472c096404da3964dea018c0e30336000401884cb1b264bcc06081e927360b5c0278053009a015c0b882ab2a8605a208ed33b1f5a27144c7879d11a9038e14f80010336009c2b6811d0e6e16047bc93ab095e016473a818f070a10a418a80e300c5047608e805103361dbc2cb86b102ca141208ec001023a05b408a8623019e536c1fd801a82db05b42b6819b00320634a6d416d80621e1c000927f018a060c154413f80ce32f2093c2b3055604540c994370dae41fc9534121a6ca04fa088c1271915033e2c192d280b71cf4067873500b5033e860918100ea0eba052c0a51231030e3dc8a08815b1aec07a87ad0b061604061407da0de4f2a00ec6c7019e032c08886a504fe503400e8071015a01f429c853f26bd01f61c2833b085641fc425861900fa17ecabc40ad803a065c03886c7019e032c08886a504fe179c36380cf019609fc0888d0d0d4a045421685410a7e09cc1b88716803b1b1c06780cb02221a9495086c7019e032c13f8111033e3a2c0b9807b0b5208b4a0681150c6e55541d0812106a206040b6801d1b12209c7d6858d27f20dc423283c51b1a0bb440a84bb015a215c29894450a0105b60b881110d4a4c840d2816d0c42))) (q (ReplayFast.packedGroup 6 0x3fc10e827506d20784023402b80de007c02d82ac804300f402d806f003e000497580170aba0084320895b1662424c1574021807a016c037801f0aba000497580170082008482c8b31055e0e8c73e872301fe1242010c03d0002007c994801700de016c0068075026a1a5c1568021087e00ec1d193eb00560c6c2618339008b1b1418984110afd00ae00f80012652010419a802b122e289c02f80f88057010403a8eed143e0cfc226401b802e01bc000802b0035010e6348194807b007c00b806f00b6003400095912a61006e1d1801a803f01bc00f82a1002e02ec1d180fb02060034000803d0a3a3a6c0be86e1072e02048d285590aaa011201ec06f003e0a8400b80bb074600f4037800102fa4d041cb80810c3d00f6037801f0176005c0068c690085007e00f806f01f602ec081803d001a0004024806d1a36055c7cb401f80de02ec61b8017804e005c97c8078802f01e419d8087002e02349058221001a1094256805b020a01bc00080812912007c03e4087935a01e200bc05b002e01c4043401780f24be400b800d011a024200bc079067601bc02d800d00ea12d400b812b01f1005e964812b002d021e006871f2b16146203cc07900b6022c1c2871f09ca021a045d32500f1021e0368c2c810305340aa406f801a28ec036806f219101e60068a3a80df0204036806f00b6003403892f90ece4d7c27284d5070a01e405f408180de01ac038866b001a28d448c8a3b15d2267a035d2f9001a01b403a90c900d62954552406f80da29040068a3b133e0e4c7fc405b887a01bc01880010ada023403a939f03de1a5c2cb805b02ca050c1d1406f8ada00c4020800100ea052c63f88ad010201bc08480f8810301d47d4406f80ea31fc02080010062023405481e11db501ae8648aa280bf02340a1405d83ce00344d2405b83ce0034101403b816613ca015c1e7270202ec0eb81b4801b00ac040800d095e16742cb876f008201b429c802701a212c4a428a350a5e04da006c00d00024bac0f5841f0d96010401d806d013900aea8a803b0056107c03a806d00b626045078a8300d6035c0ae8a9700ba1f94401887d095e2aa202ec06d058207e40fb92c914cd016e03691211012221c02d936f12a5016e036952b05a6281a01dc00100761ce202ac06d0d1228d2015c00d03d618b2006c06d0056003407d81eb00ea17f40208539095e009c25880a0805701d42d4800d883e000403a802b00aa43c4040805b001a01b41b195132236480c07e80aa80b700ac03a829e801b0154000824b010200ac2c3805b001a02dc115805d0ede04f457b92171bca0e9424b405d8056015420f800100ea4e7c02e8141138a52ec4d0806d0f010176015858701ba016c05b841f07521dac64c935e80b700ac02d859d0521016e2c3802b0102000402a80fb03d601d49cf876f00b602c413d81d502e23f6406d899e80b7161c03a825723d20eb4063818b011e41946f2815b074a33d44e280c9131d0156000803a80570004015803b804e0c5a015c53f0a7243c405c80b3017603ec0f5841f00ea00f401d805501e200ac16e913900b612e451a81530be212647989331275d016e015803b000211c402d802f0495016e255800101f607ac01582dd227214fc05d841f00ea016c12583a30542084432b817508a9016e0158471000203ec0f582dd227200ec02a80bb007a14e4878822d00ea07bc12580e70b22084436e402ba1e214e405d80fb03d600f401d8055005628d40138490807714e402f80fb03d6016c89c82dd096202ec01e853921e200ec0158a3480b707ac000805b06fe092a02dc41f095e12c429f853900ea075402d818700ba017e02f82a7004e04aa02fc0270b2e024c10f405d896202ec07d81eb007a14e487880750076017407880a30056030c16d891b1dad016e072933080ab02ec01d8539017202cc19d800101f6107c5138fbb025e0e5c89c811f00b60cd201dc001083e07ac07d8055007501761d180810285015619d92f9135a5354329403ba4020ea40e0803a808f223c0d6892080870e140ca403d802209ba015c02b01e1009e01e80270d7601d405685a9000203d42c38101245e017c9a881cf03ba0524abd8042804f02b401e8075004e1aec07a85810ade043408a8559034e161c2c1958f0f5a011c20f917b09561bcc199840c808f1aec08080f50b0204542ac81a7007a01d4056958f0f5a11c4734856f298a12ec6aa94d7144e07540b3813b20b6183201ec0ad007a011c00580bc808f1aec023853f01ea00f421480270ade010c09387ac808f10b401ec0cb01ea161c023402f8b0e00140a7401f8b0e0014832816f225a004c00b80750bc649fc12c82ad0b7e062200bc587000a169200ac2450e7100160028245002a16641ab4015a81a001600f8571002e00541238005005e0a8417381aa805f007c00a80050b3a08b400b85710ada09dc15682c500da0fbc1db85390d1a172425e4005800a005411680170ae201ba002c017000a007c02e856d0aaa161c612802f21820cd41158055022100be65c801e802b009400b801f0ae215b40b785a9011600541509101193244042d48d0d223600bc2154015803e16a43b3801700ba15c42b6855502de00f4686942f0daa001400a8123010e245c81582a4802b0c24a1d80151916113448b852d25a900f600f85a90e02) (q (ReplayFast.packedGroup 6 0x468401880350032150409c860d0972001c0048001012a00c401a800d06be289a004c0030bca000400f80091a5a001c0068031006a1dac00c800b0e7a004c20d81dd21020cdc25c80692a7204640228a270c19004e0008003003e002488e83db006a005a005c001006a1dac027871a8013000401a8028800f0004001801f0bca1b54a7a800708224cb46964007800253d4001800d0bca177404f400580060004006800522d653d42ee85e5003e184404f40058002003401a8007000a00649e58036800f00040098005800600fc04280010ed6007c04b8611000e1b3a001c001006a00343b58019000644ac02f801b009a016c51a40038002003400c916b22f60024277814480030004006912b0e2200640368be7146900060008015000600340a384af004e50bc6a4805480070004006801f06a2000c05384b90ed636344248541205605ac20b886e80070004006876b003200b49af40018082006c000800d0ed6000c01384af0256002c7a24003800200140069518800300140068019070a000c00082ef076a2024443813501e2007c83f8025018632dc51f4005800a009c095876b003200bc9af401b801a051a002c0270ed61c5c36986a1000a01cc00f4005801a006c0a883290972012c013942f0256161c0108d0d0dae00ac0028477003d006e00d833500fe1dac38b806b001a1a849d1802309a2003451a4023801a43ea00dc6910d36005e25c800d804e0034004899e801b006c258938b019e0fec00b800c803712ac258801f0ed64efc0118e950a1e1c7c1c2803a80171c5c6a484d0801309dc0058661001601ec00482770065002e029807100f609dc02c8039096212ac51f80570086002c023813f0079002e029800b00f601c413b80431b4635946ce803d003a28dc032801a80af1dac005805700e209dc242935e8073014c51a8071026a53ac038807b04ee00e202cc0270016015c075871e80a709dc038805280af09dc21e405181ee0714037404f8ade064a01fcb31022d000e00180a28077000c031403380061b8a015c003041100a60018e028047000c2d4401f800600ea00ec0031479006e48c8b7327e1004e01a83568023000c00d400d8006003401a805c8017000c0154009800600240058d248013002477e90f300210026001806100220efc9e7802700123c64788845f1ca2000c01180271e32159c1e288190f9e057c0098ee28023000c00880411dfa009c41d8e510027026497d40119dc6005c69281571be9000e0658003005201040368011003e18ac30a8425081600cc68e8d251a3e32f40858730800700a4001841d00ae01b49e58345095e25dc01f80cd12f5004601480cb00220074207801d0082161c06580290c0a000c00990a501c201442cc81ab000622a2009c003003a032c0208413083a161c01486050026440ca69809b00a216647644013803a01042c380cb00521814001806d225a3b6c00980510b320d240274051832208ba027c00312bd00763158fe1003e0ab44cf801f0c563eb4027801f0c563fac13b801c809f3f8413b909f16621b8420e915124f203440018184803f000c028804f0006007a02bc0490225013e06a803302250096012806d009e015c258806700e200d41c2893f00b2201c40587a90f36454c7db81c527c6056448a8911068a44fca90803a80b3447c48f4057809e12c4257802500da00d41c2950d00ce015c3cb87990f5220240ac911f1a95015e0339153038a05643d48807223e28f2027c0eb006900e60218d64806b00d40138767043e088402c871a806b01b40138039096253d4257804f07921b340248034809f00e4258806d004e14e402880710e3e2f9c0188f45009e346201cc02700ae02fc127801a806b00d401c405d8d820172035c73300d501ce7da80f2807300e496e406f85de034a035c73f02450026239800880d318ac1d9405f8c56333a02ec62b0d62141202dc0771281015e315801a8003000402b405380020292027c00100a501260008082808f0004a13404580024c1a021c001018900fe00088c8807b0004473403b800210a2016c07f2ab100ae00092a0804301a441c401f807e0d5a00dc0010859005e0278050802301040774005804e0012006c0310059000600086b100d50006000801f00ba004400b800d00ea006c039851d099a094c06887728037004400f801700de09dc02d8041001a03b400d8011002e003428f401b88ae11b40368c3726063b9c7788d9b0dea3baa008c01f002e01bc13b805b00820034076803d004201b4015801b002204d4098845702ee31a47848efb1e2a1bd46d1401b802e30dc006801b2246010a015c05b00de00040154021807a016c037801f00020084015d3811a9a03649bd4021804200ac00f801700de016c34b82ad087e00ec9f5808913ad00ae00f801700de016c00680750d2e0ab42ce808d074643845984021804e00ac598809b0042156401e801700de003403a804507ea09d42c0904b0b2e1dca022c02b1662026c010803d0002005c0068075008e0c6c2618049043a09d4370804480930004010802b0136011c261831b0ab2007c99484d906723c0c8a88312808f1564000801f00de09dc020804701f2012426c829703c20fba024c04100b6005c0378001087e03e41118c8b052e07840734047807a000400f9329002e01bc02d8f61066e) (ReplayFast.packedGroup 2 0x600440008a40800700144af801d0006001c4f84003800600f2003c03d003a0bbc00f9521135a043a002c01d068a00f41748763045a0124028400380ce1e72000c539000e000c000917b000a1dac38e86d32766000400382b30005001e3b5800d000e000400185dd0012101c007801f0826)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36526 : (runProg 6 (evenMask 217) (s36526,get4 s36526 0) p36526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h76 h82 h88 h90 h96 h100 h102 h104 h108 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4970 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u32 := (R (R (R (R (R Z5533 u26 26) u38 38) u90 90) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36526 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,(R (R Z5445 u38 38) u102 102),Z934,Z934⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6371 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2834 127),Z7108,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1081,(R (R Z5792 u38 38) u102 102),Z1081,Z1081⟩,⟨(R u108 Z2174 108),Z6587,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3024 63),(R Z7279 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4886,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1274,Z6028,Z1274,Z1274⟩,⟨(R Z2374 u38 38),Z6771,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3213,(R Z7533 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z671,(R (R Z5282 u38 38) u102 102),Z671,Z671⟩,⟨Z1497,(R Z6170 u82 82),Z1497,Z1497⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6908 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3325,Z7839,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z963,(R (R Z5515 u26 26) u90 90),Z963,Z963⟩,⟨(R u104 Z2066 104),Z6414,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2885 u40 40) u52 52),Z7151,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨Z249,Z3864,Z249,Z249⟩,⟨Z1110,(R (R Z5810 u38 38) u102 102),Z1110,Z1110⟩,⟨(R u108 Z2224 108),Z6660,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3092 u44 44) u52 52),Z7360,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5114 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,Z6052,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6800 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3229,Z7591,Z3229,Z3229⟩⟩,⟨⟨Z709,(R (R Z5332 u26 26) u90 90),Z709,Z709⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6202 u82 82),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6953 u88 88),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z987,(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),Z987,Z987⟩,⟨Z2113,Z6478,Z2113,Z2113⟩,⟨(R u113 Z2946 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4759 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1154 u31 31),Z5865,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2300,Z6720,Z2300,Z2300⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7434,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5189,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u32 Z1401 32),Z6088,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6837,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3255 127),Z7651,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5385 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1726 36),Z6255,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2743 113),Z7025,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1052,(R (R Z5618 u38 38) u102 102),Z1052,Z1052⟩,⟨Z2145,Z6538,Z2145,Z2145⟩,⟨(R Z2990 u26 26),(R Z7234 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4804 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1194,(R Z5974 u88 88),Z1194,Z1194⟩,⟨Z2345,(R Z6748 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z7508 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R (R Z5227 u26 26) u90 90),Z618,Z618⟩,⟨(R Z1468 u31 31),Z6126,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2546 49),Z6883,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),Z7733,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z754 79),Z5412,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6318,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2792,Z7070,Z2792,Z2792⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z939 u17 17),(R (R Z5474 u38 38) u102 102),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z1923 u97 97),(R Z6387 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2846 127),Z7118,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3830,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,(R (R Z5797 u38 38) u102 102),Z1085,Z1085⟩,⟨(R u108 Z2178 108),Z6598,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3037 63),(R Z7289 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R (R Z5064 u38 38) u102 102),Z406,Z406⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6034 u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2380,(R Z6779 u88 88),Z2380,Z2380⟩,⟨Z3217,(R Z7542 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z690,(R (R Z5313 u26 26) u90 90),Z690,Z690⟩,⟨(R u32 Z1503 32),(R (R Z6178 u82 82) u88 88),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2632 113),(R Z6916 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3345⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u81 81),(R (R Z5520 u26 26) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6434,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u116 Z2896 116),Z7172,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3874,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5814 u38 38) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2241,Z6670,Z2241,Z2241⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7399 u88 88),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5158 u38 38) u102 102),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1381,Z6062,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6806,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z7622,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z713,(R (R Z5337 u26 26) u90 90),Z713,Z713⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6211 u82 82),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6970,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1016 116),(R (R Z5569 u26 26) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2125,Z6490,Z2125,Z2125⟩,⟨(R u113 Z2955 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4775 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1176 u88 88),Z5907,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2327,Z6729,Z2327,Z2327⟩,⟨Z3124,Z7451,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5199 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u12 Z1414 12),Z6098,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2514 49),Z6846,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z7659,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5389 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6280,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2753,(R Z7038 u82 82),Z2753,Z2753⟩,Z3491⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3763,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1059,(R (R Z5623 u38 38) u102 102),Z1059,Z1059⟩,⟨Z2155,Z6548,Z2155,Z2155⟩,⟨Z3002,(R Z7239 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4819 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1199 32),Z5982,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2351,(R Z6752 u82 82),Z2351,Z2351⟩,⟨Z3192,(R Z7513 u88 88),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5232 u26 26) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1478,Z6135,Z1478,Z1478⟩,⟨(R u49 Z2550 49),Z6889,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),Z7744,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z788 79),Z5416,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1817 u97 97),Z6342,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2801,(R Z7083 u88 88),Z2801,Z2801⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,(R (R Z5479 u38 38) u102 102),Z949,Z949⟩,⟨(R u104 Z2006 104),(R Z6396 u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2852 127),Z7124,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1089,(R (R Z5801 u38 38) u102 102),Z1089,Z1089⟩,⟨Z2187,Z6615,Z2187,Z2187⟩,⟨(R u127 Z3051 127),(R Z7316 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5088 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z6042,Z1341,Z1341⟩,⟨Z2387,Z6783,Z2387,Z2387⟩,⟨Z3221,(R Z7555 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R Z697 u16 16),Z5320,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u32 Z1514 32),(R Z6186 u82 82),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2636 113),Z6934,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z972,(R (R Z5531 u26 26) u90 90),Z972,Z972⟩,⟨Z2084,Z6450,Z2084,Z2084⟩,⟨Z2912,(R Z7178 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z275,Z3879,Z275,Z275⟩,⟨(R Z1127 u82 82),Z5823,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u108 Z2280 108),Z6698,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7407 u88 88),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5162 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1388,Z6070,Z1388,Z1388⟩,⟨Z2454,Z6818,Z2454,Z2454⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7634,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z717,Z5348,Z717,Z717⟩,⟨(R u32 Z1617 32),(R Z6226 u82 82),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2707 49),Z6978,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,(R (R Z5577 u26 26) u90 90),Z1031,Z1031⟩,⟨(R Z2133 u97 97),Z6518,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2965,(R (R Z7213 u82 82) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4785 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1181,Z5958,Z1181,Z1181⟩,⟨Z2331,(R Z6734 u88 88),Z2331,Z2331⟩,⟨(R u127 Z3151 127),(R Z7489 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5208 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6104 u82 82),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2525 113),Z6854,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,Z7684,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z744 79),Z5397,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z6294 u88 88),Z1765,Z1765⟩,⟨(R Z2776 u38 38),(R Z7043 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3498⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3771,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1072 u81 81),(R (R Z5673 u38 38) u102 102),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2165 108),Z6562,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3012,(R Z7246 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z365,(R (R Z4868 u38 38) u102 102),Z365,Z365⟩,⟨Z1205,Z5992,Z1205,Z1205⟩,⟨Z2358,(R Z6756 u82 82),Z2358,Z2358⟩,⟨Z3197,(R Z7520 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),Z5243,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,Z6147,Z1482,Z1482⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6897,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨(R u127 Z3298 127),Z7764,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z887 u17 17),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R Z6354 u88 88),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52)⟩,⟨(R Z2805 u102 102),(R Z7089 u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3641,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z953,(R (R Z5509 u26 26) u90 90),Z953,Z953⟩,⟨(R u104 Z2013 104),Z6406,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7133,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1093,(R (R Z5805 u38 38) u102 102),Z1093,Z1093⟩,⟨(R u108 Z2217 108),Z6624,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3062 127),Z7339,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1362 u31 31),(R Z6047 u88 88),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2396 u102 102),(R Z6794 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3225,(R Z7566 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z705,Z5326,Z705,Z705⟩,⟨Z1535,(R Z6196 u82 82),Z1535,Z1535⟩,⟨(R u116 Z2684 116),(R Z6947 u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z978,(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z978,Z978⟩,⟨(R Z2108 u33 33),Z6458,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2930 49),(R Z7191 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z285,Z3884,Z285,Z285⟩,⟨Z1135,Z5843,Z1135,Z1135⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6713,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3110,Z7423,Z3110,Z3110⟩⟩,⟨⟨(R Z510 u90 90),Z5174,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1393,Z6079,Z1393,Z1393⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6825,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3251 127),Z7644,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z721,Z5362,Z721,Z721⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),(R Z6238 u88 88),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩,⟨(R u113 Z2732 113),Z6997,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3747,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1045 u17 17),(R (R Z5583 u26 26) u90 90),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2141,Z6530,Z2141,Z2141⟩,⟨Z2977,(R Z7228 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z328 79),Z4795,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1190 32),(R Z5963 u82 82),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2341,Z6740,Z2341,Z2341⟩,⟨(R u127 Z3162 127),(R Z7502 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5220,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1447,(R Z6114 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6862,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7696,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5402,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1791 u33 33),Z6306,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2781,(R Z7052 u82 82),Z2781,Z2781⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3813,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1077,Z5698,Z1077,Z1077⟩,⟨Z2169,Z6571,Z2169,Z2169⟩,⟨(R Z3016 u90 90),(R Z7255 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z380,(R (R Z4872 u38 38) u102 102),Z380,Z380⟩,⟨(R (R Z1256 u17 17) u26 26),Z6015,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2367,Z6764,Z2367,Z2367⟩,⟨Z3209,(R Z7525 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5278 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1493,Z6162,Z1493,Z1493⟩,⟨Z2594,(R (R Z6903 u82 82) u88 88),Z2594,Z2594⟩,⟨Z3320,Z7792,Z3320,Z3320⟩⟩,⟨⟨Z922,(R (R Z5428 u26 26) u90 90),Z922,Z922⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6363 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u63 Z2814 63),Z7096,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z5447,Z935,Z935⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6378 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2837 127),Z7112,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1082,(R (R Z5793 u38 38) u102 102),Z1082,Z1082⟩,⟨(R u108 Z2175 108),Z6588,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3025 63),(R Z7281 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4902,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1277,Z6030,Z1277,Z1277⟩,⟨Z2375,Z6775,Z2375,Z2375⟩,⟨Z3214,(R Z7535 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z676,(R (R Z5283 u38 38) u102 102),Z676,Z676⟩,⟨Z1499,(R Z6171 u82 82),Z1499,Z1499⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6911 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3327,Z7842,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u81 81),(R (R Z5517 u26 26) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u104 Z2076 104),Z6415,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u116 Z2886 116),Z7159,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z255,Z3866,Z255,Z255⟩,⟨Z1111,(R (R Z5811 u38 38) u102 102),Z1111,Z1111⟩,⟨(R u108 Z2225 108),Z6666,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3094 u44 44),Z7361,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5118 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,Z6054,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6802 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z7596,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z710,(R (R Z5333 u26 26) u90 90),Z710,Z710⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6203 u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u116 Z2695 116),(R Z6955 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,(R (R Z5562 u26 26) u90 90),Z1004,Z1004⟩,⟨Z2115,Z6479,Z2115,Z2115⟩,⟨(R u113 Z2947 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4768,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1167,Z5869,Z1167,Z1167⟩,⟨Z2318,Z6721,Z2318,Z2318⟩,⟨(R u116 Z3115 116),Z7435,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5193,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1404 12),Z6094,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2509 49),Z6838,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),Z7652,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5386 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1727 36),Z6270,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2744 113),Z7026,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3760,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1053,(R (R Z5619 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2146,Z6539,Z2146,Z2146⟩,⟨Z2992,(R Z7236 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),Z4810,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1196 32),(R Z5975 u88 88),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2347,(R Z6749 u82 82),Z2347,Z2347⟩,⟨Z3175,(R Z7510 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5228 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1469 u31 31),Z6130,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2547 49),(R Z6884 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7737,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z755 79),Z5413,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6326,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2794,Z7071,Z2794,Z2794⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3618,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z940 u17 17),(R (R Z5476 u38 38) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1977,(R Z6388 u88 88),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z7119,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,(R (R Z5798 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2179,Z6600,Z2179,Z2179⟩,⟨(R u127 Z3045 127),(R Z7292 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5073,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6035 u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2381,Z6780,Z2381,Z2381⟩,⟨Z3218,(R Z7544 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z691,Z5314,Z691,Z691⟩,⟨(R u32 Z1504 32),(R (R Z6179 u82 82) u88 88),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2633 113),Z6920,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z969 u81 81),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6436,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u116 (R u104 Z2897 104) 116),(R (R Z7174 u82 82) u88 88),(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨(R Z271 u38 38),Z3875,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5815 u38 38) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u108 Z2269 108),Z6694,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u116 Z3099 116),(R Z7400 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5159 u38 38) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1382,Z6063,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6808,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z7629,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z714,(R (R Z5339 u26 26) u90 90),Z714,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6971,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3436⟩⟩,⟨⟨⟨Z113,Z3719,Z113,Z113⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5571 u26 26) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2128,Z6494,Z2128,Z2128⟩,⟨(R u113 Z2956 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z4777,Z300,Z300⟩,⟨(R Z1177 u88 88),Z5915,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2328,Z6730,Z2328,Z2328⟩,⟨(R u63 Z3127 63),Z7453,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5204,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1429,Z6100,Z1429,Z1429⟩,⟨(R u49 Z2515 49),Z6847,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z7674,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),Z5390,(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6287,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2768,(R (R Z7039 u82 82) u88 88),Z2768,Z2768⟩,Z3493⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3764,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1063,(R (R Z5624 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2156,Z6554,Z2156,Z2156⟩,⟨Z3003,(R Z7240 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z349,(R (R Z4823 u26 26) u90 90),Z349,Z349⟩,⟨(R u32 Z1200 32),Z5984,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2352,(R Z6753 u82 82),Z2352,Z2352⟩,⟨Z3194,(R Z7514 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5234 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,Z6138,Z1479,Z1479⟩,⟨(R u49 Z2551 49),Z6890,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3293 127),Z7747,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z793 79),Z5417,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1822 36),Z6344,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2802 u102 102),(R Z7084 u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,Z5489,Z950,Z950⟩,⟨(R u104 Z2007 104),(R Z6398 u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2855,Z7126,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1090,(R (R Z5802 u38 38) u102 102),Z1090,Z1090⟩,⟨Z2189,Z6616,Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z7331,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5093 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z6043,Z1343,Z1343⟩,⟨Z2390,Z6789,Z2390,Z2390⟩,⟨Z3222,(R Z7556 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z702,Z5323,Z702,Z702⟩,⟨(R u32 Z1515 32),(R Z6190 u82 82),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u116 Z2678 116),Z6935,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),Z973,Z973⟩,⟨(R Z2104 u33 33),Z6454,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2920 49),(R Z7184 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z276,Z3880,Z276,Z276⟩,⟨(R (R Z1128 u82 82) u88 88),Z5824,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6700,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u116 Z3106 116),(R Z7409 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5163 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1389,Z6071,Z1389,Z1389⟩,⟨(R (R Z2475 u40 40) u44 44),Z6819,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),Z7639,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z718,Z5350,Z718,Z718⟩,⟨(R u32 Z1621 32),(R Z6227 u82 82),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u49 Z2719 49),Z6980,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1032,(R (R Z5578 u26 26) u90 90),Z1032,Z1032⟩,⟨(R Z2134 u97 97),Z6519,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2966,(R (R Z7214 u82 82) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z314 15),Z4787,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u32 Z1184 32),Z5959,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2338,Z6735,Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z7491 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5213 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6106,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),Z6855,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),Z7687,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),Z5398,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1770 36),(R Z6295 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2777 u38 38),(R Z7047 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3773,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1074 u81 81),(R (R Z5676 u38 38) u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 Z2166 108),Z6563,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3013 u90 90),(R Z7247 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4869 u38 38) u102 102),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1235,Z5999,Z1235,Z1235⟩,⟨Z2360,(R Z6760 u82 82),Z2360,Z2360⟩,⟨Z3200,(R Z7521 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),Z5245,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,Z6154,Z1490,Z1490⟩,⟨(R u113 Z2572 113),Z6899,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R Z3316 u96 96),Z7765,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R Z5424 u26 26) u90 90),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R Z6358 u88 88),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52)⟩,⟨Z2806,(R Z7091 u88 88),Z2806,Z2806⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨Z960,(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),Z960,Z960⟩,⟨Z2029,Z6410,Z2029,Z2029⟩,⟨(R (R Z2882 u40 40) u52 52),Z7136,(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1094,(R (R Z5806 u38 38) u102 102),Z1094,Z1094⟩,⟨(R u108 Z2218 108),Z6626,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3063 127),Z7341,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5108 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1364 u31 31),(R Z6048 u88 88),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2397,(R Z6795 u88 88),Z2397,Z2397⟩,⟨Z3226,Z7568,Z3226,Z3226⟩⟩,⟨⟨Z706,(R (R Z5327 u26 26) u90 90),Z706,Z706⟩,⟨Z1536,(R Z6198 u82 82),Z1536,Z1536⟩,⟨(R u116 Z2686 116),(R Z6948 u88 88),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z981,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z981,Z981⟩,⟨(R Z2109 u33 33),Z6460,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u49 Z2932 49),(R Z7192 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z287,Z3885,Z287,Z287⟩,⟨Z1141,Z5846,Z1141,Z1141⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6714 u82 82),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u116 (R u108 Z3111 108) 116),Z7424,(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5177,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1394,Z6080,Z1394,Z1394⟩,⟨(R u104 Z2494 104),Z6827,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3252 127),Z7646,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z722,(R (R Z5382 u38 38) u102 102),Z722,Z722⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),Z6242,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩,⟨(R u113 Z2733 113),Z6999,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1046 u17 17),(R (R Z5585 u26 26) u90 90),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2142,Z6534,Z2142,Z2142⟩,⟨Z2986,(R Z7229 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),Z4796,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 Z1191 32),(R Z5964 u82 82),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2342,Z6744,Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R Z7503 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z5222 u26 26) u90 90),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1452,(R Z6115 u88 88),Z1452,Z1452⟩,⟨(R u113 Z2534 113),Z6870,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z7703,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5404,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,Z6310,Z1808,Z1808⟩,⟨Z2783,Z7057,Z2783,Z2783⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3814,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1078,(R (R Z5789 u38 38) u102 102),Z1078,Z1078⟩,⟨Z2171,Z6572,Z2171,Z2171⟩,⟨(R Z3017 u90 90),(R Z7256 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4873 u38 38) u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6016,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R Z2369 u38 38),(R Z6765 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3210,(R Z7527 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5279 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,Z6163,Z1494,Z1494⟩,⟨(R u49 Z2607 49),(R Z6905 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3321,Z7793,Z3321,Z3321⟩⟩,⟨⟨Z925,(R (R Z5430 u26 26) u90 90),Z925,Z925⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6367 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u63 Z2815 63),Z7101,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,Z5453,Z936,Z936⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6379 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2840 127),Z7114,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3828,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1083,(R (R Z5794 u38 38) u102 102),Z1083,Z1083⟩,⟨(R u108 Z2176 108),Z6595,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3035 63),(R Z7282 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z5059 u26 26) u90 90),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1280,Z6031,Z1280,Z1280⟩,⟨Z2377,Z6777,Z2377,Z2377⟩,⟨Z3215,(R Z7537 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z688,(R (R Z5284 u38 38) u102 102),Z688,Z688⟩,⟨Z1500,(R Z6174 u82 82),Z1500,Z1500⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6913 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3328,Z7851,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z965 u81 81),(R (R Z5518 u26 26) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6418,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u104 Z2888 104),Z7162,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨Z1112,(R (R Z5812 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2230,Z6667,Z2230,Z2230⟩,⟨(R (R Z3095 u44 44) u52 52),Z7368,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z455,(R (R Z5129 u38 38) u102 102),Z455,Z455⟩,⟨Z1375,Z6058,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6804 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),Z7604,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z711,(R (R Z5334 u26 26) u90 90),Z711,Z711⟩,⟨(R Z1550 u96 96),(R Z6204 u82 82),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6957 u88 88),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3704,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1005 116),(R (R Z5567 u26 26) u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2116,Z6486,Z2116,Z2116⟩,⟨(R u113 Z2952 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4769,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1168,(R Z5887 u82 82),Z1168,Z1168⟩,⟨Z2319,Z6725,Z2319,Z2319⟩,⟨(R u108 Z3116 108),Z7442,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5194 u26 26) u90 90),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u32 (R u12 Z1411 12) 32),Z6095,(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩,⟨(R u49 Z2510 49),Z6839,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7656,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5387 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6271,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2745 113),Z7033,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3761,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1057,(R (R Z5621 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2153,Z6546,Z2153,Z2153⟩,⟨Z2994,(R Z7237 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4813 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1197 32),(R Z5976 u88 88),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2348,(R (R Z6750 u82 82) u88 88),Z2348,Z2348⟩,⟨Z3177,(R Z7511 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5229 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1470 u31 31),Z6131,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2548 49),(R Z6887 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7739,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z757 79),Z5414,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6334,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2797,Z7080,Z2797,Z2797⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z941 u17 17),(R (R Z5477 u38 38) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2002 u40 40),(R Z6394 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),Z7120,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3832,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1087,(R (R Z5799 u38 38) u102 102),Z1087,Z1087⟩,⟨Z2180,Z6607,Z2180,Z2180⟩,⟨(R u127 Z3049 127),(R Z7308 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5074 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6036 u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2384,Z6781,Z2384,Z2384⟩,⟨Z3219,(R Z7545 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R Z694 u16 16),Z5315,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1509,(R (R Z6180 u82 82) u88 88),Z1509,Z1509⟩,⟨(R u113 Z2634 113),Z6930,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3660,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z970,(R (R Z5525 u26 26) u90 90),Z970,Z970⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6442,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u104 Z2899 104),(R Z7176 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z272 u38 38),Z3876,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5816 u38 38) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u108 Z2271 108),Z6695,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3100 108),(R Z7401 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z492,(R (R Z5160 u38 38) u102 102),Z492,Z492⟩,⟨Z1383,Z6066,Z1383,Z1383⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6814,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),Z7632,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z715,(R (R Z5343 u38 38) u102 102),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6219 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6972,Z2700,Z2700⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R (R Z5573 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z2130 u97 97),Z6495,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2958 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4781,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),Z5954,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2329,(R Z6731 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3128 63),Z7459,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5205,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6102 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2518 49),Z6848,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3262 127),Z7677,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5391,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6288,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R Z2774 u38 38),(R Z7041 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3495⟩⟩,⟨⟨⟨Z173,Z3765,Z173,Z173⟩,⟨(R Z1070 u81 81),Z5643,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u108 Z2163 108),Z6555,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3005,(R Z7242 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z353,(R (R Z4829 u38 38) u102 102),Z353,Z353⟩,⟨Z1201,Z5990,Z1201,Z1201⟩,⟨Z2354,(R Z6754 u82 82),Z2354,Z2354⟩,⟨Z3195,(R Z7516 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5238 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,Z6139,Z1480,Z1480⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6891,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨(R u127 Z3295 127),Z7755,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R Z5418 u26 26) u90 90),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z6346,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52)⟩,⟨(R Z2803 u102 102),(R Z7085 u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z5503,Z951,Z951⟩,⟨(R u104 Z2009 104),(R Z6399 u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2859,Z7127,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z3849,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1091,(R (R Z5803 u38 38) u102 102),Z1091,Z1091⟩,⟨(R Z2211 u44 44),Z6622,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3057 127),Z7333,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5102 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,Z6044,Z1355,Z1355⟩,⟨Z2393,Z6791,Z2393,Z2393⟩,⟨Z3223,(R Z7562 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z703,Z5324,Z703,Z703⟩,⟨(R u32 Z1516 32),(R Z6194 u82 82),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u116 Z2680 116),Z6944,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z975,(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),Z975,Z975⟩,⟨(R Z2105 u33 33),Z6455,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u49 Z2921 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨Z1129,Z5828,Z1129,Z1129⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6710,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u116 Z3108 116),(R Z7410 u88 88),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5164 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1390,Z6072,Z1390,Z1390⟩,⟨(R (R Z2477 u16 16) u44 44),Z6821,(R (R Z2477 u16 16) u44 44),(R (R Z2477 u16 16) u44 44)⟩,⟨(R u127 Z3249 127),Z7641,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z719,Z5351,Z719,Z719⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z6228 u82 82),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,⟨(R u113 Z2727 113),Z6981,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,(R (R Z5580 u26 26) u90 90),Z1037,Z1037⟩,⟨(R Z2135 u97 97),Z6520,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2968,(R Z7226 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4790 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1186,Z5960,Z1186,Z1186⟩,⟨Z2339,Z6737,Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z7500 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u12 Z567 12),Z5218,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6107,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2527 113),Z6859,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z7693,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),Z5399,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1773 36),Z6298,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2778 u38 38),(R Z7049 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3501⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3774,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1075 u81 81),(R (R Z5678 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2167,Z6566,Z2167,Z2167⟩,⟨(R Z3014 u90 90),(R Z7251 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4870 u38 38) u102 102),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1247,Z6007,Z1247,Z1247⟩,⟨Z2361,(R Z6762 u82 82),Z2361,Z2361⟩,⟨Z3201,(R Z7522 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5249 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,Z6155,Z1491,Z1491⟩,⟨(R u113 Z2573 113),Z6900,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3317,Z7768,Z3317,Z3317⟩⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R (R Z5426 u26 26) u90 90),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6359 u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u63 Z2808 63),(R Z7093 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R (R Z5513 u26 26) u90 90),Z961,Z961⟩,⟨(R u104 Z2064 104),Z6411,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2883 u40 40),Z7144,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1095,(R (R Z5807 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u108 Z2219 108),Z6658,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3068,Z7354,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5111 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1366 u31 31),Z6050,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2398 u102 102),(R Z6796 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3227,Z7577,Z3227,Z3227⟩⟩,⟨⟨Z707,(R (R Z5328 u26 26) u90 90),Z707,Z707⟩,⟨Z1546,(R Z6199 u82 82),Z1546,Z1546⟩,⟨(R u116 Z2688 116),(R Z6949 u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3399⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3697,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z982,(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),Z982,Z982⟩,⟨Z2110,Z6462,Z2110,Z2110⟩,⟨(R u113 Z2940 113),(R Z7193 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z290,Z4752,Z290,Z290⟩,⟨Z1142,Z5849,Z1142,Z1142⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6717 u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u116 Z3112 116),Z7432,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z512,Z5183,Z512,Z512⟩,⟨(R u32 Z1399 32),Z6086,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u104 Z2495 104),Z6828,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3253 127),Z7648,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z723,(R (R Z5383 u38 38) u102 102),Z723,Z723⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),Z6246,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩,⟨(R u113 Z2738 113),Z7007,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1048 u17 17),(R (R Z5589 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2143,Z6535,Z2143,Z2143⟩,⟨(R Z2987 u26 26),(R Z7230 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4797,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1192,Z5967,Z1192,Z1192⟩,⟨Z2343,Z6746,Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R Z7504 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z5223 u26 26) u90 90),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1464,Z6118,Z1464,Z1464⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6879,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3270 63),Z7721,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),Z5407,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z6311,Z1809,Z1809⟩,⟨Z2788,Z7067,Z2788,Z2788⟩,Z3519⟩⟩,⟨⟨⟨Z194,Z3816,Z194,Z194⟩,⟨Z1079,(R (R Z5790 u38 38) u102 102),Z1079,Z1079⟩,⟨Z2172,Z6579,Z2172,Z2172⟩,⟨Z3018,(R Z7263 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4874 u38 38) u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6023,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R Z2370 u38 38),Z6767,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3211,(R Z7529 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5280 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,Z6164,Z1495,Z1495⟩,⟨(R u49 Z2609 49),(R Z6906 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3323,Z7796,Z3323,Z3323⟩⟩,⟨⟨Z926,(R (R Z5434 u38 38) u102 102),Z926,Z926⟩,⟨(R Z1897 u33 33),(R Z6368 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2824 63),Z7106,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z938 u17 17),(R (R Z5473 u38 38) u102 102),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6386 u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2841 127),Z7117,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3829,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1084,(R (R Z5796 u38 38) u102 102),Z1084,Z1084⟩,⟨(R u108 Z2177 108),Z6596,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3036 63),(R Z7288 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z400 u88 88),Z5060,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6032,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2378,Z6778,Z2378,Z2378⟩,⟨Z3216,(R Z7538 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z689,Z5308,Z689,Z689⟩,⟨(R u32 Z1502 32),(R Z6176 u82 82),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6915 u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3342⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u81 81),(R (R Z5519 u26 26) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6426,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u116 (R u104 Z2891 104) 116),Z7169,(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨Z268,Z3873,Z268,Z268⟩,⟨Z1122,(R (R Z5813 u38 38) u102 102),Z1122,Z1122⟩,⟨Z2235,Z6668,Z2235,Z2235⟩,⟨(R (R Z3096 u44 44) u52 52),Z7369,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z459,(R (R Z5157 u38 38) u102 102),Z459,Z459⟩,⟨Z1376,Z6059,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6805 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z7611,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z712,(R (R Z5336 u26 26) u90 90),Z712,Z712⟩,⟨(R Z1551 u90 90),(R Z6210 u82 82),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6958 u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3706,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1006 116),(R (R Z5568 u26 26) u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2121,Z6487,Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4770 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1171,(R Z5899 u88 88),Z1171,Z1171⟩,⟨Z2326,Z6727,Z2326,Z2326⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7449,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u15 Z531 15),Z5195,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 (R u12 Z1413 12) 32),Z6096,(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩,⟨(R u49 Z2511 49),Z6840,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z7658,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5388 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6279,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2750,Z7036,Z2750,Z2750⟩,Z3489⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3762,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1058,(R (R Z5622 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2154,Z6547,Z2154,Z2154⟩,⟨Z2997,(R Z7238 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1198,Z5978,Z1198,Z1198⟩,⟨Z2349,(R Z6751 u82 82),Z2349,Z2349⟩,⟨Z3188,(R Z7512 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5231 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1471 u31 31),Z6134,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2549 49),Z6888,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),Z7740,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z786 79),Z5415,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6336,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2800 u102 102),Z7081,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,(R (R Z5478 u38 38) u102 102),Z948,Z948⟩,⟨(R u104 Z2004 104),(R Z6395 u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2850 127),Z7122,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1088,(R (R Z5800 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2182,Z6614,Z2182,Z2182⟩,⟨(R u127 Z3050 127),(R Z7310 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5079 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1287 u81 81),Z6040,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2386,Z6782,Z2386,Z2386⟩,⟨Z3220,(R Z7553 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5318 u38 38) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1510,(R Z6182 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2635 113),(R Z6932 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R (R Z5529 u26 26) u90 90),Z971,Z971⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨(R u116 (R u104 Z2902 104) 116),(R Z7177 u82 82),(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩⟩,⟨⟨(R Z273 u38 38),Z3878,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1126 u88 88),Z5818,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u108 Z2274 108),Z6696,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3101,(R Z7402 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z503,(R (R Z5161 u38 38) u102 102),Z503,Z503⟩,⟨Z1387,Z6068,Z1387,Z1387⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6817,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),Z7633,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z716,Z5345,Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),Z6973,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,(R (R Z5574 u26 26) u90 90),Z1025,Z1025⟩,⟨(R Z2131 u97 97),Z6510,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2961,(R (R Z7211 u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z4784,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z5955,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2330,Z6733,Z2330,Z2330⟩,⟨(R u63 Z3140 63),Z7460,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z5206,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6103 u82 82),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6852,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3263 127),Z7683,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5395,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6290,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2775,(R Z7042 u82 82),Z2775,Z2775⟩,Z3496⟩⟩,⟨⟨⟨Z179,Z3769,Z179,Z179⟩,⟨(R Z1071 u81 81),Z5647,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u108 Z2164 108),Z6556,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3008,(R Z7244 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z356,(R (R Z4840 u38 38) u102 102),Z356,Z356⟩,⟨(R u32 Z1202 32),Z5991,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2355,(R Z6755 u82 82),Z2355,Z2355⟩,⟨Z3196,(R Z7518 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),Z5240,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,Z6146,Z1481,Z1481⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6895,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨(R u127 Z3296 127),Z7758,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R (R Z5419 u26 26) u90 90),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z6350 u88 88),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R Z2804 u102 102),(R Z7087 u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,Z5504,Z952,Z952⟩,⟨(R u104 Z2010 104),Z6402,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2874,Z7131,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1092,(R (R Z5804 u38 38) u102 102),Z1092,Z1092⟩,⟨(R Z2214 u44 44),Z6623,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),Z7335,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5103 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R Z6046 u88 88),Z1356,Z1356⟩,⟨(R Z2395 u102 102),Z6792,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3224,(R Z7563 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z704,Z5325,Z704,Z704⟩,⟨Z1534,(R Z6195 u82 82),Z1534,Z1534⟩,⟨(R u116 Z2682 116),(R Z6946 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),Z976,Z976⟩,⟨(R Z2107 u33 33),Z6456,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2927 49),(R Z7190 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,⟨Z1130,Z5839,Z1130,Z1130⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6712,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3109 108),Z7422,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5173,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1392,Z6078,Z1392,Z1392⟩,⟨(R (R (R Z2479 u16 16) u40 40) u44 44),Z6823,(R (R (R Z2479 u16 16) u40 40) u44 44),(R (R (R Z2479 u16 16) u40 40) u44 44)⟩,⟨(R u127 Z3250 127),Z7642,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z720,Z5356,Z720,Z720⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z6230 u82 82),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2731 113),Z6990,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,(R (R Z5581 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2136,Z6526,Z2136,Z2136⟩,⟨Z2976,(R Z7227 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z320 15),Z4792,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1187 32),(R Z5962 u82 82),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2340,Z6739,Z2340,Z2340⟩,⟨(R u127 Z3154 127),(R Z7501 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u12 Z579 12),Z5219,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6110,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2530 113),Z6861,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),Z7695,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),Z5400,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1785,Z6302,Z1785,Z1785⟩,⟨(R Z2779 u38 38),(R Z7051 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3810,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1076,Z5688,Z1076,Z1076⟩,⟨Z2168,Z6568,Z2168,Z2168⟩,⟨(R Z3015 u90 90),(R Z7253 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4871 u38 38) u102 102),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1248,Z6008,Z1248,Z1248⟩,⟨Z2364,(R Z6763 u82 82),Z2364,Z2364⟩,⟨Z3208,(R Z7523 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5277 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,Z6156,Z1492,Z1492⟩,⟨(R u113 Z2575 113),(R Z6902 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,Z7783,Z3318,Z3318⟩⟩,⟨⟨Z917,(R (R Z5427 u26 26) u90 90),Z917,Z917⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6362 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u63 Z2811 63),(R Z7094 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z962,(R (R Z5514 u26 26) u90 90),Z962,Z962⟩,⟨(R u104 Z2065 104),Z6412,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2884 u40 40) u52 52),Z7150,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z1096,(R (R Z5808 u38 38) u102 102),Z1096,Z1096⟩,⟨(R u108 Z2223 108),Z6659,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3071,Z7358,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5112 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,Z6051,Z1369,Z1369⟩,⟨(R Z2400 u102 102),(R Z6798 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3228,Z7587,Z3228,Z3228⟩⟩,⟨⟨Z708,(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102),Z708,Z708⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6200 u82 82),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u116 Z2691 116),(R Z6950 u88 88),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3412⟩⟩,⟨⟨⟨Z88,Z3699,Z88,Z88⟩,⟨Z984,(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),Z984,Z984⟩,⟨Z2112,Z6470,Z2112,Z2112⟩,⟨(R u113 Z2943 113),(R Z7200 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z294,(R (R Z4754 u26 26) u90 90),Z294,Z294⟩,⟨(R Z1153 u31 31),Z5853,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2295,Z6719,Z2295,Z2295⟩,⟨(R u108 Z3113 108),Z7433,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5186,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u32 (R u12 Z1400 12) 32),Z6087,(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6835,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3254 127),Z7650,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5384 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z6254,Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z7023,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3464⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨Z1051,Z5591,Z1051,Z1051⟩,⟨Z2144,Z6536,Z2144,Z2144⟩,⟨(R Z2989 u26 26),(R Z7232 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4798,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1193 32),Z5970,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2344,Z6747,Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R Z7506 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1465,Z6122,Z1465,Z1465⟩,⟨Z2541,Z6880,Z2541,Z2541⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7729,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z752 79),Z5408,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1810,Z6316,Z1810,Z1810⟩,⟨Z2790,(R Z7068 u88 88),Z2790,Z2790⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3817,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1080,(R (R Z5791 u38 38) u102 102),Z1080,Z1080⟩,⟨(R u108 Z2173 108),Z6580,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3023 63),(R Z7270 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z390,(R (R Z4875 u38 38) u102 102),Z390,Z390⟩,⟨Z1273,Z6026,Z1273,Z1273⟩,⟨Z2371,Z6769,Z2371,Z2371⟩,⟨Z3212,(R Z7530 u88 88),Z3212,Z3212⟩⟩,⟨⟨Z669,(R (R Z5281 u38 38) u102 102),Z669,Z669⟩,⟨Z1496,Z6166,Z1496,Z1496⟩,⟨(R u49 Z2610 49),(R Z6907 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,Z7838,Z3324,Z3324⟩⟩,⟨⟨Z927,Z5436,Z927,Z927⟩,⟨Z1911,(R Z6370 u88 88),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z7107,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36526 ok36526)
