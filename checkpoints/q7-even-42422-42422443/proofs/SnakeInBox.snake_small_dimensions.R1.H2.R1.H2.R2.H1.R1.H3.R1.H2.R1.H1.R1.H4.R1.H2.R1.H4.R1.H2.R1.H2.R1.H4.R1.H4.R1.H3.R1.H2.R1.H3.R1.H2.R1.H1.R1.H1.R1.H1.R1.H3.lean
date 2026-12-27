import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37388 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2105567) (lf 9002920909869565952008) (lf 90117)) (node (lf 221207) (lf 15033172035) (lf 118759202062386) (lf 221207)) (node (lf 11658900734477227950108) (lf 105565196386356) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925351) (lf 1098983321566609416) (lf 1925351) (lf 1925351))) (node (node (lf 109960357789828) (lf 3277077) (lf 9002902897670079692812) (lf 109960357789828)) (node (lf 100617059360903) (lf 7600869285471334072336) (lf 118760544239686) (lf 100617059360903)) (node (lf 14564270217) (lf 136353267253326) (lf 14564270217) (lf 14564270217)) (node (lf 16846250187) (lf 1004413778584485924) (lf 16846250187) (lf 16846250187))) (node (node (lf 18143082815497) (lf 3375425) (lf 1098959680723976212) (lf 18143082815497)) (node (lf 92487031319406406334308386) (lf 927840484519739416) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438002440724053245970) (lf 136350985551956) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 14496292924) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159239) (lf 3309929) (lf 8117513238520078680100) (lf 12282159239)) (node (lf 101717107957911) (lf 8855247889082935050268) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 9298140900131284402234) (lf 1810525) (lf 1810525)) (node (lf 141303956283609) (lf 6789032397843495747592) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1089541) (lf 8658067521) (lf 6567707499954620760076) (lf 1089541)) (node (lf 1826967) (lf 9663873040) (lf 8117477220718175928376) (lf 1826967)) (node (lf 11806492703664705568800) (lf 12214501430) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876133) (lf 945832893937762316) (lf 1876133) (lf 1876133))) (node (node (lf 13624254603) (lf 3473695) (lf 9003001976861882023948) (lf 13624254603)) (node (lf 102815948431499) (lf 927820693310636048) (lf 1098997069891141706) (lf 102815948431499)) (node (lf 119860593516682) (lf 138553095848026) (lf 119860593516682) (lf 119860593516682)) (node (lf 7584211051) (lf 1004403883113906214) (lf 7584211051) (lf 7584211051))) (node (node (lf 1543675923) (lf 3260747) (lf 945837292856688660) (lf 1543675923)) (node (lf 33538930286643) (lf 105558753935384) (lf 33538930286643) (lf 33538930286643)) (node (lf 1531287651155091476) (lf 819754093328646196) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 139104664576181) (lf 122608834936902) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946378259) (lf 3178869) (lf 891803990382575654) (lf 1946378259)) (node (lf 66524279136309) (lf 9298059818845317169180) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 981894675969966152) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 7748299118475156291592) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1351813) (lf 17248821441) (lf 972867688861040652) (lf 1351813)) (node (lf 15100813469) (lf 702640712344371216) (lf 118760543928380) (lf 15100813469)) (node (lf 47833655336967) (lf 138550948364346) (lf 47833655336967) (lf 47833655336967)) (node (lf 15503777959) (lf 1004403881905946644) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797112474035109892) (lf 3195179) (lf 972868788909555732) (lf 9887797112474035109892)) (node (lf 11142328850567594852366) (lf 981870486713761816) (lf 120960775454812) (lf 11142328850567594852366)) (node (lf 13893198023) (lf 981883686356729908) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 1099000915765919782) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 3342675) (lf 6789203550022498926628) (lf 1220629)) (node (lf 33538661720085) (lf 1135039055815114776) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 7600959377255090946100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 118761350226002) (lf 7986896983) (lf 7986896983))) (node (node (lf 8043618171440365453450) (lf 3416479) (lf 1044926380263669798) (lf 8043618171440365453450)) (node (lf 136351858475188) (lf 9298167905236374257692) (lf 136351858475188) (lf 136351858475188)) (node (lf 794719) (lf 1117024657037197388) (lf 794719) (lf 794719)) (node (lf 68727732084797) (lf 6789167505832317108232) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 11208417415) (lf 3178761) (lf 7748461250260765179916) (lf 11208417415)) (node (lf 1315106069256880132) (lf 136349106503696) (lf 120953527566396) (lf 1315106069256880132)) (node (lf 1035945575865442438) (lf 131954818023496) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136904835899593) (lf 1044916484390510612) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301739535) (lf 3408183) (lf 828743699323617300) (lf 5301739535)) (node (lf 12953428113) (lf 15033171992) (lf 12953428113) (lf 12953428113)) (node (lf 16175079569) (lf 1116998272247857216) (lf 16175079569) (lf 16175079569)) (node (lf 1990771) (lf 122607895019576) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626117) (lf 3318163) (lf 118758262145060) (lf 99516339626117)) (node (lf 828761849185206420) (lf 138548935098396) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 104576584825608357357961242) (lf 9298122882434240004148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393833) (lf 14496399455) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86322065875085) (lf 113254932439064) (lf 97863783120946) (lf 86322065875085)) (node (lf 1126004372998078634) (lf 16912842876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17248821469) (lf 1004393985495842824) (lf 17248821469) (lf 17248821469)) (node (lf 1153060609606975708) (lf 909801896486076424) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 155659) (lf 2056415) (lf 9002956938666584981512) (lf 155659)) (node (lf 86441664369572614215221262) (lf 16912449571) (lf 9003001997752602951730) (lf 86441664369572614215221262)) (node (lf 516155) (lf 12080283700) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 1004384090159480844) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3408153) (lf 9002920912068589207564) (lf 1006739467)) (node (lf 1035927981531652258) (lf 9297978747454954586128) (lf 9003002008747719229510) (lf 1035927981531652258)) (node (lf 58829174317131) (lf 15033172052) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930667) (lf 122610043355172) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1224996691971768328) (lf 3506497) (lf 8117459186528457113620) (lf 1224996691971768328)) (node (lf 100617462112403) (lf 1080962874132037656) (lf 100617462112403) (lf 100617462112403)) (node (lf 133055538446547) (lf 1135039059036438640) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727597867123) (lf 14966161468) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13745439023113) (lf 3244397) (lf 1044953871812460580) (lf 13745439023113)) (node (lf 135802102669463) (lf 7084387479601361141788) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555816989) (lf 1116998268757835840) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641107641) (lf 7748263089678137262088) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1409392645) (lf 8657969249) (lf 7453151215494289850380) (lf 1409392645)) (node (lf 2214830105) (lf 900799095143333904) (lf 8117513249515194957880) (lf 2214830105)) (node (lf 581699) (lf 136351656640566) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1004423672578670604) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624369291) (lf 3195173) (lf 6567779561946705330196) (lf 13624369291)) (node (lf 6862972516324592599178) (lf 1008885487811330064) (lf 9003056054142271029322) (lf 6862972516324592599178)) (node (lf 59929625469003) (lf 136355548954736) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449960527) (lf 1004411579695415334) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570256915) (lf 3457357) (lf 1098997066267262996) (lf 5570256915)) (node (lf 33538661834789) (lf 109956800512024) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248573974) (lf 7379535397975390371892) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664461493) (lf 945866978798223434) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3959644179) (lf 3252619) (lf 8117459196424061763622) (lf 3959644179)) (node (lf 35737953542169) (lf 981870486714155036) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718491165) (lf 927851480038883400) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599027) (lf 666607518889443336) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617319431) (lf 3195139) (lf 9002749775282748817420) (lf 2617319431)) (node (lf 1008911880453062800) (lf 95667175669776) (lf 945866977925742652) (lf 1008911880453062800)) (node (lf 98530627489893313900199942) (lf 12885590080) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 1004411578487455764) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95118293082253) (lf 3359023) (lf 972870987932844052) (lf 95118293082253)) (node (lf 16040452267) (lf 1409048) (lf 134154915053676) (lf 16040452267)) (node (lf 13893165199) (lf 963870387358842934) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132323242088) (lf 122606955888682) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944596496389) (lf 3359063) (lf 7748434241857140441124) (lf 15944596496389)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136904298930377) (lf 98961684267060) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986667575) (lf 1044950569250971730) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025421) (lf 3539325) (lf 972878685990748202) (lf 33537051025421)) (node (lf 33539064487979) (lf 12215222326) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 1135043453861691476) (lf 1843423) (lf 1843423)) (node (lf 68727329366109) (lf 972875385174114312) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1122313) (lf 3326217) (lf 9002839847275296391180) (lf 1122313)) (node (lf 125906229502117) (lf 900814493138354192) (lf 134148204101692) (lf 125906229502117)) (node (lf 1646791) (lf 688204) (lf 1646791) (lf 1646791)) (node (lf 1080992019110461640) (lf 81371108990996) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956875) (lf 3522871) (lf 972878684514353172) (lf 9731956875)) (node (lf 105564794618000) (lf 98967589650456) (lf 105564794618000) (lf 105564794618000)) (node (lf 131956429406352) (lf 1080973873275338824) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852679219) (lf 118759604346936) (lf 7852679219) (lf 7852679219))) (node (node (lf 98966046916740) (lf 3473761) (lf 1098968476816998436) (lf 98966046916740)) (node (lf 1499191) (lf 94568469659676) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 837769591886659638) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926621024313) (lf 1044956066809110620) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 121506840682645) (lf 1409187) (lf 972886383109128242) (lf 121506840682645)) (node (lf 35738222026805) (lf 109962840309806) (lf 35738222026805) (lf 35738222026805)) (node (lf 9445746397716005191840) (lf 891787499385962504) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139105000128732) (lf 1044909887320457224) (lf 139105000128732) (lf 139105000128732))))) (node (node (node (node (lf 1138821) (lf 2023615) (lf 1098997065461956616) (lf 1138821)) (node (lf 1564833) (lf 1135006070465912884) (lf 990893079265771576) (lf 1564833)) (node (lf 1564859) (lf 131953475846196) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1004393985764278284) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885804043) (lf 3522841) (lf 945832894810177548) (lf 2885804043)) (node (lf 1400875) (lf 9150449830861283524624) (lf 972892981789605962) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 119861129461846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722662989) (lf 90167202013220) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9731940489) (lf 3211591) (lf 7748542319452104507412) (lf 9731940489)) (node (lf 102816619585683) (lf 100060658843672) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970954113170) (lf 9297969756748374245422) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528305913909) (lf 945864779774967878) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 31337759285257) (lf 3285391) (lf 990882085223497764) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 9297996768450533867548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605901) (lf 981890277923520576) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302812360888) (lf 630578721870413832) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10000343173) (lf 17249050865) (lf 8559955859918876213260) (lf 10000343173)) (node (lf 2214797329) (lf 1008885487810838544) (lf 1044953873154637880) (lf 2214797329)) (node (lf 1867976) (lf 12482871354) (lf 1867976) (lf 1867976)) (node (lf 16040927463) (lf 1098983321835044876) (lf 16040927463) (lf 16040927463))) (node (node (lf 42332338626571) (lf 3326245) (lf 7453223277486374420500) (lf 42332338626571)) (node (lf 8633913991695749628042) (lf 783712100156669976) (lf 118761349546066) (lf 8633913991695749628042)) (node (lf 1495254456089550922) (lf 900815594529030190) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 16175194343) (lf 1004418176765280294) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 3457359) (lf 9003056024455457079316) (lf 12013707411)) (node (lf 64324987412517) (lf 123151745384472) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 7379562419573154644020) (lf 135804250415303) (lf 135804250415303)) (node (lf 1117027414004498612) (lf 122610043666506) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10537361547) (lf 3449251) (lf 972888581327110182) (lf 10537361547)) (node (lf 11511308765289750364184) (lf 1008892084881096732) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 139103053766813) (lf 119852807913548) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315739) (lf 738665109706276872) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4764917767) (lf 3260675) (lf 8560036924712169029644) (lf 4764917767)) (node (lf 417827) (lf 105562780467216) (lf 118761349333052) (lf 417827)) (node (lf 118211393167559) (lf 131954281152576) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044900) (lf 945837291984273428) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 774698310208405636) (lf 3522863) (lf 801722101559345172) (lf 774698310208405636)) (node (lf 131403384971431) (lf 12482723864) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174932169) (lf 102266124730426) (lf 16174932169) (lf 16174932169)) (node (lf 1657395039200723048) (lf 118760075051058) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 46732801155093) (lf 3490135) (lf 801730900873592868) (lf 46732801155093)) (node (lf 134702591025331) (lf 10469605404) (lf 134702591025331) (lf 134702591025331)) (node (lf 136354006221000) (lf 1135006070465986612) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712130743) (lf 120960776134748) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 3441023) (lf 990885383758381098) (lf 51129237020685)) (node (lf 67623924949035) (lf 1409100) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 9298276029010826690656) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 9002812823478508863496) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13745036271621) (lf 3326221) (lf 76973062193164) (lf 13745036271621)) (node (lf 1026919682161262724) (lf 1135001673762045968) (lf 9002920943954426413126) (lf 1026919682161262724)) (node (lf 15638012103) (lf 16107044940) (lf 15638012103) (lf 15638012103)) (node (lf 8255283307) (lf 1004393987374891044) (lf 8255283307) (lf 8255283307))) (node (node (lf 11745222795) (lf 3391803) (lf 9002839851673342902292) (lf 11745222795)) (node (lf 131954281660560) (lf 123156845821976) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033618231379) (lf 117659287601228) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 1004423675531460664) (lf 8255332403) (lf 8255332403))) (node (node (lf 1677910035) (lf 3162467) (lf 9002902910864219226148) (lf 1677910035)) (node (lf 65424767508503) (lf 6715425576528734748700) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410684874907) (lf 7379562422871689527354) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872496543863466164280) (lf 1099005860212703295) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8117288054694580748428) (lf 12885426211) (lf 972888582132416562) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 117659421818926) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 118756383383560) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 972886380290555912) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1204359) (lf 2105473) (lf 1044909887589253128) (lf 1204359)) (node (lf 1564827) (lf 109956263641123) (lf 8117459206319666413624) (lf 1564827)) (node (lf 11806208975238779568160) (lf 105565330604086) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908965) (lf 122604942229516) (lf 1908965) (lf 1908965))) (node (node (lf 5033517067) (lf 3490077) (lf 118756651925516) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 900799095949033488) (lf 9002956974950468698186) (lf 10994736881380117200906)) (node (lf 129207314800843) (lf 138552827412566) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408012) (lf 860280998456541222) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10805715081) (lf 3375433) (lf 909808495837659156) (lf 10805715081)) (node (lf 8929043885775664726162) (lf 102260219002904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045589) (lf 9150449847353957941294) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434528969722038816768052) (lf 990900776048754758) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10330428896601853558792) (lf 3457393) (lf 1098968476817391652) (lf 10330428896601853558792)) (node (lf 9076653868811560468630) (lf 8043645193033766928412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 9298167925027583557696) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854496202495295672) (lf 6789068426640514777096) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 11074117765) (lf 17249018081) (lf 6567779557548658819084) (lf 11074117765)) (node (lf 6509830161) (lf 6641530507245635469328) (lf 990893080339775544) (lf 6509830161)) (node (lf 1867908) (lf 119859250413626) (lf 1867908) (lf 1867908)) (node (lf 16040911047) (lf 1004392886789505044) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3260711) (lf 8560027921910960783380) (lf 42333143965709)) (node (lf 95119165653132) (lf 85767007469592) (lf 1044950569519480914) (lf 95119165653132)) (node (lf 61028197556239) (lf 864790096044884020) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943791) (lf 1044940128051331110) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 3195219) (lf 972868789983297572) (lf 12013756563)) (node (lf 64325524332597) (lf 1117005965339246616) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061571270) (lf 8265006135112823734324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147507) (lf 1098989367538040895) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698111123) (lf 3187075) (lf 945847188461338662) (lf 14698111123)) (node (lf 136902151184567) (lf 8043744272225569259548) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135030266232520860) (lf 981902372551442508) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846119099) (lf 738665112927502344) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 972875385442549772) (lf 11208302727)) (node (lf 1466531) (lf 117657408552976) (lf 127557845188668) (lf 1466531)) (node (lf 1035945575865450695) (lf 113263120072776) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13282196226605860028488) (lf 122610043224084) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1171471) (lf 3309875) (lf 8117369114535909539860) (lf 1171471)) (node (lf 16174669997) (lf 13825064984) (lf 16174669997) (lf 16174669997)) (node (lf 16174932113) (lf 900825490133680192) (lf 16174932113) (lf 16174932113)) (node (lf 1974511) (lf 1098983324385181746) (lf 1974511) (lf 1974511))) (node (node (lf 83418980840614172431630340) (lf 3490139) (lf 972878685588095012) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 119857237147676) (lf 101716973625493) (lf 101716973625493)) (node (lf 67626072694859) (lf 981883680853753908) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781943) (lf 127557845901416) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 9664225296) (lf 9002839868166017318962) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 14631141466) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 666607518017028104) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852565098911132447113276) (lf 972878683709046792) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9740205143286557491204) (lf 3457297) (lf 972886380558991372) (lf 9740205143286557491204)) (node (lf 56628540203047) (lf 6862999522521609830416) (lf 945864780647383110) (lf 56628540203047)) (node (lf 15638143177) (lf 117661569302606) (lf 15638143177) (lf 15638143177)) (node (lf 8255266891) (lf 122606552842276) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892968591) (lf 3178813) (lf 118757188403220) (lf 13892968591)) (node (lf 63225610018867) (lf 819754091852234776) (lf 63225610018867) (lf 63225610018867)) (node (lf 50033618214931) (lf 113261241073742) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 1099000916973879352) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175955) (lf 3309923) (lf 8560199067492894195748) (lf 3691175955)) (node (lf 93696104730989123407855654) (lf 810733699934355484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191345281055680184474) (lf 102260219150394) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554777) (lf 134155384815724) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990879889489035404) (lf 622659) (lf 8560235103986494619698) (lf 990879889489035404)) (node (lf 68723839311901) (lf 136351119769646) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 1044909887320743944) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 7748542312855034740744) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 155653) (lf 2105535) (lf 972892977360420872) (lf 155653)) (node (lf 221199) (lf 16107044899) (lf 1098997068280528946) (lf 221199)) (node (lf 11658900736126696718364) (lf 109963242962996) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1990887) (lf 1098953083654496264) (lf 1990887) (lf 1990887))) (node (node (lf 109960827576454) (lf 3293461) (lf 7748542315054057996300) (lf 109960827576454)) (node (lf 127005875364007) (lf 810727103401459728) (lf 1098997069622706246) (lf 127005875364007)) (node (lf 128107668906121) (lf 138552290541646) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250155) (lf 945846088077295652) (lf 16846250155) (lf 16846250155))) (node (node (lf 1224988445433233416) (lf 3408193) (lf 7453376399873705295892) (lf 1224988445433233416)) (node (lf 92487031301390908245950482) (lf 98961684070424) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020455122562727954) (lf 1135026964408533082) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 14967046204) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642887) (lf 3342697) (lf 945846088949710884) (lf 14429642887)) (node (lf 135802102669491) (lf 9297969746852769595420) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555817045) (lf 9298167921729048674362) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956283577) (lf 630578718649188360) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 872488965) (lf 8658034801) (lf 6789068428839538032652) (lf 872488965)) (node (lf 1564815) (lf 810727101253746704) (lf 909828287046959160) (lf 1564815)) (node (lf 12953526433) (lf 117659958689846) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 118760074739724) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3490079) (lf 1044912086612508684) (lf 11476787339)) (node (lf 129205167038635) (lf 1008885487811264528) (lf 8560280153176907939914) (lf 129205167038635)) (node (lf 128656686538890) (lf 131956428636256) (lf 128656686538890) (lf 128656686538890)) (node (lf 7584211047) (lf 105014501015590) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 3293515) (lf 990910675210174484) (lf 1812111379)) (node (lf 31339638579237) (lf 981890277923356696) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 819754093865517108) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 1098987173548294214) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946378251) (lf 3277173) (lf 118758396362790) (lf 1946378251)) (node (lf 35737953558553) (lf 927827290380402716) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556749) (lf 1008916274136842312) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615675) (lf 972858892499451912) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1105927) (lf 9482761497348356702400) (lf 8117306059743079727116) (lf 1105927)) (node (lf 12953329809) (lf 8264843985735028801552) (lf 990900775847247932) (lf 12953329809)) (node (lf 47834057990151) (lf 109964048269376) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 122605479100436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797112474236461060) (lf 3244331) (lf 747678909252026388) (lf 9887797112474236461060)) (node (lf 11142328850567594819598) (lf 1008892084880637976) (lf 1098999269853921372) (lf 11142328850567594819598)) (node (lf 16040714443) (lf 1008905284121002036) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 1004411579963850794) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496403) (lf 3391829) (lf 801730897652367396) (lf 15944596496403)) (node (lf 64325524299813) (lf 11544002588) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709622509769) (lf 8855337974269622157364) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986896951) (lf 118761349439570) (lf 7986896951) (lf 7986896951))) (node (node (lf 1286173) (lf 3441021) (lf 9003056034351061729318) (lf 1286173)) (node (lf 136352328261814) (lf 9298275991627431346204) (lf 136352328261814) (lf 136352328261814)) (node (lf 778331) (lf 1135026961187029076) (lf 778331) (lf 778331)) (node (lf 68727732019261) (lf 972870987127537672) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13355901063) (lf 3211529) (lf 972878683977482252) (lf 13355901063)) (node (lf 10773348927598900822020) (lf 138548129792016) (lf 1098999263142838332) (lf 10773348927598900822020)) (node (lf 1646665) (lf 136352864600136) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 1044957719029415956) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3154239499) (lf 3424567) (lf 7305739396888977145876) (lf 3154239499)) (node (lf 16174817453) (lf 16107044888) (lf 16174817453) (lf 16174817453)) (node (lf 131956429406408) (lf 1135012670757371968) (lf 131956429406408) (lf 131956429406408)) (node (lf 7986913395) (lf 1004411580903374904) (lf 7986913395) (lf 7986913395))) (node (node (lf 810733704834072708) (lf 3375457) (lf 990882084149493796) (lf 810733704834072708)) (node (lf 1098979476296319140) (lf 810742501396086812) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825608357357895706) (lf 9298140896832749518900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295481) (lf 14967046252) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 121506572230805) (lf 113254932701208) (lf 1098976173398392882) (lf 121506572230805)) (node (lf 1126004372998078618) (lf 98967723868206) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101304993) (lf 860288693024784392) (lf 15101304993) (lf 15101304993)) (node (lf 140754468946164) (lf 945830694041911304) (lf 140754468946164) (lf 140754468946164))))) (node (node (node (node (lf 548883) (lf 2056383) (lf 990910674404868104) (lf 548883)) (node (lf 1319067) (lf 16912449603) (lf 9003056040948131495986) (lf 1319067)) (node (lf 516151) (lf 117659824472116) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 738667311078342668) (lf 7315726437) (lf 7315726437))) (node (node (lf 1812045835) (lf 3424537) (lf 972892977628856332) (lf 1812045835)) (node (lf 1035923583015338118) (lf 7379535378184181071888) (lf 1044943972449714246) (lf 1035923583015338118)) (node (lf 43435877294091) (lf 16107044948) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129722712141) (lf 990882084351082532) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731956877) (lf 3522881) (lf 8560181044298291658772) (lf 9731956877)) (node (lf 133602945179827) (lf 1116991671687872536) (lf 133602945179827) (lf 133602945179827)) (node (lf 119861130453138) (lf 1135043457082949752) (lf 119861130453138) (lf 119861130453138)) (node (lf 68727329415253) (lf 134155384815676) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31337759301653) (lf 3260781) (lf 118758262538276) (lf 31337759301653)) (node (lf 100617327796375) (lf 7379535384781250838556) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294605) (lf 1135012667535753280) (lf 51133398294605) (lf 51133398294605)) (node (lf 141303956054201) (lf 972854494452875272) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 2483134469) (lf 8657969217) (lf 7748299120674179547148) (lf 2483134469)) (node (lf 2214830097) (lf 927820693310210064) (lf 8560235107285029503032) (lf 2214830097)) (node (lf 614467) (lf 138550679928886) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1044912086343999500) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3227941) (lf 6789140490831622602772) (lf 13624500363)) (node (lf 8633913991695816810658) (lf 9298167898639304491024) (lf 1098989367538319434) (lf 8633913991695816810658)) (node (lf 51132458688525) (lf 138554572243056) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927727) (lf 909832139229970470) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570453523) (lf 3359055) (lf 8560280123490093989908) (lf 5570453523)) (node (lf 33538661834773) (lf 981894675969933336) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748167) (lf 837768491838160948) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982863588) (lf 1004418179181199434) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107127819) (lf 3375481) (lf 891803992932794406) (lf 6107127819)) (node (lf 66524816023605) (lf 1134992876326453276) (lf 66524816023605) (lf 66524816023605)) (node (lf 105181121531399715726983244) (lf 1135017065582329928) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599019) (lf 9002677715489687502856) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 7305658327697637818380) (lf 4764803079)) (node (lf 303139) (lf 98965710602256) (lf 118760812396604) (lf 303139)) (node (lf 98531217785703672605851654) (lf 117660629778496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 909832138022010900) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293049477) (lf 3440943) (lf 765693307761541140) (lf 95118293049477)) (node (lf 11745419407) (lf 11677319192) (lf 1044956067077619804) (lf 11745419407)) (node (lf 16040714383) (lf 1008906383632629814) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323242088) (lf 1004403883919212594) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 29139004497941) (lf 3408215) (lf 972875387053162532) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 102265050841116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1117015867454570696) (lf 963869282075770932) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130803) (lf 115455969452114) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143888187405) (lf 3359103) (lf 945849387484594218) (lf 18143888187405)) (node (lf 33539064422427) (lf 12483657786) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827035) (lf 9298167939321234718810) (lf 1827035) (lf 1827035)) (node (lf 68727329366077) (lf 8117369107938839773192) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13745036271623) (lf 3178765) (lf 945832893065166860) (lf 13745036271623)) (node (lf 810742502000967812) (lf 927836090902626320) (lf 7748542346939895201862) (lf 810742502000967812)) (node (lf 14564270279) (lf 14362001484) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664621465800) (lf 122605479493652) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9731956871) (lf 3178809) (lf 8117396136133673811988) (lf 9731956871)) (node (lf 131954281660588) (lf 105564659515416) (lf 131954281660588) (lf 131954281660588)) (node (lf 1080987069697294480) (lf 1117002670294368328) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986896979) (lf 118760075100216) (lf 7986896979) (lf 7986896979))) (node (node (lf 810733704834072708) (lf 3490145) (lf 972886382169604132) (lf 810733704834072708)) (node (lf 31339772796967) (lf 1008900885000749084) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 864791189114060854) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515496) (lf 122610311331932) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121506840682637) (lf 1409091) (lf 8117459203021131530290) (lf 121506840682637)) (node (lf 35738222026781) (lf 11677564974) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 1004411577682149384) (lf 843877) (lf 843877)) (node (lf 140754468896988) (lf 74774038937608) (lf 140754468896988) (lf 140754468896988))))) (node (node (node (node (lf 1204357) (lf 1958111) (lf 8560280116893024223240) (lf 1204357)) (node (lf 1826977) (lf 1135009369000796218) (lf 1098979471933276216) (lf 1826977)) (node (lf 1564855) (lf 136351522422836) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 1004396184787566604) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3375389) (lf 9002956940865608237068) (lf 5033287691)) (node (lf 58827831894059) (lf 9298023783451228373008) (lf 8117513259410799607882) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 123159664394326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930637) (lf 122606553235492) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731940489) (lf 3260743) (lf 972888580119150612) (lf 9731940489)) (node (lf 133603213598867) (lf 100061195714584) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045651) (lf 9297978763947629002798) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329169461) (lf 1004418178912763974) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84626873552489231146975240) (lf 3375473) (lf 9003001990056021557284) (lf 84626873552489231146975240)) (node (lf 9076653869361651925158) (lf 7379562406379015110684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398229021) (lf 1008911876090396736) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445854497302812229816) (lf 9002641686692668473352) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 11074084997) (lf 17249050849) (lf 666609717912698892) (lf 11074084997)) (node (lf 4362346521) (lf 1080943082922508304) (lf 118759604715576) (lf 4362346521)) (node (lf 1638532) (lf 113262180548666) (lf 1638532) (lf 1638532)) (node (lf 16577798375) (lf 1098955282677751820) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932939) (lf 3162407) (lf 7748371182666264117268) (lf 42333143932939)) (node (lf 11611234469) (lf 810733698323546136) (lf 1098997070428012626) (lf 11611234469)) (node (lf 1495245658989871116) (lf 927837192293302318) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16175194319) (lf 118760074952742) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 3490127) (lf 1098959680724369428) (lf 14161191059)) (node (lf 64324987412501) (lf 136347495530520) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441649815) (lf 864790089602433076) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980596) (lf 990902975072010314) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12550643867) (lf 3473785) (lf 8560199068592405823526) (lf 12550643867)) (node (lf 11511308769138242387992) (lf 1080949679992766492) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 139103322218653) (lf 123151745450060) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315707) (lf 7453223270889304653832) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 9002758782482003574796) (lf 4765048839)) (node (lf 1351843) (lf 109960827043856) (lf 1044950569250865212) (lf 1351843)) (node (lf 127008023060679) (lf 136352327729216) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 1004418175557320724) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 774704907479523466) (lf 3162419) (lf 7305712375291212873748) (lf 774704907479523466)) (node (lf 8781505959233624260750) (lf 12885426200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893181585) (lf 102266124795962) (lf 13893181585) (lf 13893181585)) (node (lf 1657395039200706664) (lf 122610043469874) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 46732801187861) (lf 3539287) (lf 9002812838871671652388) (lf 46732801187861)) (node (lf 99517816152213) (lf 113260167282716) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354476007624) (lf 927840484922605620) (lf 136354476007624) (lf 136354476007624)) (node (lf 16577880279) (lf 120960775348316) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569877) (lf 3506559) (lf 9003056036550084984874) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 13825835086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585337444088922204) (lf 105014501302310) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 114852675792889672658419772) (lf 828737102253850632) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 40133852274697) (lf 3375377) (lf 1098955282677465100) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 6641611572038928285712) (lf 972892981521170502) (lf 8412526040113556504708)) (node (lf 1777865) (lf 16643981388) (lf 1777865) (lf 1777865)) (node (lf 7315742795) (lf 765702102982148132) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706443) (lf 3440955) (lf 891794094777925652) (lf 13892706443)) (node (lf 131954281644176) (lf 138550008840216) (lf 131954281644176) (lf 131954281644176)) (node (lf 63227757764691) (lf 119858310889548) (lf 63227757764691) (lf 63227757764691)) (node (lf 7718199347) (lf 1044940129259290680) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677910023) (lf 3195235) (lf 7748542328248197529636) (lf 1677910023)) (node (lf 30239992635415) (lf 6862999529118679597084) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855771) (lf 864793388674187322) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259417144) (lf 1099005860212703327) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 990879889489084564) (lf 12885450816) (lf 8560199075189475590194) (lf 990879889489084564)) (node (lf 68723570860061) (lf 119858445107246) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 122610043125768) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 8117459179931387346952) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1204363) (lf 8658067577) (lf 9003056017858387312648) (lf 1204363)) (node (lf 1826971) (lf 109956800512035) (lf 9002902921859335503928) (lf 1826971)) (node (lf 11806492703664705601592) (lf 109963377180726) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241445) (lf 891789698409218060) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3522845) (lf 1098997065730392076) (lf 9597722763)) (node (lf 102816082665643) (lf 8043681215233716191248) (lf 990910678834053194) (lf 102816082665643)) (node (lf 120410416439435) (lf 123159932829786) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788191944845590604) (lf 860285396503117862) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1187977) (lf 3424585) (lf 9002920916466635718676) (lf 1187977)) (node (lf 8929061900174174208146) (lf 900825483422728216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1531287651155091538) (lf 8265069182209072152622) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 112434676543674628493180980) (lf 1004423676470984774) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10330428900450345598984) (lf 3482023) (lf 801731997163995174) (lf 10330428900450345598984)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 9298276011418640646208) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 666607515668217864) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1155205) (lf 17249018049) (lf 6789140486433576091660) (lf 1155205)) (node (lf 6510092321) (lf 7084252365015470014480) (lf 9003002001051137835064) (lf 6510092321)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 860278798225293332) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932933) (lf 3309863) (lf 738671709997269012) (lf 42333143932933)) (node (lf 1433647) (lf 927827290380009496) (lf 9003056058540317540434) (lf 1433647)) (node (lf 12322920488879339946054) (lf 98967589847092) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040911055) (lf 105014501408806) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 3227987) (lf 9002758795676143108132) (lf 14161240211)) (node (lf 31339638464533) (lf 123151745450008) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 9150449850652492824628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 1098989372571549770) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 3219847) (lf 1044953871946678310) (lf 12550627467)) (node (lf 136902151184565) (lf 8265105201110486532124) (lf 136902151184565) (lf 136902151184565)) (node (lf 1135030266232520860) (lf 1008926169741606988) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9298289549712696230074) (lf 9002749773083725561864) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 9002812825677532119052) (lf 13355786375)) (node (lf 1351717) (lf 119856431841296) (lf 14496399420) (lf 1351717)) (node (lf 963883583378350214) (lf 13422461000) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 136905372803303) (lf 990873288258060308) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140973579) (lf 3326259) (lf 8560090972305744085012) (lf 1140973579)) (node (lf 12953444497) (lf 688152) (lf 12953444497) (lf 12953444497)) (node (lf 16175079625) (lf 105564659679296) (lf 16175079625) (lf 16175079625)) (node (lf 17248952553) (lf 1098976173398679602) (lf 17248952553) (lf 17248952553))) (node (node (lf 83418980840616371454885892) (lf 3277149) (lf 9002839860469435924516) (lf 83418980840616371454885892)) (node (lf 134702591025317) (lf 123155772080156) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033349713947) (lf 1008905279020630068) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 127557845188703) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 286744) (lf 118759201669170) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 15033794656) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585337444088922144) (lf 738665112055087112) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 114852675792886373586534460) (lf 8117396129536604045320) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9740205143287027277828) (lf 3490065) (lf 8117459182130410602508) (lf 9740205143287027277828)) (node (lf 10847144907794593103878) (lf 7084360451406527102992) (lf 9002956972751445442630) (lf 10847144907794593103878)) (node (lf 14564270217) (lf 119860592590926) (lf 14564270217) (lf 14564270217)) (node (lf 7181262891) (lf 891802892548751396) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600842263877932630150) (lf 3244349) (lf 990873288056471572) (lf 7600842263877932630150)) (node (lf 32439284424723) (lf 864790088797028376) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026183699) (lf 119858310889556) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443662515) (lf 122608834625596) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 3342691) (lf 909817291930681380) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 7600869292068403839004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1116994970222952506) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554745) (lf 5460866824533992112136) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270363) (lf 14362001443) (lf 945853785531105330) (lf 270363)) (node (lf 68723570810909) (lf 138550143057966) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 74774039224328) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 972888579313844232) (lf 2105595) (lf 2105595)))))) (node (node (node (node (node (lf 90119) (lf 2056439) (lf 8117513223126915891208) (lf 90119)) (node (lf 188431) (lf 16107044931) (lf 8560280139982768406578) (lf 188431)) (node (lf 1564735) (lf 12080218164) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1099000913752653832) (lf 1990891) (lf 1990891))) (node (node (lf 109960827576452) (lf 3326229) (lf 972888579582279692) (lf 109960827576452)) (node (lf 127005875298439) (lf 8043591143241168617488) (lf 8560280150977884684358) (lf 127005875298439)) (node (lf 1663051) (lf 14362001492) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 118760074936356) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224996691971784716) (lf 3440961) (lf 7748524305053594992660) (lf 1224996691971784716)) (node (lf 92487031319405306755432466) (lf 981883680853491736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020456222074355730) (lf 1117015864433901664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 122610311200828) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 3178861) (lf 9002956954059747770404) (lf 14429905047)) (node (lf 101717107859607) (lf 7084369465202851627036) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817037) (lf 9298059838636526469184) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641238745) (lf 7305541231908302716936) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1409359877) (lf 8658034785) (lf 666609714691473420) (lf 1409359877)) (node (lf 1826959) (lf 837748699420622864) (lf 9002920936257845018680) (lf 1826959)) (node (lf 17248559289) (lf 123157516910646) (lf 17248559289) (lf 17248559289)) (node (lf 7449944167) (lf 118756651819020) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3522847) (lf 9003056020057410568204) (lf 13624270987)) (node (lf 129205167055019) (lf 1116971880478769168) (lf 9003002010946742485066) (lf 129205167055019)) (node (lf 128657491845258) (lf 136354475212896) (lf 128657491845258) (lf 128657491845258)) (node (lf 7584211023) (lf 122606687060006) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 3342667) (lf 1044953870738718740) (lf 3422724115)) (node (lf 31339638579221) (lf 1008911876090232856) (lf 31339638579221) (lf 31339638579221)) (node (lf 12617996332616565440534) (lf 9150404814656219037748) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028021) (lf 1098987168514957382) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3959660571) (lf 3309941) (lf 990883183661121574) (lf 3959660571)) (node (lf 66524816023607) (lf 85767544733724) (lf 66524816023607) (lf 66524816023607)) (node (lf 51132995575837) (lf 1117002666804346952) (lf 51132995575837) (lf 51132995575837)) (node (lf 8255332411) (lf 8117233999950018412552) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1006706695) (lf 3162371) (lf 8560027917512914272268) (lf 1006706695)) (node (lf 15100813457) (lf 9297861653864642740240) (lf 1044943972181000252) (lf 15100813457)) (node (lf 56630687883271) (lf 12885524544) (lf 56630687883271) (lf 56630687883271)) (node (lf 1908841) (lf 891817739512496148) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720907) (lf 3260715) (lf 9002758786880050085908) (lf 86321394720907)) (node (lf 11745452199) (lf 1080949679992307736) (lf 127557845221480) (lf 11745452199)) (node (lf 13893197967) (lf 1135006073687605300) (lf 13893197967) (lf 13893197967)) (node (lf 62129856946281) (lf 118760074985514) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46730922074131) (lf 3424597) (lf 7305712384087305895972) (lf 46730922074131)) (node (lf 64325524299797) (lf 95667980976156) (lf 64325524299797) (lf 64325524299797)) (node (lf 136904298930391) (lf 9298059832039456702516) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798679) (lf 122610043732050) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 3473789) (lf 972875387455815722) (lf 15944730714125)) (node (lf 136352328261812) (lf 11678351406) (lf 136352328261812) (lf 136352328261812)) (node (lf 778327) (lf 1117015860944044116) (lf 778327) (lf 778327)) (node (lf 70926889558125) (lf 7453286321284087955464) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13356032135) (lf 3227913) (lf 8117396131735627300876) (lf 13356032135)) (node (lf 10773348927598900822020) (lf 810742500590780432) (lf 127550597431356) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 138551887888456) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 81371108728852) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3154239495) (lf 3473719) (lf 7453313349478921994260) (lf 3154239495)) (node (lf 16174653585) (lf 16643981336) (lf 16174653585) (lf 16174653585)) (node (lf 123159128375440) (lf 109962706124872) (lf 123159128375440) (lf 123159128375440)) (node (lf 8255348851) (lf 1004413779926663224) (lf 8255348851) (lf 8255348851))) (node (node (lf 85771907383428) (lf 3408225) (lf 1044925280483246116) (lf 85771907383428)) (node (lf 1098977826827436180) (lf 837764099160358940) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510733439179) (lf 9298167918430513791028) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926621122665) (lf 134154915668084) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121506572230797) (lf 10469531676) (lf 7453376416366379712562) (lf 121506572230797)) (node (lf 1126004372998013082) (lf 100067235512366) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17248821465) (lf 74773166522376) (lf 17248821465) (lf 17248821465)) (node (lf 1153060609606975708) (lf 118756383096840) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023663) (lf 1044953869933412360) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 98961147199523) (lf 1098976173398786098) (lf 1319063)) (node (lf 516143) (lf 119858847760436) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1004392886252634124) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885787659) (lf 3473689) (lf 8117513225325939146764) (lf 2885787659)) (node (lf 1035927981061849222) (lf 864770298930003984) (lf 9003056051943247773766) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 16643981396) (lf 58829979623499) (lf 58829979623499)) (node (lf 68726792478797) (lf 1044925280483532836) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956873) (lf 3547567) (lf 891794097328144404) (lf 9731956873)) (node (lf 102816485367955) (lf 1135006070465789976) (lf 102816485367955) (lf 102816485367955)) (node (lf 133055269986450) (lf 7084360467899201519662) (lf 133055269986450) (lf 133055269986450)) (node (lf 68727597867093) (lf 909835982755938374) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759301641) (lf 3309933) (lf 1098997067341004836) (lf 31337759301641)) (node (lf 135801968418983) (lf 837755297698627612) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 927847081992372288) (lf 68725718605909) (lf 68725718605909)) (node (lf 136904835801273) (lf 8117197971152999383048) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2483200005) (lf 8657838145) (lf 972858892767887372) (lf 2483200005)) (node (lf 4362346525) (lf 79170474541072) (lf 9002956965054864048184) (lf 4362346525)) (node (lf 680003) (lf 105565599039546) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 122604942622732) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3260709) (lf 738671706776043540) (lf 1155085)) (node (lf 8633859947400709554314) (lf 10469212184) (lf 990910679370924114) (lf 8633859947400709554314)) (node (lf 59928551710733) (lf 138555109113976) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 1004413778718703654) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 3408207) (lf 990873289130475540) (lf 10134659219)) (node (lf 64325524299827) (lf 1135017065582231576) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804250415315) (lf 837768492375031860) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040563618513076) (lf 118760813355082) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6107389979) (lf 3408249) (lf 9002902911963730853926) (lf 6107389979)) (node (lf 66524279119897) (lf 927827290783072284) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218715) (lf 981897974504865868) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 6567779555349635563528) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2617368583) (lf 3227907) (lf 972868788372684812) (lf 2617368583)) (node (lf 319523) (lf 100065222246416) (lf 1044946171204288572) (lf 319523)) (node (lf 98531217821732469624815622) (lf 119859653066816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 909808494965243924) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6346382602072256233604) (lf 3457327) (lf 9002776801278559600660) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 12080021528) (lf 1098999263142969436) (lf 16040452263)) (node (lf 8781650092016033906830) (lf 1135007173199233078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171752) (lf 122607492366386) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 46731190542357) (lf 3424599) (lf 8117369123332002562084) (lf 46731190542357)) (node (lf 101716973740197) (lf 105563585773596) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687688) (lf 981883680853688372) (lf 123159866687688) (lf 123159866687688)) (node (lf 16712130791) (lf 122609640243282) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477269) (lf 3383707) (lf 990910676686569514) (lf 33537319477269)) (node (lf 67624059232299) (lf 12886310976) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827031) (lf 9298276025712291807322) (lf 1827031) (lf 1827031)) (node (lf 68727329235005) (lf 8560090965708674318344) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 40133315338247) (lf 3244301) (lf 118756651532300) (lf 40133315338247)) (node (lf 1026919682631049378) (lf 94567664353296) (lf 972888583474593862) (lf 1026919682631049378)) (node (lf 13490512009) (lf 14630469708) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621449416) (lf 1099000914557960212) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11745239183) (lf 3277113) (lf 8560117993903508357140) (lf 11745239183)) (node (lf 131953073684624) (lf 109962706092056) (lf 131953073684624) (lf 131953073684624)) (node (lf 131956429357200) (lf 1135017068803883080) (lf 131956429357200) (lf 131956429357200)) (node (lf 7986896947) (lf 122610043519032) (lf 7986896947) (lf 7986896947))) (node (node (lf 98966516703364) (lf 3514795) (lf 8117459195324550135844) (lf 98966516703364)) (node (lf 31339772698647) (lf 1135001674567352348) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 9150449851752004452406) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950943288) (lf 1099000919389798492) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572181645) (lf 12080930868) (lf 9002902918560800620594) (lf 121506572181645)) (node (lf 68723839311931) (lf 113261375242286) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 909801897895477256) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 1098953083654209544) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1335429) (lf 1958079) (lf 990866692060708872) (lf 1335429)) (node (lf 1269911) (lf 105558753935395) (lf 7748524324844804292664) (lf 1269911)) (node (lf 1564847) (lf 138550545711156) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 1004400582834143244) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885902347) (lf 3391773) (lf 990910674673303564) (lf 2885902347)) (node (lf 10994736881380318601250) (lf 900799095412162576) (lf 8560235117180634153034) (lf 10994736881380318601250)) (node (lf 99740291233316286277107722) (lf 131955757547606) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408036) (lf 1098968476817285156) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10805715085) (lf 3293511) (lf 8117477200926966628372) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 1116992771199516696) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995624981) (lf 837765193840148526) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 118760544133190) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10330320810210796666888) (lf 3408241) (lf 1044925280752042020) (lf 10330320810210796666888)) (node (lf 9076653869361651925142) (lf 864776895462899740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 9150566950839874437184) (lf 68725718605853) (lf 68725718605853)) (node (lf 9187586568371679461560) (lf 6051198663690790535176) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1122437) (lf 17249050817) (lf 9002677717688710758412) (lf 1122437)) (node (lf 6509830169) (lf 1116971880478343184) (lf 1098997068683182136) (lf 6509830169)) (node (lf 15302459524) (lf 12482936890) (lf 15302459524) (lf 15302459524)) (node (lf 15638257863) (lf 1099000914021089292) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559941) (lf 3211559) (lf 972867689397911572) (lf 15944059559941)) (node (lf 11611234445) (lf 837755296490422296) (lf 8560280157574954451026) (lf 11611234445)) (node (lf 1495254456089550860) (lf 819754099771097140) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 16175194287) (lf 122610043371558) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 3539279) (lf 747687702123823140) (lf 12013723795)) (node (lf 33538930286629) (lf 1008919572671741976) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 7600923348458071916596) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135043461982748852) (lf 1044946171204460618) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14698127515) (lf 3506553) (lf 9002920926362240368678) (lf 14698127515)) (node (lf 106115288719541) (lf 1116978477548601372) (lf 106115288719541) (lf 106115288719541)) (node (lf 138553499295962) (lf 136347495596108) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846250203) (lf 972867688592605192) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 972870987395973132) (lf 9597689991)) (node (lf 1368227) (lf 9664299024) (lf 115455969345596) (lf 1368227)) (node (lf 118210990497927) (lf 138551351017536) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 118760074805268) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 774704907278172292) (lf 3227955) (lf 7453286327881157722132) (lf 774704907278172292)) (node (lf 12953444525) (lf 13422362648) (lf 12953444525) (lf 12953444525)) (node (lf 16175079631) (lf 1008908582655885370) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 122607492759602) (lf 16175194345) (lf 16175194345))) (node (node (lf 83417800140907063963435012) (lf 3359067) (lf 828752495416639524) (lf 83417800140907063963435012)) (node (lf 134702322573477) (lf 10469670940) (lf 134702322573477) (lf 134702322573477)) (node (lf 1794139) (lf 8855364995867386429492) (lf 1794139) (lf 1794139)) (node (lf 16577880247) (lf 122610312216668) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569869) (lf 3539327) (lf 828760191998033970) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 1409108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401457348640) (lf 630578720997998600) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 114852675792889672658288700) (lf 7453313342881852227592) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9739988966106397196292) (lf 3408145) (lf 7453376395475658784780) (lf 9739988966106397196292)) (node (lf 1368103) (lf 7379481334988652527632) (lf 8117513257211776352326) (lf 1368103)) (node (lf 1908937) (lf 16912449612) (lf 1908937) (lf 1908937)) (node (lf 7315742763) (lf 1004400584444756004) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222791) (lf 3506491) (lf 909808493555843092) (lf 11745222791)) (node (lf 1466419) (lf 810743593928343576) (lf 1466419) (lf 1466419)) (node (lf 63228026200147) (lf 136350985551948) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577896691) (lf 122607895412792) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192343) (lf 3228003) (lf 972888581192892452) (lf 3691192343)) (node (lf 65424633258023) (lf 7084360458003596869660) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407790235) (lf 9150449853951027707962) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528070710125199416) (lf 134153237332076) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 990879889489084556) (lf 13422362659) (lf 9002920932959310135346) (lf 990879889489084556)) (node (lf 35738221977629) (lf 123156980039726) (lf 35738221977629) (lf 35738221977629)) (node (lf 876611) (lf 990866690986729480) (lf 876611) (lf 876611)) (node (lf 1007727) (lf 891787500258377736) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1335443) (lf 8658067569) (lf 1098953083654602760) (lf 1335443)) (node (lf 1237135) (lf 5637767203) (lf 7748542339243313807416) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 12214435894) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007269) (lf 1004411577950584844) (lf 2007269) (lf 2007269))) (node (node (lf 10403029131) (lf 3359007) (lf 8560280119092047478796) (lf 10403029131)) (node (lf 96218878664843) (lf 9150485859658302554128) (lf 1044953874362597450) (lf 96218878664843)) (node (lf 129206509461643) (lf 131956025983066) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314358860) (lf 1004400584578973734) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1319057) (lf 3162443) (lf 972892978165727252) (lf 1319057)) (node (lf 8929061901273685835922) (lf 105558217064472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1531274456545771540) (lf 9150512897748741242926) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 139104933028083) (lf 1044943972181205062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345582600) (lf 3506545) (lf 9002812839971183280166) (lf 10330428900450345582600)) (node (lf 35737953558581) (lf 9150449837458353291292) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057741) (lf 927851479636213832) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615731) (lf 7305577260705321746440) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 11074183301) (lf 17248952545) (lf 738667308729532428) (lf 11074183301)) (node (lf 10805813393) (lf 7379400270195359711248) (lf 1044936275868319800) (lf 10805813393)) (node (lf 47834058006599) (lf 131953878499386) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 1004400583371014164) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887580933094851559428) (lf 3326247) (lf 9002749779680795328532) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 85767544340504) (lf 1098993765584830546) (lf 25841409253391)) (node (lf 12322920488879339945998) (lf 98967589912628) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 122606687453222) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 3277139) (lf 972870989006585892) (lf 14161436819)) (node (lf 64325255864357) (lf 136347495596056) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 9298023803242437673012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 1098989367538212938) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 3375485) (lf 118758396756006) (lf 14698111115)) (node (lf 105565532897460) (lf 9298140883638609985564) (lf 105565532897460) (lf 105565532897460)) (node (lf 138553297944732) (lf 1135026961187029068) (lf 138553297944732) (lf 138553297944732)) (node (lf 2072701) (lf 972868788104249352) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 828739301277106188) (lf 11208351879)) (node (lf 1315079680977813508) (lf 123154966773776) (lf 134154915053628) (lf 1315079680977813508)) (node (lf 1035941177416278150) (lf 117661166649416) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835915977) (lf 1004423673115541524) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140973575) (lf 3424565) (lf 801722104780570644) (lf 1140973575)) (node (lf 16174817455) (lf 14362001432) (lf 16174817455) (lf 16174817455)) (node (lf 15101141137) (lf 1008911881190768704) (lf 15101141137) (lf 15101141137)) (node (lf 1974505) (lf 1099000916571226162) (lf 1974505) (lf 1974505))) (node (node (lf 83418980840616371656237060) (lf 3293533) (lf 891802890870947876) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 131951865233436) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357961290) (lf 1080962874132299828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9150697582724241866934) (lf 127558315868264) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663780156267462668) (lf 548888) (lf 990889780730888242) (lf 85837127663780156267462668)) (node (lf 138001260044443) (lf 16107536496) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101305049) (lf 1004392885984198664) (lf 15101305049) (lf 15101305049)) (node (lf 139105067245789) (lf 828737105475076104) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 79174032212100) (lf 3522833) (lf 8560181039900245147660) (lf 79174032212100)) (node (lf 10847144912192639614982) (lf 7379508356586416799760) (lf 990910678565617734) (lf 10847144912192639614982)) (node (lf 15638012041) (lf 123159127523406) (lf 15638012041) (lf 15638012041)) (node (lf 16040943819) (lf 1004411579561197604) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3277117) (lf 1044916484390223892) (lf 1187857)) (node (lf 63225878437907) (lf 900818886352863256) (lf 63225878437907) (lf 63225878437907)) (node (lf 102158438020456222141603906) (lf 123156845822036) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 122609103093820) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 3178857) (lf 9002920925262728740900) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 810733700471226396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 1135009369000869946) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775325369) (lf 6051162634893771505672) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270359) (lf 14362001475) (lf 990910677223440434) (lf 270359)) (node (lf 11658630518499585720348) (lf 100067638165556) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990885) (lf 122604674187272) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 8560199052099731406856) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 155655) (lf 2056431) (lf 945830695786921992) (lf 155655)) (node (lf 516111) (lf 16644333688) (lf 990889781804892210) (lf 516111)) (node (lf 532543) (lf 113261777895476) (lf 532543) (lf 532543)) (node (lf 1089999768121016482) (lf 666609717040283660) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 1138699) (lf 3375385) (lf 8560199054298754662412) (lf 1138699)) (node (lf 819750800901554310) (lf 9297969740255699828752) (lf 990900776921169990) (lf 819750800901554310)) (node (lf 50033081294923) (lf 14630469716) (lf 50033081294923) (lf 50033081294923)) (node (lf 1126030764498567338) (lf 118758262431780) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1224996691971784712) (lf 3473729) (lf 972886381095862292) (lf 1224996691971784712)) (node (lf 102816619602099) (lf 1008905279020367896) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605361344659) (lf 1135030262943416416) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 127550328660028) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 3195245) (lf 990910676283916324) (lf 963870385950048390)) (node (lf 135802102669479) (lf 819740899725983772) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 105558754033728) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238713) (lf 7453115184498247565320) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483101701) (lf 8658034753) (lf 7305577262904345001996) (lf 2483101701)) (node (lf 8191210140627507527822) (lf 864770297587499024) (lf 972892980581646392) (lf 8191210140627507527822)) (node (lf 1153027620231119008) (lf 131953610063926) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986815079) (lf 122610043158540) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476885643) (lf 3178789) (lf 1098955282677858316) (lf 11476885643)) (node (lf 129204361715851) (lf 1134986279256686608) (lf 1044946171472969802) (lf 129204361715851)) (node (lf 1053962173398212746) (lf 138553498501216) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584210991) (lf 891817740720455718) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 3391821) (lf 118757188796436) (lf 5570207763)) (node (lf 64325255864371) (lf 1116998268757737496) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672278) (lf 9297978767246163886132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641205941) (lf 1099000917913403462) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6107144219) (lf 3342709) (lf 972886382303821862) (lf 6107144219)) (node (lf 66524279136281) (lf 963856087936237596) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 1135017065582264392) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255135803) (lf 8559955857719852957704) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 738667311950757900) (lf 1543577607)) (node (lf 15101075617) (lf 11543904272) (lf 1098987168514752572) (lf 15101075617)) (node (lf 98531217821735768226848834) (lf 113262583201856) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642343) (lf 891794096455729172) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293049483) (lf 3309867) (lf 6789167512429386874900) (lf 95118293049483)) (node (lf 11745452175) (lf 1116978477548142616) (lf 1099005866923688040) (lf 11745452175)) (node (lf 16040714439) (lf 100067101540406) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186217) (lf 122610043404330) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46731190509587) (lf 3539285) (lf 7453286336677250744356) (lf 46731190509587)) (node (lf 64324987297813) (lf 98966515908636) (lf 64324987297813) (lf 64324987297813)) (node (lf 136903762043081) (lf 927840484519936052) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798647) (lf 990907373118521426) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537051025429) (lf 3506557) (lf 9002812842170206535722) (lf 33537051025429)) (node (lf 1531963) (lf 12081004596) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1135030259721961556) (lf 778319) (lf 778319)) (node (lf 70926889492541) (lf 7748434226463977652232) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 828739304498331660) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 864785696119324688) (lf 1099005860212703292) (lf 99517413499013)) (node (lf 180326886875206) (lf 13825065036) (lf 180326886875206) (lf 180326886875206)) (node (lf 1117024664621465828) (lf 105013293449236) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301985295) (lf 3506487) (lf 7748461254658811691028) (lf 5301985295)) (node (lf 16174817425) (lf 16912449560) (lf 16174817425) (lf 16174817425)) (node (lf 131955221397648) (lf 1008916279237279816) (lf 131955221397648) (lf 131955221397648)) (node (lf 7852679251) (lf 1004418177973239864) (lf 7852679251) (lf 7852679251))) (node (node (lf 98966516703378) (lf 3440993) (lf 90167201726500) (lf 98966516703378)) (node (lf 1098979476296204436) (lf 864785696924631068) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 138003542139091) (lf 9298239976024551850036) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077753) (lf 134155385634932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88521223348365) (lf 1409059) (lf 7748524321546269409330) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 105564793733166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272225) (lf 122604673794056) (lf 15101272225) (lf 15101272225)) (node (lf 140754468946140) (lf 990866690986704904) (lf 140754468946140) (lf 140754468946140))))) (node (node (node (node (lf 1106053) (lf 2023647) (lf 118756383490056) (lf 1106053)) (node (lf 1319055) (lf 98961147322420) (lf 118759604322360) (lf 1319055)) (node (lf 1581247) (lf 123157382692916) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 860278797688422412) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033271307) (lf 3490073) (lf 8560235083095773691916) (lf 5033271307)) (node (lf 8486322024707295297670) (lf 8265006115321614434320) (lf 1098987168515063878) (lf 8486322024707295297670)) (node (lf 50032947060747) (lf 16912449620) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930661) (lf 90167201751076) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187983) (lf 3162439) (lf 9002902902068126203924) (lf 1187983)) (node (lf 133603213615283) (lf 864791188308672536) (lf 133603213615283) (lf 133603213615283)) (node (lf 133055538421906) (lf 810743595539005486) (lf 133055538421906) (lf 133055538421906)) (node (lf 68727597867061) (lf 1004413780866187334) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 18143619751945) (lf 3342701) (lf 8560280132286187012132) (lf 18143619751945)) (node (lf 135801968320663) (lf 837755298235498524) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294557) (lf 9150512907644345892928) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854497302812360920) (lf 8559919828922833928200) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 9463472261) (lf 17249050873) (lf 8117234002149041668108) (lf 9463472261)) (node (lf 6509830173) (lf 981863889643962384) (lf 990910677626093624) (lf 6509830173)) (node (lf 15369576581) (lf 109963645616186) (lf 15369576581) (lf 15369576581)) (node (lf 6912794663) (lf 1098955282677489676) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559947) (lf 3309861) (lf 7305649324896429572116) (lf 15944059559947)) (node (lf 8633913990596238000266) (lf 94568469200920) (lf 1044953874899468370) (lf 8633913990596238000266)) (node (lf 59929625468941) (lf 810743601981456430) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 945860936248999974) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403094675) (lf 3440975) (lf 1044916484659019796) (lf 10403094675)) (node (lf 29140480991253) (lf 5637767192) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 9297996781644673400884) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982863540) (lf 118760812568650) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10537361555) (lf 3424633) (lf 7748542329347709157414) (lf 10537361555)) (node (lf 66524816023577) (lf 981870486714220572) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890977949) (lf 1117005965339246668) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980598971) (lf 6789140484234552836104) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 8117315066942334484492) (lf 4764852231)) (node (lf 352291) (lf 102264245534736) (lf 1098989367538040892) (lf 352291)) (node (lf 98531217821735768159698950) (lf 123158187999296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 1004413777510744084) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 702640716170477700) (lf 3506479) (lf 6789203541226405904404) (lf 702640716170477700)) (node (lf 96218744414351) (lf 12214255640) (lf 1099005860212736104) (lf 96218744414351)) (node (lf 15101190345) (lf 864793394579767354) (lf 15101190345) (lf 15101190345)) (node (lf 1657395039200723052) (lf 1004411580500721714) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 46730922074117) (lf 3473751) (lf 8560090981101837107236) (lf 46730922074117)) (node (lf 101716973740181) (lf 109961632350236) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354476007638) (lf 1008905279020564532) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130775) (lf 1099000918718709842) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 3408255) (lf 1044953872215113770) (lf 33537050976269)) (node (lf 32439015923739) (lf 13423181896) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 9150666047623862812768) (lf 1827023) (lf 1827023)) (node (lf 68726792364093) (lf 801715507710803976) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 40133852209159) (lf 3293453) (lf 1044912086343712780) (lf 40133852209159)) (node (lf 1026915284114751620) (lf 1008900884195442704) (lf 8560199086184591867974) (lf 1026915284114751620)) (node (lf 14564270279) (lf 15033172044) (lf 14564270279) (lf 14564270279)) (node (lf 1925227) (lf 860278799299035172) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 3359035) (lf 828743702544842772) (lf 13892722831)) (node (lf 1080969475363537040) (lf 11543412760) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1728595) (lf 113261241024588) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 990896933730746424) (lf 8255332435) (lf 8255332435))) (node (node (lf 1237015) (lf 3539297) (lf 8560181053094384680996) (lf 1237015)) (node (lf 65424767508519) (lf 6641611578635998052380) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003407855819) (lf 9298239977124063477814) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515448) (lf 127550597431391) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 720662262378037388) (lf 12080144436) (lf 7748542335944778924082) (lf 720662262378037388)) (node (lf 33539064504349) (lf 11677630510) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 945830694914506760) (lf 876647) (lf 876647)) (node (lf 1056887) (lf 7453376393276635529224) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1138823) (lf 9445859000902036996286) (lf 9003001974662858768392) (lf 1138823)) (node (lf 1269903) (lf 105558753960000) (lf 972886383511781432) (lf 1269903)) (node (lf 1581121) (lf 102266795671606) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1004403881369075724) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033385995) (lf 3473693) (lf 1044953870201847820) (lf 5033385995)) (node (lf 10994736874783047434250) (lf 7600959357463881646096) (lf 945866979670638666) (lf 10994736874783047434250)) (node (lf 99740291233317385788735498) (lf 136353804124246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144652) (lf 1099000915631702052) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1187981) (lf 3342663) (lf 8560199058696801173524) (lf 1187981)) (node (lf 8929061901273753084066) (lf 927843783054671896) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158293) (lf 7600923345159537033262) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389300) (lf 122610043633734) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10330428900450345598996) (lf 3441009) (lf 9003056033251550101540) (lf 10330428900450345598996)) (node (lf 9076653869361651826838) (lf 864776895999770652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767885) (lf 8855446067257749012544) (lf 53332555767885) (lf 53332555767885)) (node (lf 9445854497302006923448) (lf 6567707497755597504520) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 10000375941) (lf 17249018097) (lf 6125057699778824273932) (lf 10000375941)) (node (lf 4362346513) (lf 85771570872336) (lf 8560280143281303289912) (lf 4362346513)) (node (lf 15302459524) (lf 117660227125306) (lf 15302459524) (lf 15302459524)) (node (lf 15638257831) (lf 738671709124853780) (lf 15638257831) (lf 15638257831))) (node (node (lf 42332338626565) (lf 3227943) (lf 8117306064141126238228) (lf 42332338626565)) (node (lf 11611185293) (lf 864776894657298456) (lf 990907373990936658) (lf 11611185293)) (node (lf 1695823) (lf 837768498280611892) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 990896932522786854) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 3162451) (lf 7305658340891777351716) (lf 14161207443)) (node (lf 33538930286613) (lf 1080977167783411736) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116164759) (lf 864790090139303988) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 122609103372362) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 3539321) (lf 972892979373686822) (lf 12550627475)) (node (lf 136901614297269) (lf 1134992876326518812) (lf 136901614297269) (lf 136901614297269)) (node (lf 123160135155868) (lf 138546787287116) (lf 123160135155868) (lf 123160135155868)) (node (lf 16846250171) (lf 8560027915313891016712) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 9002776796880513089548) (lf 10134560903)) (node (lf 1400995) (lf 9664364560) (lf 120960775323708) (lf 1400995)) (node (lf 118211393151111) (lf 13422395464) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044872) (lf 118757188689940) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 774704907479523460) (lf 3277107) (lf 972875385979420692) (lf 774704907479523460)) (node (lf 11745468561) (lf 622616) (lf 11745468561) (lf 11745468561)) (node (lf 15101190289) (lf 1135009372222488634) (lf 15101190289) (lf 15101190289)) (node (lf 16175194345) (lf 1098976173398417458) (lf 16175194345) (lf 16175194345))) (node (node (lf 83418980840616371656237074) (lf 3391835) (lf 7748461263454904713252) (lf 83418980840616371656237074)) (node (lf 134702322573461) (lf 117658213859356) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398278219) (lf 9298086853637220974644) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 127557845188671) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127537679366701088780) (lf 9663963152) (lf 972878686527619122) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 14362706006) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 1004379691844468744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672121417788) (lf 7748461248061741924360) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740205138888510980100) (lf 3440913) (lf 7748524300655548481548) (lf 9740205138888510980100)) (node (lf 30239724199943) (lf 783705505100316688) (lf 8560235114981610897478) (lf 30239724199943)) (node (lf 1646729) (lf 13825114190) (lf 1646729) (lf 1646729)) (node (lf 7449960523) (lf 1004403882979688484) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892706439) (lf 3522875) (lf 945837291111677972) (lf 13892706439)) (node (lf 32439284441139) (lf 927837185984806936) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033483997203) (lf 138550008840268) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846332147) (lf 1098983324787834936) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838675991) (lf 3260771) (lf 8117477209723059650596) (lf 5838675991)) (node (lf 93694038668630720082395158) (lf 7379508363183486566428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 9298059835337991585850) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 134148204101727) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990878240020267148) (lf 622627) (lf 972892980178993202) (lf 990878240020267148)) (node (lf 68723839311925) (lf 131953073193006) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 990866691188293640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974959) (lf 9002902895471056437256) (lf 974959) (lf 974959))))) (node (node (node (node (lf 729663413244969092) (lf 8658067553) (lf 6051198665889813790732) (lf 729663413244969092)) (node (lf 1564823) (lf 702640708586242064) (lf 972888582535069752) (lf 1564823)) (node (lf 11806492703664705601568) (lf 113261912113206) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547813) (lf 1004413776973873164) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3440927) (lf 990868891083964428) (lf 11476770955)) (node (lf 129204361732267) (lf 9298059812248247402512) (lf 118760812675146) (lf 129204361732267)) (node (lf 128657491869899) (lf 136354072559706) (lf 128657491869899) (lf 128657491869899)) (node (lf 1957999) (lf 860288695038050342) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3244363) (lf 8560235087493820203028) (lf 1204243)) (node (lf 1482805) (lf 927847081589604376) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 7084369478396991160372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641320629) (lf 108858899685446) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269787) (lf 3539313) (lf 972878685722312742) (lf 1269787)) (node (lf 31339772813337) (lf 9298023790048298139676) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555702301) (lf 109956800544840) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615723) (lf 7453151213295266594824) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1220741) (lf 17248952513) (lf 7748371178268217606156) (lf 1220741)) (node (lf 12953329821) (lf 702640711807500304) (lf 9003056044246666379320) (lf 12953329821)) (node (lf 56630687899719) (lf 136351925076026) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781927) (lf 860288693830090772) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797105876965343236) (lf 3162411) (lf 747678906030800916) (lf 9887797105876965343236)) (node (lf 11142112669538808283150) (lf 963856087935844376) (lf 1044956074325377116) (lf 11142112669538808283150)) (node (lf 12322920488879339913230) (lf 963869287847215156) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 1098983323579875366) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 3293523) (lf 8117333094534983532580) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 1080987063388209176) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 900818886621462580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 1099000918181838922) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 3391869) (lf 1098997067475222566) (lf 14698373275)) (node (lf 1116998273120780468) (lf 9150593952646429409308) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138553499295900) (lf 1135030259721961548) (lf 138553499295900) (lf 138553499295900)) (node (lf 68727732084845) (lf 8560036922513145774088) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 7453313345080875483148) (lf 13355835527)) (node (lf 1315106070263537698) (lf 131951059927056) (lf 1044956066809086012) (lf 1315106070263537698)) (node (lf 1035945575462789254) (lf 123158724870216) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803301) (lf 1044940126843371540) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3154255887) (lf 3359031) (lf 9002812830075578630164) (lf 3154255887)) (node (lf 16174669969) (lf 14630469656) (lf 16174669969) (lf 16174669969)) (node (lf 16174882961) (lf 1080969475228827712) (lf 16174882961) (lf 16174882961)) (node (lf 2105585) (lf 105015708975160) (lf 2105585) (lf 2105585))) (node (node (lf 99516339626131) (lf 3342685) (lf 945846087204700196) (lf 99516339626131)) (node (lf 134702322458773) (lf 136349911810076) (lf 134702322458773) (lf 134702322458773)) (node (lf 104575551798932480008470554) (lf 1135006070466052148) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2039929) (lf 14497079404) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 98960543219736) (lf 1044932977064640562) (lf 85837127663781805736230924)) (node (lf 855786745484361882) (lf 16644407416) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345474265) (lf 860278797419986952) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304224719069) (lf 9002839845076273135624) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 900799099506311300) (lf 3178773) (lf 891789699281633292) (lf 900799099506311300)) (node (lf 88859811120685952352403462) (lf 810727102864588816) (lf 1044953874094161990) (lf 88859811120685952352403462)) (node (lf 15638143177) (lf 131955220676686) (lf 15638143177) (lf 15638143177)) (node (lf 16040943787) (lf 909817291058266148) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3350935) (lf 81371108704276) (lf 9346855575561)) (node (lf 92484965266054652776169490) (lf 98961147199512) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102157552558725185994768402) (lf 131952938975316) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 14497079356) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 3211625) (lf 972892979239469092) (lf 14429642899)) (node (lf 101717107957927) (lf 8264952078723155656732) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 9150566947541339553850) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283625) (lf 6567671468958578475016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270351) (lf 15033172003) (lf 1044953872751984690) (lf 270351)) (node (lf 11658900736126696767540) (lf 102266661453876) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1876131) (lf 1098953083654234120) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 909801898767892488) (lf 2105583) (lf 2105583)))))))
set_option maxRecDepth 524288 in
private def p37388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229c45588ad108e213c42988bf1312220448e93510d364cdc256922f20c60ad48e4920f01320a641a183c9078e475c9b981c303da43a41b39349063604f4913537384c23f649a0890f243e48cc304862122b24b6c455884f131219cc9a8869b095a418c48e82b52392092c4538847117e026414c920f0792475c1e3803b022e18742ff85fd019e006c18d816506cd24761308fd90c4245649a0860924664b6c455884f131223ec4538847117e243c90f86730496187491a891d2392026414b82bb26aa19cc34a869b266e1b0c256922f20c6045c01d80d705de070c0f6841721d2483c1a38402923b09847ec862122b24d04304923325b622ac427898910da229c423891d121e487c339842b0c3a48d42ff85fb2662418c04784ad127a030424a869b245e4dbe0e1855526cb1ef42de47998f5e205a3cac7990ffa1e529a8d2330c3a4d5491a5341804e4d92487d3510bf6243c21492170982128a487d35104c23f6430485fb0c42456425192db114e211c48793410982119490b5353a6ce22aa9a8c2611fb20284831802301564724127801b002e187491a86090bf218848ac92330cea4b6c45388ab108e213c4b88989127a48bc9a99227085a1b9c2fb8629242e11a49a853538bfa4d5a49ec7c9095e1a6a130c261109711dc9a742618c3a48d430485ff0bf6212c9b7915904964dcc01a9233003e4de4874802d26fa4d4c8cf862b04c2229c456884710a625c449e937f885619cc2fb53538c3a48d442585ff006a007c9be9352927b24f490f537d8dce1ba4913813d23ad4dee3e485190e354d4e9b7915926f243a4016861d246a212c9b9824b0c12098c453884712e222b4429803524664d4c8e4867526fa487c21585f70c524dea9bec6090bf624f649e84a4a6a7212c2ff85f926a54de642585ff0c3a48d49b7915926e600d400f811f049618242fd813123ae1ba412f88a7108e234c18283c726f24724158937d058a467a9bec5fb0c3a48d4425936f22b24dcc2ff8035003e04c48eb811f04961ba4304825f114e211c4698305078e4de48e482b1057622cc315827b00a64dee90b846d08654de69b791590496187491a884b0bfe4dcc01a801f0262475c374811f0c1248cc12f88a7108e234c18183690266489c4b8842d0bf219d42fb862b051a467a12fc24b04bd4dde125802b04c94dd63398696a6e717fc1a3833121d2475c01893718262007a9b4c02f26d14dbe425803326db046c03e536b822601f2425d20f00b2467c126861d246a182431091590686212c12f5369822603429b3c9a91311098612686090c4209848ac53658c424562425c00f0c12212c2318432a6c70d0c4bfc7cb0e35212e454884b12fe229c423890f00b6485c31484290086112c32984b70d8611dc08d84e6a68312dc26092170c52012c225493d927a146428b922f0aca489a49ec93d13464d0438d87c9245d4d8642989a30e354d7e1a1920ea6bb1d6c0c28394a6b7046c03f5359914e4b6a9abc5650a1d4d563e5920ea6a70b141455351898211729a7c01108654d3648e89b9114d4d2e2fe8438a693145c093815aa68f18541a38264a68b1d6c0c2853ca68708bc10485d7113a27344b153418aaa1594913842d0dce049c281533f82b64cf6456933b932222023bfc7770efe205a21ac03b08691a763b98483911e25b44da416d8906020a0b3c61b04d902160b6801302cd020e042800f01051a6631b838500c20a322f6c69d0bda1a6299cd32f02c54cde33984a90d354cd634280ab09454cce2398434a663027c16282aca65f04bc0968226a63f1954972d31f11654b662e786bf09991fae0f081e7018e089c09692d88fd31fa43fd87eaa5b30954067801f03c2079c96c48bd84b20d5c972485b90b622f2996c8bb122b258448a532b8ff21b444e59329939a264a993c9b912394c96423890ea64704c40b453218c4210e298fc9b912f924a64cd8928a63b14ac286531b937222fa98cc47308654c5e429893ca62b18a4225530b8c424c2a989c84b12fd4c4600d816491af214c46b491190962442987c25306b209aa986c4710cd14c2e0108438a613124c983c857118d4c1634d9303923a26e44c25301903a1b4245ac9bb11694bfe30c84750869248e30e843890af215c49152fd90461dba137c25304dd4bee310861920894be64dc88b291d722cc4dc88ea91ab235497bc9a9118509ce1298272a5eb1c4429052f184a64bc2979c13302d54bc63108272a5df0424976c96925d7266c43c52e982fe060c00f52e7830205f400f4d6d8f5a06d42bd4b2781be041a42fc0650519081e10382030f460f543eb88ef139a26f220fc407083d217635388290b86037c11c85d912c625a442f885d12aa21e44cc8563020a12b43674b1581460b1c1584735869e04c418c472f8e6a17f43974b0f962a2c9c1d683a1161d2c9e58a8d6d073e2c9a58ac3ab073a0ea458a52e582621bec18c52e3841a08540fa52e1836206d425252df900620040f181e9044d4b76107821703e94b6e1258260a3b3476496d92dd22d20c8c8f151d9a3b20ce4190833522a54b76193833d22854b6e96d91d9a3b20cb41a19140a3b3456c19491d8a5b745548ea833124254b660308226a5af00ec21c52d5806e05aa969d2d325aa008c013901ea5ab4b4c7ca802b1ef54b4e0128029005a3df2968c23b0839) (ReplayFast.packedGroup 6 0x12ea25fc5c7097d12462158490892b10ac24a4503885a140aa21c5c10bad174e2e085d28bab17042ea542d84ae50b2a11c23b2845504e2089412884f103c21353dd88224f72135c25304d5510611c93b4a68320b49a053c78cf64f1a9d0c705274150fe3099376937710244dd416784a6059a45fc429117d4d2e01d934aa87b00ec9994d6d8b6235b2987c03d261d50ee01f931885a71054169427184a609c2136c25304d913362e784cc8553095c15442ad84ae0ab2155c257055515de2e585768e6b096439a439388260e4a1cbc413072d0e66209839887cf10441f343e188220f821efc41107bd0a3612a828c85130954144428f84aa0a3a157c257055d2c5612b8b14862b096418a431984b20c62143c255050d15062e685408a7f173429f453d8b9a14f21c8c41307210e562098394863b096418e431784b20c5a18dc25906350ac612b82b08a73173429c453b8b9a14ea2f4c5c90bd115fe2e5857e8af7172c2bd45798b9615e22bec5cb0af94f4612b93d0a747187c9d153c584a64f129a2c5cd2689243e12c890ea6bb104c9ae52ff80764bfa34cc2550d3150e601f8922a86f065ca1ac967111726c444554338b32505a4a8c96d12a1238e4d888e2a8630a6c1ef542f836607baa16c2c701460ab2a15c883134950a631f86370f211186032864108c1509e12c87af0f520c72a12c0f501e2007aa11c5c1105a175a9cac82d0b360534a039395283950866218ad50746306aa0fc7ad0b621f92a0ec22d07d6506e0d281d8a83308bc4b781d91137243444d541784764fdaa0ac1ad0f4e13c42b054138f5e0f822edc5c10bb5504601a8436a81f17342e4854aa81b43048d181cf2099502e35886af0c0d50264b389af936226baa03c5c1045e166c2eb5405a80a2b4c1d28acea80b0ebc1d38c18a8035004a0281d303aa3deaa02cfa5039e3e32a01c6370ccd50067cd8f8303a23f9a9ffc059006201f29dfc621277d4fe638293f8a7e74fcc57253fd8362031c0f753fb90621f8a9fcc13d0a194fde2e0882d0bae4de420f43e388220f8a9fac03300b201f29f9cc53074630a29f8c04108714fbe099850ea7db00c40b293eb803201f29f4c5cd0b92153a9f3c1bb07c94f962e585cd0a114f8e31f863b102d4f8614d83e08607094418153df826614329eec7af07c54f6e8058515200526264188988884f20d421353d98c52012c32a807913032604433c96110cd4ca612a86370511232699488c8a7af037c161462d8c5a1bb41ba85f704fa216c4bd43e588220f929eac4110f5e0f929e9c1b303e94f4634280ab055d4f3e2d984eca613206c38787d49187230c5704d3b8d7a1ae43034d25849e023414c4d1fa0c606448164b0f811a12b49844b0ba63621aa57ccb0f15f22c2c68f83af1a492c2e1d183a71a752be65878b0b15f20e9457d4163807a058a9e6c8050ff61e5a9e5c81d0fa94c26215867b26124f1a9e4c4110dee1bec1f053c7849e026414c53c58c42010413853c3824e00b41a38517268e4f0699e81589107258444146db8db61b5c40b426b807209aa442c8ff11094efe020826ea02f405c28c85152011405e8028517202d277630086030f75217e320885e93b7103c4208247084d230e16a8acb05c228841718ae3081e27744ed85c1105208e443c85d9118606cc0df8aad0b122b7a461c5c105c2288411c82e315c620a44ed89dd081e0b5456588790bb2230c2c083e5056a4ef457385a1155a08fc0fa53bd906a1f9a461c7af0f722b9c2c38ade90f308e441485c10d4e103406f83c712c625a44e6899b113a23244e5887913324eec1618105020e1b3c36882910c56012404680230cea182c14c88c7118625844d4885512ea22dc00685f704fa05e43a182090ff2067c3cd83e4a7771a9c20680df05814ee636789bf138226529dbc82108394ed62e088290bb11fae06480c70fd6017400f53a384a60d7c9d153b38c22009c4274301849e1ba41e4830111aa0a529d8c6110f961a6a9d7c6130cea093c0469377052e4c6c45353ad81ae20bc40b53ab8b9e173423053a985a6029407c84a2a74f026414b48d39372234a9d2c25306b24e8e01e8270a74304f4288437b88160dea9a0c40726814e7e05084a0a73b06d40d884a0a73724049ccc9cd11914e5e2e085d903ae4e564b29393938222529c8d3291255035e3d587a90c0d034e069801101ad0a2e12a828aa71f0284251485f84aa217a9c6c40f084d4e2e30b87870ccd4e261018104a70f1eb42d887e6a70b069c2b153838d4e1b429c0c0a109494dfe2d887e8a6fb170411d93410bb24de6484896b92da25aa9b9c61b26bf0adc01c826ea6a320ec3d4871d0fc54d0611d842093771e9c0d683d293131abc40b491d8b9610443dc8816921f1c1409e831883f31bd4303874d0e6107de0fb820b03f1098e3078262917f18bc029844c91674b6c440c07710c722a4429c9bb10c5098613086192461213e125884786860992089c113019d0ffe8ac935f246909861308fd910a6467c024862b0c4245641259341121e487c30e92350c1217fc2fe92330ce64b6c45388ab241e211c42787cb068622cc4b888fb13121a6c34a827b04fa4dfc25686c305760da4374937d20c6475c08b831d05e20f1c20b83fe90a709847ec862122b2092c9a0890f243e187491a86090bfe17f4919867325b6)) (q (ReplayFast.packedGroup 6 0x54f60d483d2aa770a64024953990aa231aa9bc7b705460f9203ec05700f954d644589050841517ea2f81d6a9fb08bc0a694fd280d54ce0da8226aa6306d42d781f4aa5f17ec3028730aa5b187c136552b929a259aa69d4d3097954a630b8730aa4f26643665525829a075aa91c95712c9548620f81db2a3f2264484551d81c20412a8dc69329a954664a4951792c6176aa8ac29b27a9544e0b981710606235c42854cd834a53320d8c1af0362007aa66c3f3299954460ba819aaa1f06d40fa550da83e07cca85c6f927bd5426113838b05a5541e975889eaa0b09d41cb550392ae24b2a80c9930d9d52e6a5c8106a9ff06cc9ea54fda86a067242ec1ad0f4e2172a7dc7fd100a1f9aa7cc69b29ef21c44c754f585620ae2a79c83329e31ebc3f354ef90420fb4a4d54ed826605a2a75c753102d53a624394e78d5a12f237fc6ff102d539635682c0a9c71954a70d31311514b8697084cca9bf215c45054dda7324eeaa6dc683056153663db83e4a9af1eb42d687e6a9ab037c35393c2a9130fe4a4454d3a8a60412355c3f30d55534606f8104a99f207ca2154a787f2529aa66c7a307a9532e30e8436a9932084a63c41f0fae53164d18902a98701cc08354c1a8ba1b3aa5fc23900e652f62ed94350335261e9898986a97700ec219549990565262a5cc88b10ed52de101949aa96b01cc08494b3a5da176aa58d39910e552be3d384870ac552b620e945b033552ae9738396a953039c25f54a7845a16849fb54a58f7215faa51c27506f9528697581048e8f1d240bd85288d571e8c0d284090b42207c11785c112c62594477939313460f541e981d903b61f5c3ea9347011a19d4374812501721a5c4c2931b11a6229414b83030e8e1aac4ba54698d4a51a2a4fc0df2935527601b80cea937107ca3a8104a93351e4a4bc99f0d9d52563eb889b91362722a49c1ad0f4e0f52a48c1db112e0412a47c1ad0ac5523631b828aa91705dc0cd54899042107aa43c1b50af9521635284bca907069c2ca94818f42158aa3fc61328fb50fca3dd3530d351fc60df87b90af91b4e0a681d88d9b1b4c3f886cca8f308b4a3bc82b083d51d643d8908a8e708ec416841f28e32424a37c96b0bb551b6416841ea8d725ac467546981c212f2a33d2eb020d519641486a528ba1b42a31c9990da15186352843d097d267e485899ea8bf4e4c444545da8ae176aa2dc88f121151660d387a109e21582a2bc96b1339515643e8106a8a724ac43954518236020aa27c6ad0585225e9758896a89b2534293544ba8861f5ca24c9a312c9511ea209431a5da041aa0ac90912d6510a9f9c03d0c3609c29f0c97512c5015e02a8057044d4f6642a88a0a7134e240ed52efa5de51029ebc20912f14f0e08286cf10fb21f44cf53b7805e03349d3c01700f94e5e0708106a70b207c9bec5a128854dee7ca85171f7523de47b896e82d7003c00c816aa6c7268c3ed53478faa18443eb4879882221e23f5c0370fd54d0e2e0934290bb161442e462d849a18b2998c46527b14c56117939686030cb418048b3804e22ca2ebc8250bad4b46308937a93ab18549b1493d8c2224f24e9c40726f927462089430939f170ca0a49898f5626224e6c40d27ad272e20a93e0938350149f949bf880e4eda4dcc24b278526c633d93a69353170c9c2499b88524c524b6c02d268d098e125826292c3095c99842ff84a20bfa12ec24b04b910862038420858310341604295849e0a5214cc24f05310a5e1278296892f10ac24b4959846e2c9a223c429088d1136214844c86fb102c1be427d849a09f213dc24d04f509fe126827e8587103416142bf881a0afa249c42b09250de6205837886ef102c1bb426584960992182c2510609243620392d0883b101c20e441b880e106a20cc407083114062168500889310a4224444b8852112a227c429089d13f621684fc8a0b10b428244ff885a13fa2afc5c30abd158e2e18562897b171c25e455d8b86157244ec90d1139242e486890a91ef243447b48e9921a23a2468c90d11a12246486889090fb243443e420992da082244cc96d113124ce4b6893291ff25b44ac487b92da21ea447c96d111d003647f800c916323fc458487191fe21c2434c8ff10d1236e47f88da90ab258442a495d92c22572437c96110dd24fe4b0893e9333266c4cc4931933624c2466c99b119925164d8894491bb26c446e494d9362253248dc9b11235268e4e089be92af27044ab49439382250a493c9c1124d23c64e088f092eb27344ba4859939a21624aac9cd12a925264e689489257273449548ef939a23ba46fc9cd11bd26464c889a292b726444ad48fd932223f2476c99111d9247e4d4891e91f726a447d486d935221b2452c9b9114921164dc8844926f26e449b47f993aa1fe24bdc9cf0ff125e64e987f892ef27443fc497593961fe22fbc9770bed25ce4ba85f692e325cc2fb48a592e217da451c97b0bed22864bc85f68413228c104489f9142082244ec8a50411225644f820890b32274104400d90b2003242ac85500192146428800c909b2134006484990920032422c8450019176611785c10bb225944e08895034a07644df87a30faa258c4e688ef06660f4a423c24b0c22211aa22c03f08710f4e20483d287ab10241ea45618b861582293c5c50a4d14962e285248a53171429444bb8b8e) (q (ReplayFast.packedGroup 6 0x33a737d51f03b1383e3af85529bbf1b742714dd3811e2e26457886f0181111e3928552880b18a422341138226101475f85171d663abcb1188a7264a584c75c8b890bfa11cc21995830026377caf6850c97133acc376c47308611016b0a8b891cde00b4aea831f080a1bb475b8eb30c3a588c457888302aa0744a1e8e0e8ddb1bb475996152baa0c7c2028b891cde00b4b1188af110605540e187292c01345604c867b09291bb67599623115e219c2028b891cde00b4aeb8ddf1d4e10c2202c4051d651b8604780c0880b1014209840f0f120f0a202ce9f0322377caec8eb285ff17742a641139d46044cb0a9623114e234c45689912baa0c7c5c48e6f005a22bc441815b02b2578c3708ebf1d763a644559367280a374c2088405082a0fac1fc86951056589474f83511d360bfc37886ed02ea0df44718d150d4e25dab12d6152c46575418f8b891cde00b4457888302b250142088413074635a2089d6152c46229c46988ad1322575418f8b891cde00b4457888302b60564af186e11d7e070ca02841108263a8c1f581cf060a383c74d83510df63a7c18e81910026006c0898dde8dc35014aea831f0dc21c6c1fc8ea2abc72e24af15623971239bcaea831f2b89588630e941188ee5042a02d4051d4558062ee85bea80b5804a028141042208642078e0f03de073c5a65601ac023afcb0fc61d25ad58065c48e6f2c263ae430795d5063e50140168265115a26440a087070dc20d94b068eaf0a2e275475d5405abaa38eca02835d2c01587645689910e2d5016209840f1d3e5014aea961d2c3e1c9ca22561f881e314ab0ed6131d723a7c4018811081e3afc3c8876718a5586e23a8430ac3317742db56178df21caa370c6e90dc23a6ab0ac127024a3abcb068e9aac273accb08c4792c1f1864218560d8822104cb05c13d0e0a0c72370c41108261b84373831d027a3aba755c5dd0aa53a6633a8eab1d315826afb80beac0f0004001829911aa0c12b00cebb1d46202c401840f2c023afaaf9c411082a57cab02c2ab055217ec008826e97132e249df5603822e0ba25c4d5d504d24d7c5c44b9f82b250ac38c4b89ac0638ec707821104320acc75181ef1d32073cb028ea31d76575440584111006103c5c483c91d360d5475f87e30f962e7ab02cea32baa202c208880316960f241f68e9b16c20d543f15603abaa202c208880306be0d4c75f8e9b1d460acc75d87e31d321f2c1e48c40ac031f8c3e58c54abff1bec18b55fd811a0302755c411082a19bc33982b101563aaaafdc2b304e557e61e48d258cea3492afbc86d115557d60f692d49d4f118c03c804b08d23a9a5b9c1ef039e2dd45b983ed170557ce04f82a8abe3056499e8262abdf17bc32855ed8a4614ac75395eb88ca18a4af4c04b0899579e0168159267a0992aecc61d2baf11eca0855d588265764aeb8e9b2baa2ff2aebd3c51cde104c20795d72bb2104c5fe55e39cde184c75d447d88fa578aaecc413081e0ef4aec55e58c325112aecd5d9081e577474f55e38c325042af0c6dd05e1577e37c93eeabbb2b341d18c00abb7104c20783bcabaf0c8caeb55d9abaa3a6caec8e6f06523a8aaecd5d51d36104c20795d91d7e0c9caeb55d9abaa3a6c209840f274638ec19295d7877a3a7aaeac41108260c5c18a95530bfa1bec0098e3b04e23afc1a38e6eaba71a9c36755d187ee26faae7c4090f4625d2ae6d5cd1a620fb469455cd87e20fdc6b855cb91be2402a4dc82b046e526a37fc7030dfd57263d187d6ab8f177427255c5805a0972ae1c0b90456076aae0c61d0869539e07394e6aab708e4070955b0bb556fe0138615067a56f603c886304c956ee11a95b9832e222c4b385daab6f06fc3dc857aaa9f207caa740eb90721e4a074c0e901d6007aadac8392b5556cea3a8420ab630694ad7c7a307a556b63ac8398ab5709042f455a9905a5692ad3c2392a39569611c85daab471d240bd837cab4305dc39e852691e7238c47954958b525252acfc8b11145567617a870706c952561f99494ab3723a44b75599a5ce007c1848394ab2f1a943675589874e5622acac3a702ea1cfc1be559383a6075481655918c9e32b2ac7c1850a81563611a819aab171cf43b74cc982ea05dc664558982ea52f2ac3c1af03dd04de09d8137044d561623b80350101560e23b9450ab0316742cf8597176d52f64128235297955fe3d0858d279555f611983f710420ea420e557b90421e842c894c6aaf310440d98226aaef06cc1f2551180e65442aa3c17b2a8d55d618f955323b155ce01f8168a8db08eca36548f8f4e523aab8c1b327b955be11b93bb10564e644808420aa0308ac40e80b92a3519b64ba95008cd719ac2fc866ca71308ac43d889927114e1605c822b270a55b69768104aad706cca8a556985360f92a83d5070209559e11c94b3020d5596024827caac701cc0cd5561829608a40ec555f845e4e12aaec8050eaa1d6c9ef857aaab712f4aacc93112d1555e17b89baaaab0bdc1e9554d82f65532aa9c131062955460c2853eaa9f510ca24d4490fa955362e284090e920bdcaa5c37b11d21fe268ec0e101be3472a25c81f289555260d981f2aa8f1d241bd4935913a24d2aa2c107112e0762a4ac1a50f4652540ed5543911622522ecc5a10bb155060d38560aa7f4c4c4b854df897e12f431494df0929) (ReplayFast.packedGroup 6 0x4164b4c82652cee22bc4568555110626449a4871b25a2070c3de85bd212938c6373812718b6119471885010a06148c2aa845f0a9a12942ee90750aae41ea718c941126e22c44d082630e361c6482387c90ebe3aac821406f824e17f430485f90042004c007806f20923e4c718905b0de60cbc13288a71152426c49b93130a02148c22f855121021d7cb2cc62908ca1952718c12720923a7c83493d904ca22bc441815902b6426c60490732cb20c7471a8e3117aa316c15c846500e60f5c8408a5708ba117c29984c9023a089ab2cc307076a30d41f58c48a7b30d04839406f824e1824010842d00de46649ec9269868249a2b19c8b510914f668cc824b203a3ade75b8264a36b1774966406f804201bc7dd84ff024e3eeca1f88af1106056c0e78fec89ff0d047f6406f824e1824010842d00de463412592db114e22bc43784ff235b023c2568845017e01b46cf44ff98b61194950968d250501be09385fd0bf618242fc80210026004400791ad00de12b4257917d23261294251968d0bba155425b91710c521194025844b12264c5c27f913b8a461532037c127085a367c50e846522e2117422f84c1096e148c8be808f0ce6124c4928921110a003498b804900de140489d81590de6454c18f831906fe456c19b9168a35b049c01080130022003c216824b25b63a7c45388af264e24dc4338eb7063e0cbc1a093d9000a012402591ad08ba117c25b85230a0213fc2f98555094a46d4912c4ad092546b690d91ed2c6646b28dad22523ea46d4b19c37f06314f6649b92f9264a00840098011001e10b4422808f27b20c641b4963308ca491c22f85230a0213fc2f8855504fa12948da837f244958ce6cf80b100ed4f66008800f23ea12942518555096e13fc291845f23da45be232899a9d6f22bc44181591d6e01bc62d4eb79d6e31a221fc6092d2a10fc9679197214a45bc97dc34124cd45be0938021287e22bc441815b039e499a21fc1270c120084373843f258a462412583472d3225b428188af115a1554441899126921c6c96881c30f7a16f495f443f8bf618242fc80210022003c21f91952032428c1a393d90dce049c0108011001e140428185230aaa117c252928b254e012c047918e887f1b9c09385fb0c1217e4216916f25f63e3c12583472cb2463cb4c85010a06148c2aa845f094a41f48438557091e42746cf843f0bba152c3af86732c6617dab4cc34727b15966093804b20fa117c291850127b359644a0518f868e092c3738127085a211400689a112825a728b7d69f22de0d148b2516fad3e3edc373812722de14044a08937110a26849a4871b25a2070c3de9601231d45beb4f86e7024e10b4291845f22de012cb508d9f143a10fcb4c85030aaa12948bc808f0ce64f62b4cc93713425a6438c56a1895e0bfc8c7569f8dce049c125834712da229c456893713225a7628087192d37148cb4cc75f0aa15a568979131217240c43739697287e22b44c8871b0e325a543e4875f0a4644ac89285dd0a955a56b4a9124ad2f0d0c87e56958dce50fc45388ad126e264427e871b0aaa1ef43e4912b2d2717742da53c1a78250fab48c8050ffa5a3e39487e2ab1f1d6cac7568d8bf617e4260845d002e128a982c08f0ce612b49828492ad17099420088fb11555a2615081bb07bd59fe0958329060a59fc13240d580360352b43c56527dd5a166c0876ead07006c06856818c2a1ba413283032cff234c453567da9122164480567b845a5482b3cc11701a559de09586f30a0509de089824d0822105413c8277114621143378087056159d61f68cb8ace71e243984d838f121cba6c0c90b136d2e466c08d830b122e42b38c3c917fd59be18288db114559b62318eaaacd7209c3b789b712161082b34c827084101361268091009a0032a77c23729dd599e422887eaccb202c40187e2acc7070c9a456618822104c37d8355062d597e00b80d0acbb004c00d80ce92ff145c373897eacb7269cb2cc8b104c94f0e34993c2acaf004c00d9655822e033ab29c415081e0bc249ec67512794d4e9a98696ac0f0f24b0356518c424d7ab27c6290ca55936afc964b918e21bcafe56498826103c1e156478df2143271dc7cf1c75591630282b0ac870cf41325641922a22829b0d361122558fe30f835f04e5253e4339630926324c44a7563d8bba13a2b1dc411082604c418e563982ee562cb1bc483032d58d6ae988c9139958ce4c88718abbb57745fe5631809601e2b17c02d032256f2396c6050e5958b6007962b803205a2b14d4e10ca1589e2088413082a0a1c00c831d0c060a22b12c019051d588e2ee84eca9a718a4232804b114e22bc454932510ce4c4c4cd807900ee194c11880e10d8a534a757c68501560ac2089c1130826105475785f905113ace7598500ac2b009c1988262ac27003c219553faa7e1952af8d4e10ca557b633a88a4abc7003c21b55d98826103c4e055d7802610e2aeac8a704c951be30084a291cf51bc4734eaf9d5e044aa71c60f29c6098aa02c82d0b0a274a431c86325b53afe2e380e704113aee48888489d7312dc07e86c309cd3ade45388af108a220c059815a9d6724fc4574eaf8826105421c800f050d3a9e42a88ae9d473bac7b287671eb13a7e016833b032257c274dc6630f1d38ee309826526a64cda089c1131c7650ec7594e99802e)))) (q (q (ReplayFast.packedGroup 6 0xc74147837905363332248d1330f7a1c5c3b3903721dd12261a190fe808b4b6c45688fd132222bc43788a7264e144c896912704961b9c7348e65011e10b445286270c4a18a4886845d096e125c2aa84f70ab615644228047008a17742da85b70f7a070c87f834308061c5c05e8237104e4f5a21fc43f217a144c85a90b7091224949938871130a12b4339808f0d3603043de81c32c0112262568673011e10b42208495096e13c427b845d215e18a4232804b089a286475d443f895a19cc04792db114e22bc455932710de4d9c22080bf01cb3ae434b40b38bfa18242fc842d2066407c81a824b0dce1224289902d114e22b4455902f13224d9c05990270c52229433994d28167117422f85230a6602cc2609028816712dc49b93270dce092c2168673114a02cc2aa849700121412059ce09099217742da85b70f7a1a54361864709da1c5c11e831f066255e418d9020809b00840098011001e10fc02680b301ca40cc80f90350dce1224456899113aa4092246c62b009209ea244c847204903962fe85fb0c1217e421684fb226642ec373824b01ca44342328d9f26b218a499288a510fe122425b84a322310396373845d08be12dc291849121ba4b6c24688a7223224dc07284a489231b9c0958eb32c291236047824b0dce10b496d88a7115a4c9c49b8991092213f424684ab0aaa2294896862b2186152c18f833d06320dfc877454b8e361ef42da85dd224d12463739127092215542ab912d0bba16d43de90ff06861c6a27dc5fb0c1217e421684fb217a1b9c2a590af08ba117cb4684b70a4642c433984ad0882367c50e892110ae264498b88a1216a13f432585550aae1c546da90b70f7a15142da454b8dce10b431484651436367c25684af216242dc25284a30aaa12dc43f89131222264498b897109fa1a3429187151b5642d43af85ad0a9513ee96d88a7264a177c27d911b0946130425b887f221d13ee96d88ab26ce22bc43788a7264e092c216808f0ce612b48d6885109f612522efd2db11564d9c453824b085a1b9c2ef85f710a319cc25688a50d2e19246cf45f78dce4b6c456899113aa43d22efc6e725b622bc4ae88a7126e4c9425284a30aaa12dc28184fd000e148c22f916f220e15342e885dd22121f2425785aa8883023c339922481cb155427e40b39f523e547d58f7b0dce01bca1f88ad132227547cd406f86863e6a026c5fb0c1217e401080130022003c037804d01663ee47be89a71f6102ce3738127085a092c1a380b31f22038c28085030a46155422f84a51f0a3e1c31486730aae17dc7c6899126761c6c9a487bd038616f2071c34701c502ce1a380b301c725044588262816702cc1a3824b0dce049c21685010a06148c2aa845f094a3fd47ff8629011e155c807918f202a11046cf848d0bee177499d96630b6d02ce1a386e7024e5a7ca1f88a7115e22b449b88831322140c9a4871b25a215540e187bd0b7a402a026c6e7024e17f42fd86090bf210b42ef885b009a092c1a38265114e22bc4568937110621bc4c885010a064d2438d87190a4615540e181d10f7a1d7c2a884a50b7a4b048d6929a809b1b9c09385fb0c1217e4216804d01ca094419980e3110624fc9a481c303a245b4232804b1b3e02cc42a40e58bf617e407289391276244448f8851095a451c25184c1096e451443fc62908ca012c22548518bf2367c232914508ba5a3425b9147011e19cc24940e58a02140c291855508be12948a28e31228d038e4d286e70e321d7c071887f126e40e2071c9a50dce1c643b087670ebe013438d87bf0f7a4b444d38127085a4d240ac81c3038a0624072931701c64534b00914a81c72364128830301c60c12072c5010a0645b4291855508763ada071c3c70816206c45d80e50c56012413d85f710a20aec07186750d1a0ac49a1913f227a081e2ee8db281cb231c1be88e111ca23c446683d50cea02342fb829710a2189407282c2809b1b9c093842d1d223a3c8a8833313420c0c1829135134a1c6c38c881b0f461d7c3b09039128222149a48159039e072c0e281d103121f5c4e189c711c60824103804d0ece0df289ac6e7024e220c49f93490a02462c0e8852305fe46424d0c6e711b2234c49f89a10e321d7c81c49a7868a25fc0e789a511064d2242dc5f90c12269c37381270bfa17ec2169677063e0d1419f831910b6245c4a089830a02140c291855508be12948ae862908ca012c22586531436367c24388a30d1645ea42dc36910b641d489a837f22a945b628085030a46155422f916b2c3245b2b3bc5f90c12269c37381272cee26844d28937110614049a48523039e316c22f846522b959de2fc8609134e1b9c2fd87190ebe40e44a088852692073c0e891611d56458a81cc6e7024e140428185230aaa117c75bc4a50aa2462c8ba916b1c6312b42328d9e934f049c216824b068e3ada2efc6e7024e38c481c85df04ca229c45788ad126e220c4c885010a064d2438d87190a4615540e187bd0b2a1d7c2de85512129177e81c90470bbe269a81bc37f0519269e4d3897f2079177e82386e72072049c442885b2692056482081c3032240ec81b831d207a25fc0e989a1208624dc28085030a4615542a685bd0bbe42663d787e2a06f0da41bf903720eb18acab25039868e0d1481e4e319c620ccc1a390389c631b9c71890992082) (q (ReplayFast.packedGroup 6 0x182428a90a125b6229c99288af10ce22a49898559210222ac9b38883264e38bc71981270be617c437584f50dde5a342ee9089092e0014049809727b201d40c4818f0aa608243af84910ca101d60aa8075038603f42df84ed0f7a1b0c34a407b89de145c84d86090a2a428482485fb25b6229c99288af10ce156484085f908ba4c9c03d85f309ea1bcc82d84b70bf65a3484484970132415c15783d907ae15fc5ec407ba1424b6c4539325115e219c2ac908108be148c4559367115a23f444189370496049c21685050aaa12948448673114a17742da85b720e61ef40e1834108061a540aa86c70c9206444e98ce680db003c00880130042011428a851700de01b48cc9193231a17ec304807b22fa128c25b86092d1a17748b8862908ca012c43f8917264a21a44be80770ca603f42ef407b8ce612b403d886b10e24c9c4c784410d2e12dc36180898bba138a03dc4ad011e05e406080fd0386571c2ee85bf096e1ef4982406d801e00440098021008a145c03785fb0c1217e4044806d2556128c25b92db114e4c9443f84c1251d01b604785170a2a4b34964824b024e0084007842d25b6229c45788a9264e24dc422888310ce21bc989804b251e117422f85230a6202cc03d84b700964a3c0478f751ef201b405e85dd098e070c2db85bf0aaa1a342f9849680f712dc047807b01fa177427686c30ca617bc24980b924d20552059c14d00d602f2044c00f0022004c01080450a2a145c037824b024e18242fc842d25b6229c4549325262602cc044862908ca012cb2c844d108a1d7c291808f0aa24a82044c02125b622ac9b388af10de229c993800f01ca3cfc79c8f3d1e764a84952927108ba117c26485230a6610fc92781c30bba4b6c454931311564d9c45688fd115e21bc44188a7126e049c1a08155031206440c785530ebe17dc2da87bd08060224af7869481131b0c36384ed084203f448480bd0112022c10445f78aaa06d428282270be2047432885df8d8613b221fd2a1254a17741bcc5b70b7e1eb41bc87e281cb19cc256844101ca05e2059c0210c124b6c4559367115e21bc4338883114e4c9409385170a2a17f42fd80130022129425185cb096e21fc21f80fd01665a3426192831e464a242ee856b09da1b0c36f88170bbe05540e180b90b7e1ef42f645df863e0cbc19d91ed24360e0c18c443f8bf6004425184a5024e145c28a8021087e02cc0aa81cf2d1a491a2a5c69509231b1c36289788167172c0c8968d09864a0c7919289243617742b58553091202ca21fc15102a601d400280bc80df17ec2fc92cf232e429480d92fb00dd05e604784ad017d02ce3c5881680df003ca1f88ad11fa22bc44188a7126e4be4125812700420044216806f238601240618845011a023c04491d3255212942aa80b3057609ec2f8862f0a0a4a34291845e81673dcc7b8802100220ac41e39267039e0ff40aa8401046606240c887c704122424210406f801e0a2c15d82c5275e474a022c5fb008a44bc89890b920624494b4b8513287e44ac45388af264e21bc0379117094a128c2b5855520624494289912b264e01bc88b89370dce397c73185dd098613dc05940c3885a04a404588448167397c73185dd09da130c07e854d0912148c21f406f811e12b4220854b017d011621680451f523e547d58f7b04961b9c289806f1f463e94a1f88a7115e22b445588a9264e21bc4c89367262602cc36185dd09c612dc22081791f3d02ce30480b3095a030c7cf4179a64a1824361968d0bba13b47ce80fd0c5222943458689017e1c5c002864f0895030e304968d0bba3e743148624816717b434b870d2bdd01162fe85fb0c1217e4059804502f2030c85e911b09464b6c25b88a7264a21fc260910e818717ec30485f9018642c42518513216e42d424884b712fa4c9443f84c1215d1246304968d0bba42bc70796588187092c96d88a7115e22ac454886710de4d9c98984910a2644548898e4b1c9e24dc99286e7085a17742ac910308ba117c26384c90a4614cc29885df0bee1b0c276811d044e19e434685b70386030c05e868b000a229432480768d1b15543d6843f8a0a205c004843e8cf316d40da85be8cef16d42df864b836a15fa2fbc5f70d2a17bc312ce0f0ca1177e28991152226177407e84ed0d8617dc34a85ef0bbe19422fbc7cb21e9177e70791128ab31194025887f00ee152e25b80fd2b8d124625284a325b6229c99284b710fe155449b85130dce1244282852308be441c17f910889234b6c4539325096e21fc2e588af10de144c00484c1220e4424722856b098617742a5843f0921152e88491070bba391427dc0fd09da13de36f8491902e12262a9874f0a9910fe05e81c30b7e0de6417855282f342ec88c92db0946229c25b932510fe13048864045885a1214047843f226642ec373824b25b6229c46980450bde19dc33c867b219605e486e833102560c1442283c700920ac416290c282f344cc85d92db11524c4c4568991114e4be4289912d224e092c3738e691cca10b427782f509120de40249075108a0da40bc8319063a0f641eb83670afe0e6c24887650ec2552a248c7170f7a5a4a1bcd133091239ac73390c309220de4b2c8651221a1b0c22e845f0a6613242ee85b509da16fc11e953286f3430c17a8e691cca1d9c3b287610e1a43bc3fc837f11d2) (ReplayFast.packedGroup 6 0x200440793a30f22367a6d6c23925dd367e9f48e269723093c30595ec8073202440087e7007202cc5c88d9f1c5238b43e78e189b3f0adc01e963f1b3e3de46d68f6c9b3f367c3e487cd1e11367e7b587cb1e092e4601c803d0166286c400880f172258fc98787911b3e3db477887671a15367e400880f007a2e44b1f930f0f22286c2e48dcd1c26177c70a8d9f1ca637442c18dc89b3f155c50d8e171b3e3cfa70bc7670a26372270acee71b3e155c7724e138b9632826e6c5c90426086c2e58e351c2e07d43b38dd11b9a16245e14b91807a20242e482130436172c15b82b31c520f9470981f51c322e441e48e151bfb04c41a9831b0bfa09c2478c3a9032e516c20e40399cba39ac01c8e6d0f92202440087e11bfa3974109821b03e617242e588f116d900e60598e090072187c1378dfd81660adc7044ddd8c3e4e926d6c7cf1e15340e0119330816723a4059498d8dce1c62478cd070b12340a38bc22b2a8919269938440816702cc2e58dad0b9219246fe8717095a377404786731436182c47887bd0d36263443780c1038616da478c8f1016538c601893eb02d11c5e6ee86491d02286450d8f3f1dfa177c79586e70c161f2c4238343115a264438b875f1c9537f66fe8dac8b73070c2dc4dfd807a4c826eec02b00464c2cac18ddc8c933cdc718864900564f1474946498c9237f479b8e3114364f14749860f1cbe4d62731d5fb07c9397e72f808f0856092c422811f2ae5192679b80311c6258ac3244e31811e10ac2ef8f4d14360c7c7188359069e3a4c76a824b005636d409588a7108a010c72f86491bf9397e2e685cf0096012479084611d7938c618f85df1e9a286c110880f1dea397c1af83571e123a4c1ca8ed50496183c0158db502561bccb3f88a7108a0f2446980431d920c0c1b58e311d79397e400880f0f224fa47b14e539e9e1d9c7734e0f8686383a727c60f25b5392608d84e49c8b39c42308e7c9c0b08ec416842126f2508a6dcd5e308b536b66d680b28be71724109821b0b9617ca6d6c213043602b40f78da18b92172c2db40b3816639747278e59095617342e585cf1c0a394c2ab84731c8a39246dc8dad087a3682722c5cd0b9e1a32702c5cd0b964f9428585fd00264cca6fac5c90b9a1532059ce051bea39142ef89a11ece20247a285130165392e9f48f309c8b268479849358902514227cc9350979110e27c8443108938c616282869c5f17342e78eb508c23c5a040c059010138762e685cf1d8211847934e1182620c6a707c3311d993816a1d8f549beb50e46fa4e01905217546ffd4570d9d37d64d08e589b6b183c9bb4dab8df604c41ab831a9b3f172c2e7939e943b26bc4bb4a1b93423d7250cd61f0b92084c10d85cb287217ca4e9c0530c5e112a470c6e711c24d224d2c5c90b9e11cc08b84e4934317242e6895d88e6153249fd4090ee524ee0bb8235103e50dca214939901220042e485cb0fc616d2236c61d007e4cca02dc5cd0b9e016c236845a923f172c2e780ab0d0a129a488c6fb063516e63de85b891e317242e585b491d3172c2e784a1093e0044472c5fb08712386a15871a91b31bec39948c781ce5392450c03d2c7d2216404880128721f8a42dc22f10af1e64a21485190da21923e3c82b0d4a08dc377c6ef08411f1641494410f33515c368476590da213238ac82b08351bbea3189068dd753143ea469788ca3c5c346c45b08b2003c2fc84368ca30164324c03126d9177e2e685cb0bbd058e09881628c4b1d7c9f445f78df24f922f9c1ef0b6d177e099850a8ab31e242a7454b9c3a11847084505906616ccad544fb8b5202e4115881d07f252dca9044f58f7206fc1f244f390421e84a6344b98de21e8c18244978b82166438685d728121dba248c8370f2d10fe4188798885f014c13d41cb860a235469240e381c60cc41998f9481c73e5c1a38fac809f013c02280e3086102ce27785810165038e01a803f08e63e8a059c5770aae12ac6d840758682073c028d33f04c9013e022843108ea00d4010804f00a201142188035008211cc7da40518a2e1b9c09383470c2a014480c943f114e22bc456893711062644281934925a21c6c2aa81c326ca404a028c615068e145c373812700a201d480a80b3114e22bc456893711062644281934926de1c6a059c34704c501ee1568601051501d61a3824b03a24d2499d88ad12d901be34284a480a318541a385170dce049ca1f93c101c6229c45788ad0a02140c9938883132217140bb855526924b4438d87190386072c0e287bd0f8a1efc3b38761033616f44438df512aa25d442c856309721102027c045086200d42399010808b00ec01a8041007e00840098011001e13bc30485fb0c3a10bc30c804d008a145c037806d203a405c9bd8e031c0a3e4c6ff90111c0213fca1f88a7115e22ac992932710de4d9c03a85f30be21bac27986ef0bba039480084a5094615ac26084c3096e3fdc227800500a2013c03d81c3039607142df82090f7a152a03dc4fb017901d6a1f88ab26ce22bc43788a7126e4c9c09385dd01ca4004252855522761412036c00f0022004c01080450a2a145c03781270bf618242fc842d00da429c824909b2142092c96d88a7115e4c9449b88670ab2420422e845f096e148c03d80750a0a155425290890ce62294315905305720b1414540758a2e))) (q (ReplayFast.packedGroup 6 0x8d447353659052176a9b1c175032d42e641485d2a15f3ac485c4eb39d6642ba925c48724950df6471837ca69b081425f48e791ce565299fc62929c54cee9978186a6671cfc1d38772a643550c0cb530b8272089a97dd3631205120e241819a8f7f1efc4ba52efa0323ff42568f8e8dcb1b9445252e5837e06dc28752ab804e3c14232804b11014a960cd84830edd4a260c28396a4d315143cb442f8c5e10ba927c22d07f226fa923c957120548963c6866a81c7096c0718fab065e3f420fdd34d092907760ee81fb03bd07f601692da833b201c3ff968e833306740fe8198a3a708040ec51c391c63b222ecc81f0bb146b6030828ca2e32b8c62883a3184d451611994aca15f45c485783332289463e6018ad502962d3a1f3c1bf07cd45f6032828aa233018488c469d8e7e1a7479c517ba5ca194a7ddc0e31f7545be39f8496a2db018c299845ea2bb08d439f8175104a176c4b3888b11c626bc764819706661dba8a8c81b0e1e1dba89fc825227708d42ed513587522f32895c3ad178d245645d8915117d44661c2828ca22b12b425e50578476415a14ac3c7052943761d38bc8a19710f429450c382a2065a853c131063142265e48bdf074e2b22839d42326f2243282bc82d28e22432829c7672591033600d80cc927f24fc2ed4b6982a22da2824c73f0ee540e6a0485daa06f06cc1f14a1d943a1dca814c6c90ee640864d7899685a30b443604cd7a0420fdc1f48cd6a043333c1f88ce29fff027c0684ff791be3dc27d6c13506313e7611e81ee9f2f130c9c74f918dd204941824f8787922f2a7bcc1250bed3dd65f08b4307f22f327b8c9ab0edd3db61458f6b802e0ab27aec5fd0bf20dfc81b801906391fae12a87ea91c3145c4704f4f8de659fa7a6c23129692ea62c18ba881031454040497f868a25fa7a2c3312d0101d60158074892f206c24b49a78c22269a79fc6a72c693cee19d962e9e7308c4a884f2b846e527a2ecc3f10bb13c9e20a93a89d1f08e47474f2380564b6a21fc411087d3afe2068ebe9e43039ca744f1b835a52ba789c23729a13c3e11c93f69e13163ca2c45d78b82175a782c0271c9d3bf61f995b09df708b4a444ef5848254c24d8c24f136125b6125896c92c30ad44b0490d905a24326d0c1411b4135b62e58d6c9de3023433a82969dcf15942524ee58b06508a771c75b2aa13b563188633102d3b3e37d83510e613b2639f837a9d8f0a6c27a4ec3a886556425f4ec1836a15ea75ec33b067e3eea75dc06308b53ae631c845c80bf017c1134eb79d6e435c19490b49d6f0d04195914a9d6b0edc1444eb39d660cc4197910e9d67434c1a391ec9d633ac4905834721b53ac6198832f22613ab62e780ef044d3aa611981969d4b08b411b8233143d2c86563815117692bee7528afb1a6e052c5904afb82a6053457d4ea5956e2dd40a88b969d433ed47e483291fc93a7e34280ab0b621292749c6b70c0d3a3e06f956d288139ae07086a5097d397e12388410bd1397637d872a89d71b0c2754e53815215b42524e458ffe201c3f04e2f905e1e3a5ddc58528812ee611f938c9753273ca9185d4974f08bc0ec4ba3904a562a48fc50b0bfa575a2fbc6e90605155e41282352a325682221c05b0852084c10d85cb0b9e19144d085f72c3e389c7a280b30052050450c81f11eaa07445d385571e62247c2508ec7010e3d8c12784af01822ea45d1844310d5155e2ab84ab17512e9e2e485cd0b962e9c5dc85851775387619a8f029bd70d4418c4051805a01426f0c61f06b609b26dcc2b307c9367e4a489aa92730d0419d8ee08e331c946044625ac3e24e22efc61f06b659ca2a5c87f122a22ba040c3451cd5016e02d808108f718849f840818b9a173c722405b8c8a02046ee805b0bbe37aa02dc645010202cc2a5805b1bc2009c307824b1cce10b423d8e1d0dce18946cf88a5114e1c626cfc66f1b3e3a3a312c5cd0b9e118431247199cbe0992312c47b1c3a1b9c2168645010202cc2a5805b1bc2009c307824b1cce3af431288a5114e393a312c66f0ce6367c756447b81021914a1c8ddc8103016c6f080270b9a173c7178625010237ac28b85151c3a11ec235861d1b7111ee50c8f1a810302042e685cb274217dc28593e508f6387400c860306625a049d583691d524d2c147854b05760b1479093af1d8518960408e2f00b63784013860f1cba099445689911d3e394c70a8e1d1d26189438c4081824e04940408deb0e0a11ea72ec3411cb93a7608d93f48a2357c413240818b9a172c08f81270a2237aa02dc05b01013a4e2e685cb0dce1ba46f593a108f53a3e78786731e413a0628b871881033aa40408e2e9cfb0164017936a9ce30dfc18c8019206d397e1a18e5c88f717342e78e5e810311ec01a80809cd7074c3e688e09ccf18a431589a11c5d056601681589ccb07b40424e5f9d9e118474e4deb8b9a173c75884611e2537862e685cf1bd611846f04e5d9df617342e784611d49394e2e685cf1dc611847504e4b849659bc45280032ba9152e2e685cf0a9538a61a793229c2f027c1564e158f124fa2191ce1506460cd47664e159dc20ca4765486990d2245a709c0492b7938261bf83169bbb02cc70489a51cb1367e2e585cf0142129a01ccd9f2c3e24e401c4dcd822e13a26d0c0391b3e07b46d04d9f807202cc70489391bba) (q (ReplayFast.packedGroup 6 0x109ab93c04911015c960249720a37b4b148de918b201e01243078880ae47184c3059188ae43184c440571fa16a06448ac4881804e2204132571d809601248d556f986a21f8a548c70515215a3eb7c968eae33201c3ff87e3033a5c62b8dc8070ffe1f9ab8cc7211d255c5e4148798ae2b258cb89d399118d5566aac94e6ae230694b3d570f8b6e1f9ab86c14d045252261d39488a98320a411a94c0ad9b08cc1d79704ad1f5b34b474771904e1dc42104815902a204cb85c1370a155c269b2864f0f315c1e32786d0974f069c2c48ba6ae0b20ac210570390561b3aa2bd4570d9951c6a389340ae0304c40b255259052530266ac2292a492dae66a8b6a8d9720ac36556ff8e4a1e42b7ec7250f255bee4cf947699ab0fac66a41bba82606ec9ee56f9ad9a08cc1168ac291370a6cabb47d78f46069444d87d6adef0c741b254cd900e1ffc3f1819d0e4234ea47bd55f11ee53325d1c82520722e8ab7ac67d0986127ab69c815102619fc15896d30146089a764cec904020f4ab79c5a915455bc684d84ad25412a4e387957d0ee336043b84a7b95260fec53d405380a609f2369c5a70da54df640d937caddf0eb4b3756ed8d265722b75c4510a81521e2d794869a37038406f8d1a83bf052c0ef56e98b52164c2d28dc2a36b46d496456e7846608a451d51d5a1c247541979154adcb08ec2ed56e393461f42b70c1510e26147a486c82d12195b1e40396c7033a502a49fc8250e7a24faadec6b708a256f2548c13d0a1d28d6b708a3515220eb45134a3587520eac51a56e1982629ec1d78a22adbf201c40696b5860e5ad41f156dd903e3b0ab6dd6db07ee0fe451c56db948a0fd4543445788ae019a431c86300f13a660078e9896e35a945b856d982be07bab6bd4e104bd5b5685a802b205935c61f78d70ad130c1cb4456d3814e5b2a6cbc82708390dde0ba8376967b20944138d9696432cf459056d18046009481656cf804e220412e56cd847608bc11a8ab6ad9719fc15856c38c721162a04c5f92d852cf6a04815316795b2692c91612bf63f92b63c72127f55b1631591a6ad1f2c941148b9a83bf0fd4b47951f03bd5b0e2fd86c09aff069c0d28d7e96df2dbc1fc8d10ad8319f4251409d813a026c11356bf801e004407d534d8e7a10f49a68528ad7b19fc15656bb8b3e31a2b5cc0a7044d5ade18393dd2d6b08541ca56b38ece4032b51c3a72d455ac62ce9442ad5f0ebcb3f5663acc6221ab56c1a7041154ce38788252a6540868108770ad5719fc15556a992a22422af1c1770e7a0eb4af156a78e0e1f8ab51c81b2d455a960a58151170d5a8e114814d2d431c34a44569f829a3022b4ec59f26290c3e1879036ac33166cb0c5699a9fe2f2ab4bcf212d2b24cc4845693826257d2b47c22d07ea1072a5bc599296d598e0d38858aba3180c30286c0a61308cc41395d10b460fdcb3189030fe6268c984568582960fd48e956818b8e3c6c3d3897aa3a708a48e9841cacff053411983f90b4e26fc8e9c9051212222c44c91d2a91305d439f9488acef0ea46094b6596ca2d8c1f58cb696cb0fd41f48b64ace70e541c98181051506ee0dd82acacdf207c0a585a12c31470e8e18894acc70ebcabe870f2d0958fe2378540ac6f1cf4ae74497846a125aa0ad415032d553e2c3954eac6b06ccb17c30707c5095612a8259072558ae33f8e16ac3308a4a21896712ca222c9c991d3a3a6065aa99d5332885585640387ff0fc525ee4ab897aac0318c4333523ba46a177491d55fb804e22047824e938d763a4aaf8c81b0e1a1dbaaf7d435032957b61fd8b66a53f121c94f55e382a21c44a4455d786b61f8aaded5bd2b1d575601b8164ab7b09643828606ab730c2c1ca55b1868a4632a1bc235029a50dca034b6982ee155cac585172b712bbe3278bdc955f2da45748aef02a62abaac4d2e90a7d1dd637c87308ee31dd43f78770aae706d4287555187da1e8c38687d4aa8b03ec113490d84760fd448655438e221c3c647553392ce25944d789a30ede1fcc98453a98a7e4ea429c55318a1a15faa90cf1b2a063c82a8cc15116a954466348151180953a60a8814d16dd50ae11a81752855534e386870f1605226e44d81d8a9a31c4c60954c78e1e1c3460448898b4605443898889032d52de1fb9072a96b08d476152fb903655f41fb870f25f552beac48bc8a95b17743c748898a42250c44441dd829a07723b2c7650181527e4d6876ea91358dc3b75463904a176aa2cc01b003203eaa15d4370ba94dee0a583ad104a4decadc4eb3860e4d72758c185073135760a583fb2abe16844b3896511164e4c0ca8201174d038e7588eb308ca038a0bdc17b0a4d2e066ae942b170135760a5814d1ab950ae0a88bb296d350ac5b48b62a857052c0a68cbca8335064a2150af846a08c452e4fbb904a32a25b8cb71029a348a758ceb1215e50ac8cb486990d201da071c0e31f7550ae1998347229d505644789b5209150260a58b20a7ef207c2cc9442a7eb0c1c1b253f189e2149a9f2c7ef21954f6611e8eaca78316841fc9072890705d41d3848320914eae2a18ee2a053208c81453a982fe143a9d0c30727b94dee1009314a6ef0c1c9ee821507314dbe0ba8ec890a70534754484990a621229b6c57d0aee06e4286490d8b3e505448648e7904a239a9b5c73d0a5126b64d189ac91cf) (ReplayFast.packedGroup 6 0x145c3738502afc300ec06757df8c1e3c14a709658afbb2e045714ec987420bdc39f87a31d9226ac8a84ec991be23bc7645379af064de4b8257db836a09042d781f2afb301cc0ca55418b1e5502bebc0df2a0d5f563a785389297255c4a557d387764e32b31d663032d1af620a86bd102d5f0611e80c903e906f60de97c0afa302942514d978faa53146cb57cf88d65f0abe6c3b917715f2e1da89daaf8f06fca5293f92f8d5f260df97c78f720f8abe2c9c91216107a0efc3a903bd5f0e30e8430af8306e400f57bfaf6a3d4a34ec3a70d391076a8f841caf7b5d5440b54a5837e5292bddc7b10f6a181a988c01126215ee6162917caf6f10146f457b58a32395a991c35326455ece41b97b18e9e1e3abd7c4051e29006600c8164af5b26c415d82ecaf570d1cba345ab8b8617042d544fd8b86171437384fc8b571f242d544058b8e171420257a9a64a57aabd3c04b08915e9698d8095053206a442243038de60c0abd1c67309295e86234968caf3f229c782579d922e22c478252f180824bc242dc6a50b36216aa95d3652a5614a234ac7cb0c221a52221c0e70885470e0918121024a470a32fc71d0e463a4a320c4130ea2205a037c0ab00dd019603286408cb7197c32d8606af371d3c3c8568380265a0abccca4b00e62b32320c64108b9534637f83168e031c34a6846f78e021bf440b46f58dee1bd440b57978c3e1ccabcac7a10b1a1f42a27c15f02c25092a24c81f0b321c4c3d194490ba53bb6073944e9dd73bb47758226a8e320b4a385793a726240c20c5791905651c2bc7c74d0e96181abc6c421040a24144459562af1708dc1d195351e715e2641d83bb177156ce11b95b2af0f1cf43b955b3ab66041aa2ec1770e7a209c2108905111625344d78ea92b42145c3b7536b82ee4daa9c1d45d2705558e1189562a8b7516cb8257818cba5e02229c7ad0f5220142a38e2f0e464ea422980d6af0b20d41dd96feaf0720a4ad257818cc2035abbfc82f0fc15df641195a512ce25a44d789990ed65dee3fb86d0aef30ebc9a057778b2e3812bbac71d1c5d14fe3a7853e8a0f141c2bf575faebe316ab61c4592d865dc631e8816aa87550cbb84d77ab9a35dabb9c621086d5dc66098c8d0e2632b2bb7d3d105a55db611b9740a043193c81094e6aed71a9ca735707846e107a6bbcd8507d235da464c6a705862324a73c8232e0d110e35694e708860b0a9a6c6a51046193c3688997133a25349a65769935e21dabb3d5b302094cf6016826502ab4cf40aa534d92664d32bb2c6f90a115d8e3529740aec3085c0f95675996e59d4662575f991a193c64540e9841e085c0648f9d2db20584074575d807e10cabadc681093d5c264119708aeb31c943f45757904e51c611d9470aeab197c32d80d6a92f231ca7384439266233a0aec4431435055e41594970835000e0ae800302ad3a9e753825c90b720a442d5753840612f2ba8d2c708ca4a0aba7c3ed16955d3633c8f9d0b7d5d2e6178b4f07d6310aba4cb4d18aa0fcc6164b998b36160c5cc497f8c2225fa4d3c029134d4f9e15093e6adcf08c4b734b3d90462cf20b1c35302c556e63aa95b8a6df0e9c9b754a98d5a52a2ba3c02704c55d163098f22861f1ecc18752898eb64a228bec64122f93e5e33e8f9689f3171c27c5509882a5422a89c1752a255d0e35f86b305d55c5eb8b9364ae7f16047024eb9898e3ae2af7c2352bdd18c631886190cd15cf65a88c3107d63112b97c67d093d5cae05383d702720702365c2330d955ca62288ee2ae33364c5cb85891b215b7e0cd945b0831067608d86d903390e961d28c20ad93208cb1c5601834e069461c4dff905237fc85c54b58c760a22365c6cb2e09067623d819c85a3305c1f58b48833b0674a5a41bb9886318c1d78ad4833b06ec08b82b904ae201c3ff87e30e4219fc0ce82d70c0e18e4392960105a20b8418f80fd08e610e400882b12dbe2704b6456f9ae7e5c12b64d23122b23f64a579216933f0c1ca0942d183760b8408b88070ffe20340ce87e305721c9412b867f05ae5c6416884390022267c15856abae5e3142168c63b05a1575e6218e0518bd533639287e2837706eca5ac19d086152be3078465009622029c5cad7188a0e8c60e51d3829a474a8dec5810fcd44f65e68ac9075e2f7a0ddc1bb23020bac4f494cc837746f423984dd09a6118c40387ff27165c6c2c0839b227a06ec16d973ca27b2034b95971b0b020e6c89e8bdb2e7a2f7c1da94af159144f61cd971b0b02575c406972b063e03f440387ff0d3e52d402587e32e420d448a59413227a3e1cb6454b597ba2f4c5ed973d17be208c16d8bc51592039ca5a51bd900e1ffc8de938b8c624e2c3f151bdabae5ca42398463063e03f48de55d7900e1ffcaeb41bb900e1ffc33f96ab2df206ea9bbcc451c0a31ba5b5cb6b19b9267e9bb83c28d97267c3655741ae7e51da67ecca918a20ebc5714cdb99b6381467e573f933e5c0ab9ecbcd1c0a2f6a8c0c243084d42de8c090b70a2e464ab94c63b2e520b3412182eaae6f5cdc1e1573b95ae31cc1d78c44a26f01240259136ae030d9cb808362ae730d9cb9bc37f06c95cd631d82cd0515035600980d4ae671b9c38d5731837e4f72b97cc3d07d62d72b88c3eb2e215cb66278b5b07d630ea42bc82910ad5cae3928e2eae530b341758289076a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4bb984372eba436485492ab2f3a03f443f90d7096e571a036c4ad08e647c4239804d21ae11cc25791fd287211cc23a94450bf617f4310968723fe11cc23b8475086e10a4256862923ee480c8a58fc900da1b9c055979f1722471221bc04d095a10dc234847323d110de21b80752eba434a21bd75d21a901d6b4684c1086e003c008946f08b901b62398074809b013400984390c3217ec219801b16e611ec256806d00eb358c8ff406d809a004c98c404d9c962dcc034847b028212b425780ad00da01d4b088ec51a5e10c4be18433009a3a148f74d2f88e601d60368d2f1da22dcc23d847508d23bfc8fc914f024e184c03a91de9e5b18743994eff8052452c8fb8f2d23d13b465b9806908f60504056960f08625f0c219804d23ed34be72584ad095e3b42036ce4b16e612b42578ec500da2dcc23d8029229647dc125842d024e145c90197c31a5e11a47828eff23d101b65b98141095a02b4b08806d1d0a1bb2796c24b1e0a10b40938eff80964aac45380b110893a162fd847b08e65e842198011008a128c8fc84b71d0901b6034847b23de11cc21897c300da10ca762c47b0a1a3b442958ec51dfe4d5cb0891f29dff58449024ed1a3e24d5c8fe4ec58a1a148c76293571da24532762d1471d8a4792768d1eb1d8b5e74af5494f929e22ba725cb7308f618142fe8439086200447254e85a292479c72ad79d10fd392e2568d631a5d388e992887e9ac711a423991e9229647c4251979d1a7b12dc43f4d2f88ea11cc8ff4b73895a12bcac18b73170b10c4a2884330bf63f2c7e28011008a3b9c7e34b7388e63f22509c33106860d1c8684a1194220cbc1a091e29423440419490de92ff0c7caa148a381c208b420385c72e0a1f1c48496ad120e2664484893310f620ac11b95970d4a038430584bd020a19cc057869b26065e8a325c59b1c090d7ea3a810285f70fec38787da83b706941f981da84ef20bc36a97bc826704cc77f42238c32586a099c211043204cc72a827705a2088c0e7961f1c450b46b0f81ee8447088c5a38277026639541a0832b1d0a59847684277826639541118411082610547b2834505a23a1401686152cca099445388ad116226447af87cb12fe34bc5088d271a223d04b068ed1024a1ba41e4827685a33d9440588030fc6088c97881331caa0d1415b81331caa088c20882110432103c5b98e228267088c09993c51d09087e315953e826750e420882230826554c76883291016200c1088f65026617a47a887e50f9a357c6b285971aa104ce10f8f4102663d9430a84110446104caa98ed10dd20ca44058803082a57d47af87e31c461f2c697802b021260845088d271a220bec45388b104ef09dc762421f9eca104411184132aa63b44194821f1016200c4088415081e13bc29e8f5f0fc61f2c6978d3d1abe358466283eb09e2284c5c18d631d5e192a111ceff11463d941688ed12c1a3d0418f821f0446200c1088219082620442078f5f0f962e1472a8e4b0dce145c1af4e4bb04a3a125c2d63b0bfa5112451c2d11da2104420986fb063a0dae009892286bf1854016965b0e350b46089821f1016088c40182110432104c77f88a31d0a0b441af83591eca3bac1b58f5f0fc61f2c61542d191463a14c118e551dfe084410c8e2303de073c1688f651dfe202c4018f5f0fc61f2c5b042d19caa3bfc71181cf042208640f788a31d0a044c10f84110446104c207835b1dd60dac1688b8491470c7c7c388a314273bfc76283c904b6044c405841110063d7c15c92d70c2619d4b0f86190fc63d947ac86e90f9618ac5098e4a91473e1c451802b056a388a451c41508223abc7968f5f0ce610ac12d8eff05ea0c7c089824d0c26099445788b110de51f47b283650dd2228c31595e51eb151f6309961f1c46023c25697ef303e39527c3ceff063e104420a8f871d8a3abc15595f305523d7c796866f1c46004430984ad28fa1f2c4918f649f0f3bfc2088f86b04b0d3477587931381608e20a840f2c056086afc83292636229ca1f581f811e19cc194943f28fa229c457932710de1254060855507e6577c7a78f40a9d71734a7553c38dfe0c725cfc81d2785213e3738127173d07fe165828a821318544274103820607fc084577b9046241448389af13325dec3b9581d881605d444e581b842a0f8ac0cd443128714844a18964b02f20840d385952cf5526e070949ab02b4bac4b485d4b0271ebc9de56ed903a5bb2c08c83b04864e32be9c83b2fa53dae14482870c023daac07c83b1771515ea2b94409d930fc476457cd90765f329c8d3911e415ae615480a32d7160361da9288b0170eecc04c7250f29601e1dc98058ea21e5a3ccc6a710521e64bc1580398ea1c3463954c7a98e3052c00ca912b1d2ccec009677166560061d583af15fd5ffe0cc9535846654d2181c12b06055ff6307825eaff71d9c840545d846651726b5cb1d1ad60e7c699533ba676089abfccc730c9e31c2afbc02b04ca57dc05e57f78c0217ec33357f59dc645f494457f3882a20f435a8816a617104c0be930b2fe31d441ca5633836207ba13dd63304f5580e15b9602afdf00a40e780c0afdb184c9a99744afd71044209834f06295fa6119823714615f9e33a869a974b2e946db85a11b655f96127808d10895dce02097729eab26847aa57338c2a596cb9957e3824e) (ReplayFast.packedGroup 6 0x1eb4648589785c62f5aa66c82f29995a4615196910c0d4ba606580c725d14b9637c92e527b9511e11c94468ea714e4771875306315dc69e882d91d5d5906b20844a8a07049c281559b8f5a1f8aa40c5910d4a5202a76c80d0ffe1e42a2ac33504bd3a9e1258ea690a3041c082804b0046023c03c88510181493e2ce959a922b08c4039945529cd196601f94ec8caf245402945eb8cb217ac32b4d9f8c725dc2217d32d085d273e2788d9e82f7273c0bd47d987f2493ca6287d8803b16443528693103a1e84a4089c70fa1005600e801502d162562d087c4adbf08ccb6f58938cc61d3c2a38490b06f0864c1b551b903a546ac48c237084161e64109878aa232084a88583f8d4e60fab06c83b2c194de611d9378afe7183cb21564b876e592ab72c82d2dc904260158108afd308ecbf457eb81425f82283c5c92fe506e60dc8506aeeb1d2cbba407588d201d2adec1312fd550962ff942496d308d45b447d787e61f5aa0cc22f283135761178d5ca6f708d49bd551384a2544a369c2290da5077e11981de8d771aecade5309875a4c22b42c3a92d0959be1fd966eaaa32084aa856d9835e5b628aec3ad22b9623e4028398b11b07dca1c87e8b11716c4be05889890e525ac43d13f074e56744b354d79066535ac42c20d0731581e11793b487ab242420c429387a60a4c1ea550f8de6581c7a7462d847e543a149c2930c59620e36e82ec86eb0b64274437387a20dcc1ba93d6b1031a7c377587f81c256ca74dc0e11d3561f611b9704aa4f3ac42a849b3aa4e26cac3dc21d05a55d8e11b97628bff17fc00a8438b0f30fb4b8349cf9296273aa81c4872a05498e931916306624772c3bc7ad0fc9199e36e8666b0eb096412b94128d731ae41694e9b904e56ca3edce9b0f2a1d441de47d98fb61fb43ec585d876a2ee2bd0c8050ffa5e841f150cb887a24ac4a484bf0fee432aad4d85d2b5161ce4129048ab3b1cfc0ba888b11c626bc0cb936f0ede0504ace58718d7e5b02c37c3e307be1a0c70b47818ef21e0440b586d8c56183c32a4155868e25b40168154aec320343ff878e8dd7083cbb0441b90421bac20d586ba56e42342569292b0d30fdc5d558678afe15e43d685be8ddf20ac377586580e656cac31c8292acd618641495ba9d3720dc74d417b8e9205ea9c8c6a727225c0ab7fc82f2dfd617e106938ca9632564a5889ccb0bb4bb44ac4dff8d2637fab3ec407034e59f2c2dc751072d616613a981ab0af162470256638b860534b3158558b3238124b8c79f0f3a25c224bc73f092d614e4189098acb7596c0f94497874e125ab40c40910465a02c28c8250ba5613e1f5841e9093212403c497b8e7a25ec4e7469d9046193c34e584d84665c128e9c827075e474ab40c6a52d0105ee278817aa86b50d42eb53618c1a4d844cd57098d4e5c22ba9c83f1771520649988ff090e5d4ca40541b87e6506ab71d6e312c9612e41c85e8b02f0fe4c0b584987f2505a46ac6f311a9611e07784ccb08b2084ad95843a776610614882b8b07f20ac36855cbab960dea737ce6f2e0d60f605c8e8eb07708b40d381d8b0731e8441087d4b06f086c40b58358ea20e4a46ac12b07920c1446a93c6b06706cc1ef559f8496184c339959f04c960c61a18341225160be8eb8331246960b61ab918cb057009c309935325b5606e183839307222014c0d582984661dc2c13c8050ff61e4ab7ec82f2df9014e3178052b04b20143f158238b0a5482c10c0df303f08e4082556d8472548eab694429e131684117881f1e12548ca2158078a9a12242a04a1394262842bced79d03dd5ef61c3828caf43082c9c6579f8a92397abcec1b306395cd611f8426addf0eec4ed56ad8d4a5492a81d4852a0626a2b46c70d2f2957261f995c89b5b02e46d65687842a08340f95665876e0c72b30c39b06cd596e9ee87af06ae1f9296cc0f925b1592e18397f0ac370d0c8a5560d87721d442098395072608840c09735102d57ce0d7815f03e5579633185472f65571ea5d975d03e1367e39e83af2b42367c3b7559b8d2638029bec23526fa566c9b753c1a78231baac6d58d06862842ac6d58d217a0cb4854558d86560d148a9555387da41caaa2c7270f294f065a893c118e9550e18383c4aa230fb4ae4544b8b4208bca25547d8b3a165c647547597ce52a46234c1987520e7c60c546f82ea0e9cac654638b3231d29d2c09d2a894e0e27a8adea6070eb4600520587f65bba8fcc6f90e6547ce19e833524b947c66298c3f07da32b28f5c35d0789479e4178796a3cb38bc1e2472d8bf61cb27e3c17f1f8d477e37c850ea38b20343ff8796a29f1c743918606a29346243b3918ca0a7414c96251479076601a86dcca9075a304286cc41501e202a411350d5aa222b5a869c17f0a7943463a7875b07813f2e41a90989f8f1d3c29e4e5d9cba0d827e2c0c726213e1e41787e3100a38ba7b2c433008a10c27afc2610cce48c27acc82927053d4611c946292631cf40bb86a501c212f449885269e832f3c523807315913ac63ad8eb09dff15945484ed1ac963492479c3f105ee555c47995469d8b186c9d24e858d0215ac2524e4b898201926b1c3e31d5d34be37b850e970b029426284a096e715acbad44378ada078c2db406d8dba19aa026c06d2eba013403684372c1e436a21bc06d095a12bc5c284af009a)) (q (ReplayFast.packedGroup 6 0xe42e485cd101222f45998f02917b199c76683231cf20d1c7218131063e137c7aa80b32bea3862404c3230cce0c7c26f8f5506860d1473a8e390262202405995f51c1920261918343007217242e68b331d110c8e18f93c480730c8c18f88091df23b841a183451cee39049f9803890130c8c3338ecb0442203c6c4815d04ea0e5c45e89390646199c76586fb063e203c1108d8902ba09d41cb831900260c5c30f880904e5362619182250442084c10d8dbb1dd52026404821b1b71199e191831f0cce0cb419583291b4236246df8e409b4339b474b8e0f1b41362670e87871b12387430b878705ea08844078e8902ce0f041e2839905c6500a70ec4df1eaa00e46ee80b31cca3832333c3230cce0ccc7708f0b1c2a3c0a333c2f50ccd383e77c8ec51d2d199e1918ee11c86199c7078e791d8a00e2333c31f0cce390c26f8f550166399470c466786463b8418f87870c2e54a4301866686470c8c73193a31c3a0c941908e429c3b0c7c1918e1d0c3609c40098e631012086c13682b307ca24449d18ecd066e38f2731c323063e3874731833f06724fcc7214e638646387418f93f31cda0cdc7854e1d864600e419f83371c3a05747854e1d864600e419b833f1e160c8c01c8325066e0c7c13a839b1d9a187c4078221072e202410d86fb06320c5c0098e628647543c191815d1b763874744432387360c8c49c48d98c2e2362b2fd31b1a490c8e1cd880f044209d41cb83232a1f543c74b83391cf1543e19e83351e150c8e1cd88bd064639d41908e78a81f0e9cb184939a81e24e472083351c85503e73b8e39066e39e27b1cad50752310a6e6c2250442084c10d8dcc9c1f383c78583291db93cde31b86689e630f24a874e1f8c9e2d7a6e6ceeb1be6064472c4dbfa74639da00cc00f003136ee3c28d8988fe503a599c78d0a9d137e2e484df1b7631ba58ecb331b122c741d68d329b77172c26f8c690b0631b203fc02f2cbe01fa4d2c5871b7636fc2c68db28b0f161c2cc85831b7923a60bb95ba8b0f36dc2c38db089bf23a426f85c90b9e373470f44df8b96173c26f849f1e6e387c4d28f3080b70124025805a9e6f12a42e785cb09be127c70f89a51ec53c5e2348f169027003cb2f44df9026202447486871c3e00ec2fd843509be38b615a8ffe9c3f387c71684ab1e6d387e25784a91c3d11762198431001e17e422e58a78b3a3812a72c0e129c9629638985a70fa92a4e1d68a92a97f207ca5f585f876a5e84b5a83950ff6617ac51c3bb23014e9e00893a6b14300bc03e589f904216a405c81de8e3f1c9c38f8606b13345f4771484f867e0644427475389ea0c720bfc75302fe14eac4bc90f2949623e2ce9416a19f0d1c8675873903a1a4cae9583d90d657f2babc74f0f255cfe41486d0acb7037ca23562f8d265be2ab5c92b12c65e0aa86c59f3079531639e83ad22a11cce0ba81770cad018e30b873280bf018c02f541f8cc2197430347d381724e2238ac81d0e1e0eac3e994c50e2932460df87b92c5d31760df87b92b6e4fe41f14c3781561a1415647e5ac6a0c1c973988e89f320bc9c3446d894a1a043f3435b86b6312c2c085b30b62324c6488c6b0476317464a93b512c625545eb846d17e255aca86941f186d11b65eb835b189616cc649823b18d6160462e8c95276a25bc48589691332258c27c839b105a17042d88c9108da101c3f286a7307e51b452c8645047a0324a178c370f4e0fa44ba8c0b0e6e1d8cb7f8c96aa1b2f5c1ad8c4b0b66324c11d858118ba32549da896312aa16c464880f92ad61afc61b948f090a133416b8469279d31761ad8c4b0b66324c11d882d18d616c4648858118ba296426c8c792886258c4958f2105be2fc262ecbd70b020d6c62585b3192620b411d8c6b2886258c4aa892b0b62324462e8c791e363c8461b956b17e13176268858106b6312c2d98c93105a08eca21896925d6317416c8bf112b201cc56e44f986b613e4625541f9e3631e2236c35b189611b4a0f85b319265cfc56e839b07520ebc1d18c0b192e308c41787512dfa542e3c8847f0a99507e23687e8a80b0ebcbab47db8cc61f6a27cc5b32e7e324a236c4f9192611b428244f9aa1635b4648835b189613e43928c0b190a160cc4c49fb8752381227ccc9706b6312ca858d6d19222b741d7940518d50d6e27c835b186d13e64fd981286b7507c27c8c912e6a2f5c16a8bf118d60d6c64985050f1215442678c8518f2162ca90541f93f61fa24fed1690666450a4fdc4f9192216cc649835b18d513e611f8835036a35b42d8950c86b70d6c11a8adc86b716141ad8967276a627a1adc35b2e6a0e6c44584f9104a325c1dc8add184632140ba90c289f31614a2184f914b2625c64a87e517e20b545eb47e593f627f442e8879186d13e61708bd686b75cd41cd823f106a1ef40e18c0b30ba5f4c56e8c23192e05d439f8c6b09f2324c11a8825312e32549b294bd2b76621c4b38963004a0d341ad89af12aa55c4a0f87e530e61dbc61b8c910c9a06b43d388e10ac113e611f97d30a0a596c27c989fb12e3252b2dc4dd0aa113e62d98c6b106a6174611823f2fa6325c39f8add02ea102c52c938704621a746488c5d099e321463c858b01c2121c352968109f230dc0cf965ab13b03dc00f589b840a066ac4cd42312de242c9a083a915b91f962c085850fca) (q (ReplayFast.packedGroup 6 0x3264c56c3af28b962ae2d48b5a8eaf1d5c32158a9918e301a9e0d3c1188962862088226827f0c2409f514f8bfe453c3f1585f8e1a31228bdc62b22f641d2aa1c3972a860e62427d2e707850096012884eaf7b0e240c357b1988651cc62f5737988651c462f4c1b9806310c1ce8c1aac0b20dc3c788112c09515620883d728a95c56b8a96e4ae3f329ca398c54ad870f64775445b8072116c113477f9cf25e6c3bf5605906e1e3cbd996c29edb5f0c3ca426fac0a4c3c01e981b04de17e47b6570b8b6e566c2df56c3900a1dfa7b6c5fb1ed90f7620981850eb6089c1ee841cad732b3456983ab15c95a4e80792c5231652bc94056258bf610c2b0ccad718de31cca028c44ac13019c0d855f58dea1a5c1b255ef8e9e061aabcc3a714995566530807318c554ce7bc8398aa531a1c303550f814e0abaa85c7b70f66507aa84cc3b0f46329aa75c8230ee553a6a748ab102a62bd2a68c80d0ffe1e4a7c8d1211f2247eaa14d4290f221d441475455844e04d470c43e78f720f9a781c0171e054fce37b850ca7d308d4a9953e38dea1cc42fc875ca787375c14353adac4a0c629d2cf7908394cee02e828ca6732b5c5a8932f82963012199d15b22820ccc855530b8ea20edcb7f52d5905e1902909c0d525a947e651083a3149945a61d18c2aa1b31734146417f921e05fa833d4eb0eae181a82fc5532f361532823c235144d3ffe8a794ec9d973b2c8074d1f9a3e3e2a6e4d06720be12a48324dc58dee2f0e09b850c976b37146e485a117692efe5e18599177d3de63ac87550c0d15f60de857c9ecf1a0420e4f5592461e5278bd5ef22753c2e302875c8f071dec3c1841c9e07006c0c34ef98d2e1cd2775c77d0f161072770c5ff01ae533276ed4cd100a5bfa76ac09f30de0aa2769c7510f213b3631f97bc9d9706448934ec59fca064487c4e97b0ce16da744c82f0fc539e640287fb0f2139de0f581e5044d39d621f891d0b6939b6b9b83c49ccf1b0cb274e6580763ffa731d213068e4382189c3130c0d396626684e89c9300ec06845338dea181a040c0250101116e299845a9c870cfc8b44e41813a034271ec0a101a1045608a810b044d28e630e91f8945b28b451c8a2302a6287a51cc14d02a228e2516ca2d1506052c5204e399c72411c30590449c73183c30990a29c6b1ab4aad457b837a15ea5c4c135030d19965c4825c8c67616c1cb86330cc907ee33981fa9c4f0f5c15c4e1d868e497270cc6970631129e34084a68ae715ccc1b4e1587ba0aba709c3dd0561383e047805a9c1b20ec3c94df5836e007a6f9d5592abd04fe0be813e942713d454849fd942627f48564de782a20ea441683f52c31377e183985e8f83206c3f987c10ed93776a1282d2986f0b1461b4461898211826ebc06100ba089a6e6c2e1078536fe02584650322009403c4dbb86663de26dcc01b02d1368605382269b3f08fca174ce599d233943498cec9b13128c25086810af534be3a785470f2d017eb8f8fb4807300e402f407d807201f25c8c03931412cce01c8d9e84ef00e413b478180721e0250dc03929a1268601c90d8931300e49d24885807234ba440c0392675205e01c96b8901f00e49e146bd80721af2400c03926151fae01c970a813b00e404e46f780721bda37ac0390de91dfe01c96c28c8300e432046ff80723b5236dc0390db510fe01c843e89ef00e427b469780721bfa312c0392af104de01c81368be700e4a8440578072015a2e7c0391311173601c93e28b9700e43f545c980724eb22acc0390efd137e01c933888f300e4997441d8072205a113c039044d0c8e11683eb083a5072110c03903c24ce210dc8390a8a5ec2109c123038a056a01cc0390b92173c23b8e4882bb58246da40b3839e57da02dd43f0056582201cc0391be64fa410980390166016c3af821b0f0a286c0ae8de70c1e61b44c188b128a9086e6fa805b0736200440784788073016c2e4803906460e6c40085cd101e542c9f4403980b60e6c19180b30072137c7aa85c90b9616d42db8f670442070c30a88851b9a3964adf80072679084e2e485cd08c6153411040b388f62684744405b88f6086c109805b0ab2189470685f30165086e34b802700b6084c01c85591436399c9f4821b1be91a5e31286970be705042f946978c4a375c02d82130ab202ca312c4df0c4a3d5210dc4630ebe538a02dc05b044237cc23d8e89043600e42e485cf1e2e11d450d84e92e8e183c36184eb91524c4cb27421b80b637cc23d8e89007203f478b8475295e286a02dc2211be611ec74485c90b9e086c01c85c90b9e399c02d97470c1e220445480fd262613ac32942219be617342e7846304421a5c50d422188c6088250cc6f3060924e616282b8844b009ca7142218b92173c6ef421b9bbe286a109c2130442089410d89391bea3baa49cc2130442089410d84731dd522f60138e1288f311e43c8426b856e09aa404c6e7172117ce26f85f31ea9199e23f866a8c2f180c39845598b921734599432389be28647aa40398c2e202401c8667063e137c7aa83230ab202cc6ee8e151da65a4c7134559901200e42e485cd06821564781432390120c8c01c85c90b9a156474446179012185c01c87870cce3b3c70a8ed290130c8c4048e971e160d047b386671dba39b40988039063e137c7aa95f527d238d43c680b29013) (ReplayFast.packedGroup 6 0xfe46a8410d821a64ba4fed58d13f92e56c348d8b07f62e52c34c3f530d164de6478c49311e3222c77c21531dd06f60de857e805f00bc9d380d0b26b2044401878eb26755dc18e5931989251c46444bfd98262ff41d38accb1b360042a74135826a6362c97c47902d1601641c9804b25b0f141de883932571d443c75925b24a2b82c94cacf073a2b4ac93c81110061e42c92caad159a2b442ec8ae6b24719f424f5357980251c46074ee79dce18149ab45738ae62212c50c139026a628418b57f9aff2315ac90c67d0949647e1cf8c28a2572f7c8958ac8b23b20bc3c858d1906a63427b3d5d10de919f633e8f66b237052c0cc59198cfa1a047755135a26a2b22b5cc23d285d4c0eb5c93032cef0ebcb3b5303a606314ac8bd2d50779645632090d8b2271a0c33f8782b22319041de58f3b1e63142a64c7f52991643ebc796fca95b20e4a5653a588264e92b98c3072e616436be4806eb21742540e79122b21316c40fb4add887a308c62583a315b945a68b48c54ac8b0f5cb22831c84ab1d4412a5907986231141f68c749dff153c9ae8eff2b1d19a630085fb0cd164160d99698b20720143fd878eb20301bcbe48eaeb1ff2f941d18acab1fb2b6460f83a3188d63ee1f68c3ab1f32b441f68ae6b1ef63d46249057191163d661a8c4907da323a108c21103dd530635394c09c3f387c5ae58f38c9e314a3ebc229029a169c3eb5543860e0f8c40295429d634d145488eb0a7d7004c9f558f1904261fa983d6d50052410268ac9b1260e345213dc12504f52d8e5b18cc507e632dac77c20d03dd02ce1a080b2804b145c01249cf904e273ac52c3fb3149430e11a90c2acfb08b4b3e56a190365a82b19c5ff2c65371e2cf8dc6842700a41094453af02114a6fec03d1bf937ae37d8deab17f1c0cc5f41b98f6206e2c76c5650bf6129400d85fd0a1d63ae2ff86068b9b09d42e657a58c7e107227fc34709fd39be1158e6eacc708a4b31427b849a09eab3ec5c32cf95a861d396a0ab33093cbd248f1846623c28e1c40b23852da64128b6885f7206c17d544987e2512212ac2552b3156062ff96c6aac356046e38bb0aa530d041a190f0862706dc1894bc18bfe54a25cdc1a52ac12dfe5e08b9b07ee0fe45bf514d86860cb48a658e9989e303c1d48ae0b1cf312c21e8c46b1cb0e5412a92e6b1c70ebc5a658e18c02637e00b828a9ec7323462483af15b536666278ca5075e2b8269ccf6318052e6e69c83fb17352f065e08d9907ea35926cdc8251b356376b7892c89b2f206c6cb54ab84aa52aa1d2cc8d074a3122c6dcc6f20ae3112189c5ff06260f92c6cc139044d5c66b8c8c5f20e6310ac6bcc35190e31dc5f798231911634e5a78c6507f2310ac65c8370f215d3e60283f718e948862569220ae935d24ba75169a2d22b9aba4d74907f20fac620574f96c25d3c5a64dc78b4a16a46e3586f861a0f7a75bceb721f2458419791daa48349648b08fe5295e49028bad041095a45d2bbcc7e92b3616dab89cc0f194e0fec5ad431385460c4c1f155edabda3f9a93ed2bf230e49f4955900aaa53502ca944e0f895a383ab71d75527f55a6605382b0ab031744a2ed58128b959d65bb8d3107f23512af6d25f22c65f7c9214885826e2212a2ecba50b32166c5d55443903e5b8ca21542d8e9e479a833c3f717c13b962a981329d7f2b245ef8bdb11ce2f2266cd0670839335e66298d319712db666b96748f6f2db4af68ce28a3f20c43f344e199ce51c466c44d981521282173cdd705150b9637c836485bf159c2da426fad320b9c1728bcd31962b241378be110620b7c5a183eb07ea2f2c5e3899f0f5e4e840ce820b042e4b541ee945d17bd0b7e172826f17c20b9c5e682df178a632c27084d917b62f4c28f8bc707d20ea45e5934129fe5c4c480451f85ce0b945e6826f17c213845ed882d04665a6420985ff0a3e1084bbc839b17be3b743a882768a3f0b941378be1033a13845ed883105ce2f34119969908262424480896b27323afc0bb8bd70eb610743d68bd91dca2f52137d69905ce0b945e682df178a632c1fb83f907da2f1c5a18bcb047a06ccb1a83070ff6201c3dc87b707be61bc5ec942d05220f74a1793d30c4a13645eb8bd5028209bc2c0816f17a613c446388cb11162514754851f07361c1c1b1569989c20b945e48ac902ea0b9c5e683a304662f6c4169341121224049cc98d71d7e2d0ca1b8bd49d7f0b9416f8bc5319613645e988c71d7e0a441e59698b1af0b945ed8bc915920b9c5e683a305ca0b9c5e68be1268224244b5823327ee2f52c6ac22d08415c4e1489712b1a70fe45b158d18f5a1072682d4711a09633ea388af0b19b057c0b0801e96db0fdc1fa8b6cb1970b942708bdb05ce0b94a398bccb1931c445ea58c782a22f520aec02b02b963165e68bdf159251761d78bcd17be2b245eb945d17a9630e5e68ac907462f22c60c2750512173608985ccb133330ca388cb8ab3f10acacf456b8ad616d2758d8991d615c666328c5f0b422d3a5cccb992e3162ae2ce98aab17f0f6c09c831cb17b0f940db8e1907c162ee3dc9530b1733c0c113579daf3a0d92c5bd62904c562d65708c4f07463092c59c47902c962c6b5d98b118dd5aeeb5d8b510b2e2d52b5dc59b2d755c466278ca518762d6c4139710b163326c2c98b5ab15f32b45738c55191e)))) (q (q (ReplayFast.packedGroup 6 0x16643839789168614fe0a6981886070c0c33f450397b651c45e6430386ae11c41368bdb15922f745ef85c110520c0c5e7864f227648c4806896321ba3d046ef918105b62f2c5f08bc52fea1a9cb1b8bd686072f6c564823506ae2f7441485c104da140c86e8ddf17960c0c8c082db17c22f14bfa86a717ae1cf4ae7951686074efc281871f17b60d5c5ee8a472f06259c4a68ac921ba258c495855b1dc62f5c9b585570e7a05dc238896925d6222c1d38463046a27ac136831f055614fc3b3864d09d212dc1818fb5032a040c0838fc304be00ac09380dd2fca229a181c31f10fe245c46d88b106063c148a5982d00bd14fe5ed8bdd2f0625a44cc8967135e20a44f589e72312403429f876b2e7e1b34309806b096e1b9c35186a12c811c7e564850321ba0d5c1368ddf17b62f74523978312ce25344b1892b0ab60bb427485db8d7e4b6407c976e8a07118c1ab8bdd08e209b418f8fd92462193428180fd05b6176c9df91588bb75c9c955919f22fa485a281d3bf0a05156e21d936b1cd62f5c2288bd28a072f6c1ab8bdd148e5e0c4b1892b12ce26bc5648fd900d611c4918864d0c8e3ba4231823510521704136831f22b2097c4539325126e11a490b844d10fe05dcac5855716d223a4070946910b21b9c2ad850286af11c4136831f0bb61d7c41b91c5279a190438f835731851c7e13786c31fb23d0423193bf18310d5e13785ff04da11c42ed954509225e3c337874f106e47149e686410f2a1c94361831f05ba5e245ed8ac9148e2f545f08bc516861c7c664814d103e037cbd09437270a0d541ab8ecb00be60ac7d1471f93ce2f6c4f58a4716862f845e586ab8d56557a2edc5db0cff2f6c5648bdf280a2f32334c0df2861176e41f8bb905ba09bc5ed8ac9148e42bc5ef8bc51686037c1378a47227e2f444b480b9294111c6322826d0bfe11c436e866b0cd21864c878bdb15922f745f082351052176c4b489990d9a19763498bd08a7f2f6c5ee8bd3046a5192238c64504da11c43318bdb15922f7441482350bb625a44cc86cd17a21a4c7af8be088e314fc231864504da11c415586dd280618245ef89e717b627ac5648bd717ba44fc4128557046a05dc39e896712d254ac4d789990ed65cfc37386a50d461a8435389732c824bdc002804b052e3f0a238c53f0c8a09b45ef8bdb15922f5c11a86dd2fee2f74a028bcd08e24d9449f896921ba26646ef973f0d3e1a943538bd3178a4b649e88f268a7f1c7c32e853f08e235d229fc26d0e9e5bf42ff865d0cc619145ed8ac917ba2f8411a847126ca14fc4b4821d133219fc366973f09a61a4c3528cee8e3f1c7c13a84711dc63afa2b9c573044d1c7e322928917be2f6c5648bc9104a08d486e9039209119feca182ed05e6383438f867f0d7118f630c940288b34a2422c8ebb0c7a0e5aaa7c6bf2a9d58361d38c1caa9f03e41694f6b944229841d78a5085570b147b582e91bbe0aacc7082a89ed70b147b5552d9ef20e4a994d6732651538608b8e648cff19fc34185589aeb35d4c9f54d1826a0c728aec3d703813d7eb7e882f0e4a6092330c2f305d2043c169426d8cc244ac1368fd91ebe09bc361993d08c62f7c5e38bdb159242bc8ae92311e0a183c45493132c9e53428aec64508e2457449f8bc91dc62f5a8fbc0e12db93d7e5648bdd1ebe1984895993d1fb209b49188f0517be2f1c5ed88a7264a47dcaf594d188d2485a8fbc2351046578c5ea4f5f8cc244acc9e84630c8a2f7c5e38bdb046a09847af94030c6a467c90b915d127e195a136c26104da45628f9cc13181e2b34a028c00874347cc57283a1159d47ce1d6991e8cc364f4231875f0cc21e548e293cd2a5a47dc9188fd922b23c14bef88a9242e4c4cc36919f10be451c96a94d1179930669188fd922b217aca70974693d30a9417448f1983264a246cc09f10b70b24b5e4661b27a197433186610c8a27a45e38bdb15922f7411a88f11bea47cc207883b0ea21e4c42d883b0ea21e4c3838bc717c2553c46c960caa9f27a432e86610f36542cbdd8bcb17b20fc4aa748f197b62b2411a993d0cc62f745e389e90cba19840b3864508c604cc7ec915911e21ddcc138bcd2cde216eb9a85c90cbe2f545a1885b17a559be5f0966f301e2d0ac13c13317ba27a4a6898810b9153465ed8bc717c252dc5ea48f182662f1cc1394d1246a60bc1a390e9026223c45e6883b0c823862478c3470c2a0d0c414937911e2011c45959459bae5232ca0cd3b05d164fe42f91ad0a7d64f6c9e8bc7328a37d48f9914702ce64fcca0594584c210c2593d2eb164d64f6895993d1fb118fe9a2885f0a7214ec31f91acb287103c20a82e8b2833d047da83351fc964fec088df4b27b3d045ef8bcf04de2bbc3359230ad131a9ca9251f79bea20ec3208bc723e72b241cf8bc8a2ab47cc8b083392319398e7319154a26b04d418d4df5a26a2f1a6e7c4dd09b60bca59ed70508422cf46e74d85ad1237d41ef4ba1974236141fd8b9285d7049409391f685d30ba413782eab2774cd415c59398e4a640ca6655cd98ca310c1f68c2e97430fdc1fa8ba09aef57346bb8d44b0d3462c893832f240156366228d8ba8e231ba288c60f0c56144203ec03103d2078c03e4d758a8e3b8a68ccd8f1a323654a908d749a6745fc85a851723192ae60a9815115712e565ca8d3316f2) (q (ReplayFast.packedGroup 6 0x4f8aa48c22b29211dfec93877e8443082c110446d814211b238ac3f70e2954a6c3a96909e630ca4798514f905e453aa1bc1bf31753de664f858919490c2e1858f79072e34ecc3d4cb3ad125ab46595211a86e2ab2853ccc103aa074c81150a1a95e3f9a817d02f2142145c8464b0b811a57f458582968ccb00ac3324e6387de2f2a721c1b103e93306870921103a24172381c131214e1c0c18a4cbf848258ca65ed8cf15d50c5e05c8bd082730c6418b813927a932de5b28cb8996b20cc2d6987682f732dc65f8cbb197a33040bd8cb48b974b74971960903e9044e13a81130b950ce673198310672390c856433986720cdc85e4e639cc654a48ad8345215565765658bf9075e2f9a6d6c59f1b5960c619d8335067a4402189c31906260c5a01ec03d09bd2dd65ba83af156556c609a83149c3b3874c1895b12169426e816909b0a2e422a0abc7f502ad5bde009803f2ded656e7d197df220d387687c8e1d22c1396672c84ec9757217c96c8baa9c3f387c2d49590b2b364a4266595788d211cc7714dbd8b1e36f2c87d1232586145c95642cf8bfe11a4c8784e8850f0b3c1435751aea24042caac599303139662348e58b26b104cc9a83be8ae714bc296857291e731d46368c6b183a30c44798c04a54b1cfc0ba92a4b2a7104418a5947848207bab0ec6e90662587412f5897b28e07dac43d897062d3746a279928977f1fd47004bb5976a2efc2cd85a71ba135f611a9886971b35f45c65951968a02e45f5594f90461b3aca6c8250edd652e5af80b914c165261a797c8b28f05a409781f4b287329c62a8cad280a2b9a7b3c0c70196007a60cc27502263062698cf670e6134a66948d3107d62ddac9fc3e9169564f669b8d7307de2e5ac94c217041e07ba1cccdb902d24b9c09883989367193c4d943db87020e0c1ed9837044d5a0639f9680b23f10ec7354baba2fa0a1ca5a805d09992e365d583f11719643ec4e84ccaf3b1a9c4bc4d7d87f60fbc6be56d9adb25e72c4ec0f331392e2e1f48b8ab1ff0b841e258fb826a203ac70c73f2cd5634e20782d51ecd62fe35386a517d93ffe7298ffe837306e418a58a183d2078c1134db9802236e2b64c2312d9162261f6841aaa4f0d3ca9383c28e071c0cabb43db844e0f6c89a4bb397662e5c5209763175962069738398b0db2df46a485931ab1615e0e7909cb09b5decc26582f90425e2a0bdc58b02f560b618a8a1b062e04d426595d0ad535aa49b5582787e62ffaac8d591195553aea7585a70b4a31d2a75cb610b462d425dec5a30b4a162c5de4d8785a60bc24d9c9b329d535e66db8d8707da35e2bfbc7fd2fed5f5e65398fb189d589e0da8578aac3589cbeb4ba5aac22e92bfbc805101a3362931c47f244945368a69262afaf0a249e198bf0b99586e20697d6abeb02e40814d2b8d4a2e7a5bccd5116f20fcc695532daba257d28c9d32d00a545368a69193065248228edd1db2fee0cb4b0d57f7a4060ca48c651dba4ba476c1989160afcb628418c57bbaa9e217c96c4a139426582abd0d163215a074481e42e595220b94287576faec238644fe575b81560f641584d3598262c041d78d34ae9f079c720498983d607944c4571997fe2d1c1f58c009b8f371c5b04e15814e3852a63c97f298e304a63dc4f118f5518e637946318d15b765a680b914a15b6e2d38b5aad67634cb8c567598ea2d442d38c68ace70ba436c82d2acdf20c42df538581be4e12b20c4990b6d58de20893f3294936860518da0819b004c06652698e9e49a2b06cc732c1a2b5ab0bca5515ae01cc62b55dd87523152357c6af087d3ffe26282268d5f17fc35786b11ffd50c662783f7194d419e5e3906717994d8637393609a0f01cc11c94312275338e67194711a0d569e5318a5107da293a46dc3d911b5554ebe485b4a3f347e452844578cfa4e020c1c18308ad54ae0398ad2aa2f29745288a632aa6293a53dc1ed2939115e07b8456885f10bc4e94a3badb629ec51d4ba1974259d2a50ca51146e0fe45314a6f94ce51c45375475814a1292a32d74f188950de5af83a716914df65ef8bdb15922d0c5f0937d1791500e653947118a94f9eabb84f52eb54d4e9ea84f509b14c8e01e9322a33f08ac5185155a7ce0f8418683e5003e08548a5c21700cd437616c917ca1a70c74b0590d2a09363f4a3a94a931fd3d7e2ea92ed1ebd40e65a994a916893d7ec0f95a701be2fb2765c0cb018e52aa75fcc6f188a2d44c2b8c6c819f02740674ebbb1f22b4a706d835127d35d6309935304c933267ef83471f312ff637b850887430e845fe4c1982be172a5b4c00f08bd24fe47895dc91d30adc1b3426d91d224fc3ca826d2f8524fe13688e92f865d745e78bdf159224fc1378aef246240340c89124927f2f7c7a08fd92d664042474c26d2c1d19765ee865d17c109b613689db1b9d236e34187ba8a6f14dc5e1445980ca116238fc13506311b3626d94ba8ab70d9c98143ffa2aa0ffa2abcc2118920e7460444718c3a585a1abcbf518de31f4c448c9a8607115403342a7854e0b4a136c26d08e20d5c181879517b65f0c3ca8bd515921c945f0859917ba20a4383875f063e155c5e68e0531864efc231823517c24fdc4b38945129a16645ee88293032146c0a0814f0322062c277805f201a4d14a718bd70c52189c29445578f2a2f5411a872517c2) (ReplayFast.packedGroup 6 0x9bc27246678dba199a7a7d08b1e9e41627e7cfcf2d8a49fa823c3c32d860c727c6c073197934161c3828894f7527453d95aa999b1a746664679845602e40eb456985ae029c7ce434d9bae3b32172c569047a0d3408b8f9d2b0e63bc0da86791f1a4efc1da836505ca0e0c8508d049f1b3e740fb831f09ae13742ee939d04de03f457793bf172519e62b4811703ee16047ce81b5047a50bc1a683c305b610947c686790fc61e6c82350a18aa658fc2a7504784de2f2c5ec8bdb17be2f745e28bc90812170c41285d30d4e1cfc9f046799f3a19e40fb4f8d8ad2045c1a6823d07860b6c212826f09ae4efc9964d7d97922f7c5648d7d17b50d362b4823d01920b5c0fb93711f3a63bc0da82e10786387c1a6838305725804b6980a70bf61784b0c8581073610c42698c7c9c3f11ec1b249b392ae26524d0c4730aa515a62b489b313420ed46e6c39b0a0526ce4d987e913420f0c41a970a936715a49df89a10ad20d9417a89b3076a4df24d9c365134215a41cd83c3060e0e041c189b304de11cc92d49b386ca0c1cb9c826f1086138c0779743023a089c330841d0d06543a4d0c24509ba26841da8841021e26cc0ce8fcb31f65dcc1b249b393420ed42b4839b09ba2f3c1378bdf17922f845ee8bd10e7e1a4c4d949a1848a15a41e1810f134206743f48833196a17744428d05a68a63124d0c4dd2ee615a408b82e907860c7c1b29739060e0e041c184dd04de03f4ba489a100ea2bbc82349a189ba135c12280fd248217942ee8e1f13424cd4c38867d1e4d31f66828c3b18fa2fd4a908c9a8ad3045c7c684dd08d211cc087811d08f615a2682d471185a2f9c6239823189915a66e682d7076a118c18f839b04de03f41b2973927ea0ae4b0c830907020e0c75796d3044e029c8ae88430fd215a48c38d05326212b484d4f8daee60d9416b81170572043c08e82e107864fd41c082272c4a5a6270fc0fd1c3e42824c0cf8d213a119483d407780ee2604b2c541582ea08a44119414ab270ab41548683206d495e3539020902f4b8c9e98816a36346c4ac9990aa36343e483681d124ad1ece2c896e9175d1816ad897e503661ecc30283e497274b145c99096a09b63bc40b98ef0c4934168ba91b12e4a3fea65bd04d1f165c9c8204b679a0a33825b2cb6516ce32da5c6c52f1785236e34b88db08392de65c68b789f9f18a431791ba9eff3dfc0268fce84e7004c139571f8bba5c2aaa9d5712aa5350e6a28d430d2634fa996d32d2db15c564fe8cb8ac030b5cb005197aa1e0b4a7bcc61328f65d12694c7af10661f8a031c0630fba15625c9cb9323112cce599845e9727383c94e4b8b9a522e4c1fa8b8a9de731145f58c672e2a31ba709cf7916bd15d63099196874b19ac209840f2ebe0e9477940a9815215d4c1b4d718f161df42668eeb015235c2053c0a7306e1a0c7095601ad320ae2adbd2b5211e12bc95c4ed5b0024d7270bc4732975181670b8ed50c0a5f929b6d60116a94286921925f2142458a731cbc71cc62d0a956c0a909453c267848bd89d9308bc92745758aea129230bc5f90c2d35c62ba992099af1eb49b64ccf8c3a3b3a2b6c1350ad92e4e6b88b928f6f1edc66b471f9d922f1a2b6c71f2ba2386226cc56d09b12d9e66783ef16cd47f691b8fdb08ca48628e6c6151165465e8cc91950c22465a8ccc60f0c1a182c8cc5187a58a403c8c592ab25013cc68e6925723fa4b048c392ad0cea3cc28aec0a722b91ed6adb93d1055e1ed42bb57018c9e5dea92dd7492e02496a577cbdf15de2f3ab80d61b31b65c7c82b869318a15b6e630869318c95b5e3498c54ad73202c3f15645844e04d4b224e1f84de03f482397f91c3e31942d48b4ea08f493493291651c1e41ba3dfc6c50f7d2a3ebf49046893f5fa424f8231151d586e6518c6f0d26329a8cfca5514be1a4c531514b97c216845ed457f8452467a0dec57f229606f2592cc01282e303a24fd7e9208e2c92078c4133246128424f838701e156b630082832b5a0abcc3d55318462586a7afc2391ebd05fe771817ea3b7476c39a8e1ca08f08e48234e19b2a63862a2ec5b50cf219dc2959530a863034c01b974e8af336242bc4cb9997238146614ba9959a30246058c0d17fe303c8578ba894d7037c0738a6aa4a3026c07d40cd819a575235ec7590d793b265e58be117923b245ef4ea597a22f145e58bd32a422f621f3c3e7070624726e3cea5156d2a9e10e95b8948b5174b6d8ca6948716842cf8aa6947f290c51f859d1489359640d87d09abf50c46074d4fb156371a4eec289296a2774bd248d591aa41b2051c2b12d32028cc5c4b7596ea304a6a4cd491ab635942d18d4e9a93357c6a485991aa1357e2cb859d1abd477692e92510a2e43e272ece5d06cd421641c85490f2d372e63498f5326d26966e589a481d71524075505597fe30541f68c0091ab416482a908b11aa4212197d0fb22c60cbc8ee56ad8c1e5b5c32a5691807e5c026e1c5850b3a370a6e5c5970b16168c6e540b1816201ac7534221843208829f4c3ad27d155d6aba83389ba317fc6e853e7a66a4f9a9a9d33526a559160539644ac6706d4c454255876e0952143c05d050d5826342975aa4c71b749315269907249a2153c40f31a103c607882a6a6e30324b5c47f384b24dc2149c7f305250dce2048372ab3b0e9cace53e38ffa))) (q (ReplayFast.packedGroup 6 0x47b417684651ccd30deb3c847b1db230dc8ec89fd03ce0784174847927860e14a184c3788f63b6461b81e703c231ec1b18bc698fb1d44c8e4c7b85d22f1c1da93c2986f11ec1b28bc6902f45f48f646d7a91a018431b8289102e498c901405b8c6e1b5c144948d00b6018440bd7f10cce480a36bc47b22a64834470863da636229cba240bf88ea16ca02dc05b08f602b405f82b9310502fe02d95e10c6e0a246828ed90772108c2129945014e1b5c31e405b88f6454c906802700b663fc3c6920280b703f434c847b22a6184c0568ed91752016c05f886b26362384a4682e900ba090c40b89fd044e078cbc648e185760b144704ba9811e02348fa8c37238d244649a920282db046c0b648e19de2471a40bd05b23c6013476c92090f9e0754afe8b43238e08fc40b456588ea5dca110c2b3277d015e2b2806e80ab05ac02a800f0442079c02b486d811a4bdc43693671a4a03041f997e6901320241fd83f9180120265a383f7169914eeafc83c90a37231447e840083f310743c0952f03f10d7e1af987c871711bc2a943759b724ff21adcecb25c60e5a1abc7511d964b8cc2d42a1a8d64eea108c5ff25d263ba03ec11b00fa04b649a813281930324096861d18f904b6064861d0dda04b2098cd3b2d9504b6064812d03ee11ec15c861d087200442ff99292f863a7c0988013001e11a4c77821103ee1f7c15c82a13212477c74f87dd0bfe141429d838b083a20241ba82910b021414158860105160d5c1ad87250ef65cd47068b6886b71804a97875d11c20d821abc7df0b021c1c2828911063a1c94c2e961916d20d6c1ab98d732ba146cc2894231a31146e4b38963128a4e645d4851a901307dc3ee87df0422107415c8e9f0bfe141415195711b3e5e3c0fc93a506a22704b0c9233243e12b4831438ba81634ec27493712d950a8637d86f52ae20b24b6541318c3a11a426692d91d265b2c37d9570825b50e4064c2230a0a58543f4937f261a11ec2c080c905723a7c2b494452eba00fc2fd85fd08c64fbca1d958308d238bc29c813110121334150838b025a0ac41bac2d706e904b614e812d02d23c0c1b188e1876a0e6c5b4438b825a17f49f785390c12050415c8e9f0522160411185ff0a0a070c708831d063e0d3c1c592e72e6a021c14e82611de60d6c1ab995d1ec6238411c85d512ce258c4a293990a3a2ea64638c7a91c3461c65b95f722e90a8698682231c5e17fc7e582a1109e4b9c4e08260826300fc2828b15021e614cab88131059d20263f498a125be5ae22b4c47b11c20ce418f9615261a032415c880932521fa474f82230a0a15a426684e308e64792470d615261a032423d82b910120844c7799290fd23a7c9bf82230a0a23842b484cd09c611cc71791f28ad30324c77847b05724c349bf87e92c2a14142348431086617e42fd85fd001e0044009845f0a1e14f4850882f1d1215a43d793cf05b20ac2470c47b261a58541b38365152223842668469086210cc2fc85fd001e004c22f853d21424c2c82348e188f60d9c1cd95830fd21604986961509c611a42398e2f05ca39641ba985316d1202641a823f05aa029c0f7425f802610ca064d37f18fa17ec9c094bb08c61fa49a581eb03da079406380cb019211ec98682230bfe14140e1846908e6560cac4850906ea2ea427484b7056a387409986090bf21ef41738fcf1f7a44dc12f88a7264a20244e9802d250623849394809a24a449c89490c91012447289bd189231a3ed48b5917f1a6644dc9b04fbd9f7a46fc89c91b72182009c4704ba98a0a38743f4858126fe0b8cc2984d1175259845b44375a5b20dd2bd2c105303e127a9f0d7e90841361e15a8d86a61b1ff4c1246358bfe4f8210cc6352619084610c8210af0317fcbc094cc98fb032c21c476d904e1db25b4cc7d26ed185e21884330bf22da2299c6170c3e14ca2d9c6191e6d141628284732f4a16cc0fb95c10fd1608e6ee82ecb0031c942a842ef9a760bba2e5c5ff0b955f9609681148fc339e43f057a5a87614126e9c02b1ba63c8aafed5fd29ee5f9ab4bc6a52d2d14de29b8226af1b103c01f84deaef7046c13656d9b0ba5b628cbc2170366465a1edc3db2fc939c62fe85f91ce15d7e0fb91b1168520262168808aa8b152484295452f1d57be32095ee910b5f0c111821a8acf159c44244e584de020a271c4e509c55d6e2438873125651a2b80d70130f9559e2439468a97f207cab394bea8cf25a41029466a18705d41cf90c2ae9f2094a5e9567840a559ab35c2330e7a0ebcb35491581be1a9c48a5709903a1a4cacb562f8d4a58bab7dc3af30995b161188073104e0ebcbc695b2ad8703849cb90cb10e55a5e0708231075e5b3488ad6f9121221ec4999115020958feb4b9890ab0f209440f8d0a88f311e41ac958707760ed4170963f2d3309bc7dd8d7cac7f13745e74fbbac7e20a47dd563f9946208c6525435846a50d40cb4479881e00fc1218169021e11e2b00c03f0486103cc97549d84de2b245ee8bc9293a2f6aac3c4632eb9543e2828084a0432f3c5ef826f17ba6324810549d82ea6182a04d1db178d4fd66228ad7075230129f0d7811d114df633a82989c1b3834981532dadf660fa92dc2352e1134c61d183a91a412e96a048d30948b29145d2515d8b5e56aa82cc41d0706286a431c02710c502262ee808909cb) (q (ReplayFast.packedGroup 6 0x8c45990bd1e0a229c45788ab264a4c9c4379367225211cc13e910f2fbe5a6caf54049a2620884b28890f00fe44cc85e8f05114e4c6c15a90cd0cea4404024803b0bf215a4043973906ca0a247ae82bb0529021e2fe80871ce25954002983313fa59c22b4c5fd22020ad48669133007623a419c80872caa15a460a86931809021e043801b26fa0f1c1e4831b000901fe85e803b00fe045c71e8e652236433478288a726365eb2487d43d22510886a5d822108d2443a110d131021a594485e407f972201fc8668221217a2be47d586c300920434bdc910e80ff2be47d586c30dba44c448790352ca242f4024810d221e437403f917c921f44cc33a86dd2262243c8998af91f561b0cc15810d095a2e3488748b391665dca57cc26f15f2020a5c6c075223501fe13786c305ba01fc7d5825b171a44c4086910f10be5ce45e389fd06fe0ce25c6cb8d21e20d9c6fa4b918dba44c203fcaf900fd2e369319128916711cc89448638096009c43192db11665f7c0868231114e208cb1c97a895f31204894490f88f642f2024d0c50092243c0189034921f431402480271c9e22ac9b388af10de229c993860f226609f6234807501ca446a024c62b0092009c72788a725f209f44578867264a01a48878e4b08ca5f7c086844d2556503cb6441b9921e621ca5281b891431acc27b47bba4e6400c23292ae86c7177484d4359895a444a166c2e3179d033615b80cd04d60d6415b836303c2079c1668b9104d90b369b9826b06b20adc16687bb2ea60bb23ddc2b7059a0ba2283c83728510b3615b803701a217fc15b826b03ce0d8c0f0944f044e07b41a988a1013e0284c1982cd26be17ec2fe87e90f762e34b1342cd813e17fc15b826b03ce0d8c0f0944f044e0d4c1ac88a1059a0b4c9af85f9235a4d741c7850705e65e244ed854e8a0f632c283854e859b027c2ff826b289e057c1ac82b7006e0b34765480b83da1fa201ec03d07bd200ec718b5e882b20f4ad54363822e594c36e8803101650e43f18415081e580c2088413102250ec3c78ea306c664d457c957520aa3b7a1b1c80310221e3c209840f07860d8a751c803102250e4a1d878f10161f8c20a840f04de1044056963b2b7a17f47518435187e29846298cad09a23474a77412d825a2e42765ce8117725d4c3ff98229d0359cc1794e7da63e41d23d2d2072c7a480217ec7a505fa54f201ec4110416085c0d9803c9ccf05fc9fc4e4b9f5601ec8874e1181f20bc2554caa9282e2a32706ce0d194e16446374e0d8b0a161a6dfc58130723272381c1b30e060f7a682c47918f73adc5e34c378e9e248c3c743db8d2e0f6a5d4cba92a322d1a5d4c14b2d3d26c62d196ec93131b7430d8f3692f70b8c5e34951901a20143fe800f002657ba498c74d0eb20f02488c8050ffa173468248e19496303c6088e8f17c5205e3738e808daf10242c786d68f4f1c9431a8edc8daf1e9c2e1897a8c7b17fc39296e28b735e04c9c4539905e5de2293c7ab29e912569e691c532290306a1f88af10de229c993802b0ce6023c24a947f018215542dc44eb902626240694297afee14e20fec00700d64cf20aec3590109046630a80272c850246b2c964f10fe57ac498963080b311bc0324055896e139a002c05520b600148f6803188d252ea002c00521be50ec9014005800a467401888a725f2014c02a905b25fe482c457886708f6454cac18fd12fbe01ec0868dbf10461cfc7fb936e80ab0154ac18fd080ab11ec8a98031114e4c9c02c802b115e21bc4559367241a184c07291f500ea47b423d91531db63b5c02a920b2c22480a02cc47b22a63b6c76b846908ea47b4905805582ba0432018c47b22a600c482d9745241900c601892ff241500c623d91530c1e3b6478297fd1c9e3c8c0fe8fd1063e008482d90df08ee01549ad4005800a482c90680591fa200c497f905a80b727f45e34031800a482c01882c5238e0aec23d9153009a4ebc18f805a800b11ec8a980591fa2183c01882c5238e0aec76d8ed71e0a229c906931b264a19d447089b1052e47d400280950122046443195fb0462541c0bb92032bd647b42378e4a8233119403a91ec80b311ec8a98031058a471c15d920d1cfa416c31e8ef0806300c47e880592b0900c608c86d7241611ec8a98edb1dae00c440b815d9e0a229c99280270c1e092c214862900964aacbef807b10fe57ac08080ff10461a9439e8177018626744bc95970ce20134452879d1ef1030e4a882090186149a018c47b22a61b5c90580311e0a229c99280271db63b5c82d82b5241a471c33a917d23da10a402592ab00f621fcaf59599046203840bb950682331b5c905847b22a624447e88817021b183c782846509d501ee30784650096218a018c03108f6454c61b905b00561b5c905860f00f6471c8f189fd241a36d4026886d115501ee0868fd100b200c486f8c3720b62ea423d91530dae482c307807b23c627f49d381cf01fa57da018c0311fa2043636b920b08f6454c8be91ed1e0a4aac45480fd18f500c60ae8ed900624ffc08c810c82bb11ec1b2831f186e416c5d486d7241611ec8a98e0d1fa24ffc07e920d009a0572706c31f0dae482c23d91531c2203f47064e11863e1b5c905847b22a65d1c4548c7ba62631ea706d4af102d31ee36b920b08f6454c307917d18f53466232964e98f7) (ReplayFast.packedGroup 6 0xe0c881d1000533de2398132916722ccb738dc699d31cfcca64ce58bba417a31bc63726511bfe37f8796996720acc6a4cb18ece5962408c6fb1e59075640890ff206607548964ba580e6295a50ec40b0e7e28724eac2e31e81274e1378ae2912b12b444a4973b21a4f420c7c18f03124f5a172c26f0cd60b924b0c4ad26e92326b2482e4917b1a4c63448958ce6023c9d894f72fdd204640881d3039e427a408d07103a24982006c0af00d600323e6d59118c91d4e3a981d303a241ba3a9d85724bd1b9e7f281cf1f151816178860505a5188611f81ee8c0b0acc1794587b21e146428a92b28aff08b4b34407788ca012c03b456d8f9a44b2280c10b0105103e1c293c286fb64a4826424386fa232a0b3c26f04860b8416d810b09a6046c239810f02ce09b42129601277e103c5e38eb71c3a15b41ed83b91749113e239826c88930a4427a44458afe161a0b3c2e104de2f7417082db0216134c0b39181076a2b2422784dd0236103c5ed969908f262fc11a8de12e2e1914172416785c22b2422282e10216137426982db02ce08d45ed444585c209bc32e416782ce32cc5ed410b88921114c0884790a020b6c2078243088a20ec137810b021e0ee42b682e1178e4efc4fe45f199760fec67b450185c23784222878905b6103c121883b04de042c08783b90ada0b846824449889e11162808449088a042c16d82e1317e2f7c5648bd3178a208ca73934d01ce265c5eb88c9135e09d49998bc9301a2f1c89590208a030b841378aee88930b845e7444585c2059e1378bdc82170b8413784490216339426b82db0a01042e22484d705b60b84085826f19ce2bb46748cb115de08d47ac410baf86090c21383b90776042c41a82e1261a1f8c3c787a902ce5022085c40f04860b8416d8835084e17c43c487e907720eec22484d72e1611e4222810b180517c626b85528a0309bc6738aed19d25304658448f873e50aa227c3bb3021112626b82e117b6112416d82e104de2b245e28bdd24b62f7a224c4d70891112ebe1905e88930b6c170826f08921974c518bc730220b84564839b0772631ca4e444984de2b245ed8bc529822f72222c2e125e1059670e8bc682170c7c13789fd021650bcc16410b821618120acc6a7058504be06b87e6823f047c30e812f0dda49fa097c0750085047e04b804300ea010c0ac812f023e50ec93f412f895e010c097807524fe4a1493b98ed0dd9056603a928c825f269c02180752489047e03a910a812f025c6e14099b1da10e400880131dcd025e04c804300ea41f4ac18f8f0096425c23997c31eca10cc21890a5211e004400985fb0bfa63b41a384a30a1a427425b852312da229c45693251322113c2f892d0808725cc25680431c7a188404b8099a06250ec84b4097a12e11cc37695832f8610cc7b280890bf217f47c790a5001e004c84784b70a1a25b4291852b114e41f496c93250096113c317828b20a1024e09795d4808738f470b803b0266010c0b291248087188470b961f258e00ec309824b12e610ac016834712da229c45788ad264a220c4c88043255e10e4a5d9583269617ec2318469201a49fc0258093012e211404c848b239e274c4b091ba812f403408f8145024a143428788bd23fe3b8c8dd89610ea5024e310927f00964abc9928347005a3d5c7ad824b12e610ac0498845023e1434291844d0be2275492c409380960024049848b012e0564224844b031e06243a2944d1129010e31089731022145c24786e7024e0d1c016824b085625b4acf88a70c4624dc42285010086148c222927f08d2117a71ec973095a12a484e8e17257d18864b984ad1b8638f43108e17231138f625692d71b8711ec822497392e650ec94e497388f6445c4b99087095e4a8c8bc8dc3252a560c7fe929d08e6177437697c3011210cc2a685f9255212dc00785230a5625b493792d9114e012c992844f0c5e0a2c8d94dc39eca11cc94e4bbb8bc21f7c2df4b0f8db213b21bcc3790b7e1f7c3ee8489083905960f68165025f04bcbf2965c951f045c71649739c2e4a72408d7e3128222c44b647f5901a38f212bd5bd1df1021e30980868263095c098434d90220d322bfc5971b8507fe2cc87f480bb01740ff41b7836e61ba24fc49f0ba22a3a2aec22f0afd09365dd896327324eec2c28e8f12d2266441495d310ba349497b868b0d4e1b4430589cd049a18ac46088b501be511c83a840d0b8225ac4bc874312563c8458789550aba10b44b94ea3863e5dba738c5ff22a9392eb25954286e70f3c1b9430b84b20c2a59ed34116790e6602096f6802b00541cc4e43882262f271ec81127c533062ff8e4297231854b0e4b8d85c6634a4a5d19313a515862b0894b2b4126a64b1939912de103444e82c302de54123fac235299d12f607081a7090e19e4449892b12aa12f43fa89a895f3519ca5e490f807e4bca18bcb43062e291a459c229045608b45134863a05e218c02485152125218e2898519205515a62898fa086cb42dc1b290bd0a2a46121b2c5130a3242ca14ac80918aa30541fa8b608427429c6609065039e43aa091c1232cce084a144cf8d14dd09f611c94b32f4908869e691c50d0d07ee33a95988093012423a960f00930124ac18faa810f12b4047974503f619cc2568dd30b2a3de2024c049226501fe2328862809344c43058049206a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25b498288a71e664c946fbc075044624d478c8f6910fe37da711c4ef0c225dcca1d85c70dda17741118099086624d42fe80130a1a14ac6d18e231cd1368e2e08f3d1d1a39ec6ed84ad08ca368a711c6110b8e25b498288a71e6a3c347118dec9c8f3ddc6fd8e030c225dcca1d85c70b8a391c28b8e83044625b421989351e924c144538f251e524c9403a8e55abd63c42723cf651ca137667018f770a323764bae97b49bb337ec70187c90c223ddc2e38dd92876391c03a8e689bb3171cbb9943b044624d471b8e611caa3762734d3051c9937ee7bb8f612ee63a4470185c70dda5d741118433126a3d942fe8e691ede004c6fd8f4b0a1a5eac29588a71c463c7a7bbc46308d211d423984771eed3e5e25785aa9eef3c547ad8df1080a245c4588f0508f63a1a7b9cf0d01323c6279ece7f1d1602647414f25809e37ba74ac8b112bd38ce2a288392ead380e7bb8e0308f63a52701ce03004e184c79e8e3326b24bfc7b985c7264a21fc0188f249e7b3cf41118f729e7b380c2e38f05114e4c94993887f08823c9403a8f3c9c07560c7014f0b9c3e0d9c1db8ffc8487090c4e642f985f21e74aa54bfd9ff240248038fa11f1222547f1491f923e1422285d3810c024e04785845689971fac5fe84cb09ce1ad42854815900e3e5ca43450b902a51642855097856a64140f7508f8ece58a4bf95087b0fa5a547355071846e5d9a82dd71d00f14166282872ea0a3242cb834e3f82ee38fa826c0730462259c4b4888b25d6066c823c2051c19411624287f0a06b2f5416b8beea06724244b596e49607135c63b430385020c0a1ced03316260e74581503387520e8c6915031883a1eb4777502f903a52525cdc3ef173540962439112a0430b5c1365017899e31da434c87f009621a27ffc4750dba1e1c335445b8bce116a508c61328f64b6a321d4fb0c8604ba199c21316850cc61998a110662433a4ddc50501090f4e4dd83d3034a2eba2b4d017009215a47d245878b0e643c02485132239253eba38027129d103e0a5991b0452517a099c133081d0de6099837885cb04cc17246ff82661bfa7fec13329a13fde09993d8914304cc4504fd1826664ba7dec133316514de099853689d704cc2754da182663682299c1330a6507e609981f88acf04cc2b3429782660a5a24ac13309290df6099837c9f5704cc82c4b3382662cca1edc13307b535c60998d7091b704cc46d40638266018a7cdc1332b610b9e09982e69f1f04ccb2249dd82662772051c133014515ce09985729f1b04ccc504ea382663a8a7bcc13331f53d660998ffe97fb04cc5fe44578266115a73bc1331ced39060998e409eaf04cc9f94f37826644d277cc133324104d609981349def04ccc8c4ef38266644a5e1c133178519f6099867c9ddf04ccc914eeb8266645266cc13319b1116e099845a9dcf04cc86c478382661e0a772c1331dd53b7e09993c29baf04cc6eb41158266045201cc133007109de09982768f0304cc3c04a1b8266286a440c1331101203e099880e8fd704cc3f5409d8266027237ac1330de93ab60998eac8db704cc36d44f7826613da34bc1330d2d04de09981368b9f04cc2e745c9826617222acc1330ab1137e09984de883b04cc20e42278266089a76dc2c72d7d37160998dc49db311dc2274ed785ea1c1c0a08e1e9d97143437bc1332ba21bda727c1331b420ac271fc6a528c2432c4978993129a4f943674e0d8462530a698c1392825343611b86a501c24454c3e4b6faa0213ec5f34445888a383464d4b2f826658b407d992e962363cc62140938266024a57fc22926c5181e39087290c0d2ae657f839d162123e66988d6a8bbf070c9978b2f15722bfa188c013062263921e4cb6f1a190ca637c85de80030f2419486130f9e19d420088f911fa4c6c45682990002099269ec341005a5a2a10cc219044643f210cc47b215a086487f8ecb1f3638fc87d8d3d204a5d1404388a71db643d499280751dae43cc361805510fd34f671f90fb08f642b47658f9b004e43fc3098e4f114e22ac76d932526ce10d4ae085fb00921f2499b90f500ea4e3c69e90f29c7f3b643618edb1c7e43e276dc47321f13b6623d90ad21fe3b5c87a86731db2409425697ec9db3385c87c4ed79d963e6c23d90ad00ea04348794ecb926a43e273ec06904d938fe10c96228c33192445342199cfa43f423a826f1cfa43f410c97731c7d086630c82189c7f38fc85682e11cfa43f408d8f9b004e43fc309826f21e63b2c2d9866b217e4b6c45390f925f2498c3c2805321c20d9c1b4893e9d9739f423a90fc9cfb11ec07e90ff215a046c7cd92ab1e0a009c87988af00ea21bc87a8179022e409271fcbd101fa43fc08d81171f36409425690f500ea43cc11190fd277e4aac8564e3d85d2378e0b382ec9b8f0cd419083372151370e118945b2ac534162c9950299ef1034bce4ba58c5639f2067c1330076033a209c23f07790e9656d8399955a054c566413399ee088c1cc8413074a2e942ee8132974b33dc77243a584460e6467b83a508275f0cc9343a599ee370ca288d0508260e6467b95d91c7e3bdc6f18519074a2b6c62d826f1749370e1cc8eef2bb20e641118d05324d205e4568991102d0e666828398882733dcbae4411aa6a3aa21ccc39919ee10ca1ccd5db19ee104420984310bfa0e62682ccf72f85) (ReplayFast.packedGroup 6 0x3bd46068f21099e301a085c4dd021515565a38be318221744a8684f914962f1c17091f289f3303c2aa8c0d0c7213e460a859d0df518e62aa8c0d181e30445f189ed168e167cb03950d12c625a45258bc72732266431c8c150f5a20bc1708c0126ae2c941eb983f073624fc322864109ea31f4148865f315118e66088c0f17c61a9c7648b468aab304460785550b0a1e143c38c150f4218e23c3cc0f17c62d1ca868a4b178e20bc1708b2507ae1ebcb874785981e304441485850ba625a44cc8be30d4e1bec60a882f00c65cfc322930d21322f1cc8e8bff073621749ab82e114951bee6088be30d4e37fa31cc59d0d262d1ca259607178e20244b482d5133261cc5f143d7ae320f5c5a683ef18590f5e1fa993e84b3052c1fa8218822b059c1a88259199e20bc3c48115077909663c383c4822b5f0c1a893c50c3a1bec12c81150416085c79b83db07ae34ec17492d70571045666784dd06fe0e041c18351278a187437d8259022a1e1420e8d3b05d2096437d861d1d26018c1a8971b0572244c31c8e67266a3a5a3c2c61d04b2201c3ee84690c850dae2f3824885df2b1c55b83ab15650a962e6828a806b187403185050df609643c2883128164b5c4f487dd1d9e5cd401a94ff01920ba41528cd90a9e0bba01ac0630df61e1441892d713d20964a058ecf06d60c7406488310fba10743ad80630a0a248c2a7803504d927a6a788dab03ed216e97697828f0b018c37d87850e611f2606f827c8f0b0d443bbd73501920bca36dc5ff28150df649180132c8d07e62ff8d3a80c71c743918725105e17fc36d87af29fe018c3c487790f0a07e406486af1a76216cb1582ed1b7208f41be40638db653fc3d78063056a027c9b4885b0f0609b2031c723288a1b6c38e81b30f5e17fc39185051f3a018c3c1865f281613a2031c6db03663e74310882f0e4a1c74a7894ff0f5e17fc39180c900c6479c4f4978e8db736cc06487c905df560c13640638eee1b6c17780628f9336cc41787250e461c74b9a87c9287207dc3ee80c90bfe65040fc4db58e4651126d9c7c90e4603242ff871d1b660ba46da940b1bc536d63bd882f083a1f74c464db38ef617fc38e87230e4a20bc69d841d0b921f740fb8dab1b7256b4209803f312d0be6093933c8213042417c4cf7821233da4d4c109135128760848a1c831f04240c740c38212030a6d1c1092a611efe08487be86e704241b9498b82124f5a336c1090cd925e6084932092ef04249954975821260724afc1092385256e08495ce92830424a83493d821225da44fc109113d0826084820890b3042442c489d821222723fcc1090ff124960848978924304244ba4917ad8a3372489cef3229d243e32f8782851b375c146451f8a3e1cba438c03701a11f2639192d68b8f1e4473c8751326517161ed89fc8b830cec0c881270a2a579a28fc5050aa5081e2d887ad0a3d0426103961f021116ae1d198648a5b14b420e4059ab1e01649a244d98bfe336223ac4d909464cd4a6c4207840e042423197c2840f17141034405899e16bc25042078b8211cc72b847308ea11a410384050f923c5410385ab122e22c47ad85c71e011f2623d84731d0d101623d847508d2042430e94111bf2376c6f48405122e22c46f285c7868236d22e2d4390211170e23997c28b835f0c0844207840e04222a5cb730bc21072103d7c308e63892084c5c70b86380c08482070a96381c23d82232b06382c7158dd52f56229c992893710fe386c23484330862003c2fc845f2fc638842958e248a970424103943b1c49081e70b854b25fe00ec7019583086611ec23485c71cae3d6c6f88e87040e3c522a5c1172b064bfc2a593252eba118c23485c12f6e37e22e0c54b264a5d74234846328764bfc2d597af1e3916ae2e385c52f4d152e453943b019a560c7018df11ec23a1c9d98f0089fb0ad4b3c444183da024a103c54b2f55042622082071b4637ec7bb8e032ee613f4bae85ab1c6e396c7cb895f1162042410c45ab9c0637ec6d182071eee5dcc22084fd2eba16ac27785c11e7a0d1c6fb8f528b83368c6fd8e030b821f242578f9712be256c458898b12da24f4739806f1b6e32d46d945ab9cfe3ccc7268f971d2a25b227ed77309de171c2c0975d01323cf4726960f08625144219896d1e6a17f46f68013114e1434992887f1ee614ac7114441840e368c7bb8e0308823ca427e894111625d74bb98e4d12da39fa220c2071b4637ec7bb8e0300ea11042e2960f28a23d947a48e551bdd1106bb98917122622c498b895b09fa3e5c79e896d2eba3942103cda31c0637ec7bb84ad0b8e1104490895b0b564c5c27e85c1121e081c438490f8b8e110449288b12eba243c4b68e56921f5dcc74348719e8e21c4bb98e8a90e3171c2208925116221c4256802b12da50fc3708e5b063e070c4874da39eee380c6d18dd92eba5efa6eccda31bf63ddc7018dd91c47171cbb9975d01323a1c72b8f2f0c3225b26eccf651e85368e6ec8dfb1eee380cbb98e230f7a1c343898df70dda17741118433126a3d942fe80131c8e3984453943f1d064c746d14e61926a171c2e29325264e11046f68f291e6a57ac16f945d1ee5391e242807501323cf47888f492fbe3c926fbc5c71d1650fc4539325264e11046fb8f329c473ddcbb98dd91c0637ec30885c72876391c7118e8b1cb6)) (q (ReplayFast.packedGroup 6 0x263c4588f0508f6456205fc47d00c2523416c80be88fb1b7423f869908fa09b223fc47f0b6514c6267854a8a574e7412097db273e07ba28acb81010a0862264c87d1c1911ae2528e850ade1ed4793412d822204b20f8d8cd03e1117e53482d914e91176832906120d21e1c81d43798aee3b04bf5431b98e62b5cb628c4483fb010c965413b827655ca0e8c5152576146488f41558a2a4af428c9120826b0c7c2e28338824f0d9c70f813507020c7205ed463016751f465385a31911020693c92b908ca401a010c02106860d1485d4021804242ec7d4856d004e5cca010c021232202047dc4021824e0142004c46b29765844235975d02aa0024bb997cf03a210cc49a800f002600842188f6508ba17e430485fd21224af48c191212572401c22f83472f5614c445392f90bba02f43598075252e4954215808f039e02cc0fe8ea70dbe049473a91fb0636203c1b4973920ea46e205ec1552f9e00240e8846b1eca4af4b0892b9126a401cbae91212ee6460cbd588af10de42442198021001e13248e5808d09da03f405e81c31d720de2264c46b2f9e5dcc00481552c22074449a843300223d9421885fb2eba448495e92b9200e460cbd588ad11fa229c46992f9068e42442fe801309920ac41e392551f22073c1ec84010f7a01d4a2e44c985760b1424691b8898f0d041a1804883a311acbae81550012131c26490912242074403a8565252d13262358f64898f0554004846b1eca4ada0aac46b0a56185a004c46b28a211ac21885f90866003c22f852b08ba12dcb08975d1eca52ecbb997cf112a002495d909320123c1403a88a70c924a62004d7cf08d65dcca5d8f652eba10c42fc8433001e117c295889508ba12dc6ec800920d601d4a1f86192491002623594bb1eca5d7421885f90866003c22f852b08ba12dc30487cb001240ac982807522210026be7846b2ee652ec7b2975d086217e4219800f08be14ac44a92d3108e22ac9b388ad11fa22bc43788a7264e376400985fd0c12117403a84c9098e2ff4004867301ca376c34a908d0d86177427681672e9a04741bc8553019209dca178f0b313100263e58dd92106073c69e8403078e105c6bc92930bba2e440aa8009024a19948f7831b06ce0e6c6d94b918322154c90e875f172247bcb32831a9af3160425785190fd235e244ad03f230a42cc8af8075112a45ca6edc02d068238ea6ecc347068643da6ead9170789184630a86112321374e96092c30c223cc22b6c2190f9615b26d9cae115b65ddc56949dd9dbe06d44ee4d9b95ce2b8c3498ad6853f0bcc14f82f09b1f184c6e9456583ee12ac5a84213842611cc91a42138426560c7ef4213844648fcbb9915b246a10cc3768f65002617f4782922d0a1a229c291852b264a57ac90d4055a1de37541118db321da182c02a958300563e647828d8f114e22bc455932710de4d9c07290e501323d948734055a1de1594876860b1b36408cac18f990046366c81190eb095e0154870821303ee1f3c5a195fd0566431a2b2c56500ab366c81190ab21d643bc04390e500ea438c02a86c30dba43b4ac1810d1f31015687790ab1b36408c8758d8f010e439403a90e32e8a229c9928dd921da560c7cc92ab10fe03f402a4dd9ac2243a26eac47b2155372e11f95489b67408c6cdce1721d1363e23990e892ff0c7c397897f010a0122664cd8f306233226c7cfaf1d7a3e5263ec3ad1b1d31e657383af18a918f6416881f1b3509de1cd973518f21ddc2ff863d18fa09dc3a8893e98fb0e6c63c806318f936ae6d5930d323936ae2ff96e28c7b18f476e4d3b82ee4fc23bbcc790736018c3bb8c7d9cf231f4b9a94cd127d1dde3bb839b0192046cb08826c8eef0e6c3bb4cd980c61fa2667c7dd0fbe107263cc0c907365cd489e4a1382ee08c403996c2835706ac10442bf85220afa4d2d7c91cce52924c6c29b05e51f6e41397fe8e4f144c4c646f998ee311c6408ad9315a31e236acad10746305a27cc4f9180915e6297854c882709bc31843a5afaa1be49d4402fa97600bcb0f82e30af211cc3ed41b1980631941fb8c4281a72ea41d2402f8dba20dc36a8e1704de5a0c06988130af217fc017826d2c3e00ecc95878f320603440d88413013657bc113402f84de00ba36ace170daa587cbb045798af2161e01d92ff1c2e3d522bcc6dd199e0eecac1847b006220dc2c3803706ba024c7e281e102be0d3c0f68c19101650ec21992d72f66640cbb095ab09a2182415a8e711eae15e46e589a51e61161e2c3872725ad161e66782b50dba0b641dd9583076e0e6c0188e1f14264b5c2fc85fb1d6a00ec70b84333272640c26884db1ce24e3c33b858731ed333e36e94bb08e609bcb418813077620dc01d8e650db20ba46ee8eeb1246640a661c7911cf232be3a898c0966718a47f94b25904e41c255bc80f1c3d2aae36c841c948720143a78b32947f407c85d84ad216127b68ba918a93d34d148694937a46648bc25790629227462c25790408f0f00b43c3480990d61b8228ac5130a2a01223c3c96d115e220c4538937068e5cccbf1859526911e1651f8a432de62aaa334ca65198632bc11c86691ea11bee54892e48cbf176c17646398c7225ec60846398a0a305431c987317c60b545e346398a0a30540b38a4b159a08c44ce887b12662f1c16a8be301be546c70680ad1806) (q (ReplayFast.packedGroup 6 0x20b44e0899f05464e92416c82d280e25bc48585d127c10c0e0c2830283af075c5ef42bf85920abc3d5841c83af032465681d719522cc417082d514c22fe411c82be966303246568c531662304c1fb94170b323232598c1d716620bc45308c53019232b464685991e1e38148f8858713812cc6629823b03ae32a40648cad05ae2fe415fc6a7249e31ca0ebc26f14c208e40648cad18e6075c4b1939905c6314c59882d9314e623c5fc91f107ee037c60989c130360c1c13a82bf3065081e10382f296630e6c639820118a65ddc646420185c62f7a0ebc81f2d61065e4b3896511164e4c0cb820103ad28e66568c5316be32a45988b8115ca28e41fc822d265a2fe416b8bde966332b45af8b8109ba2cc25c0cca918a6298427d8c7296632d7c6298cad194a2ed4c244a3996be314c6568ca907f208ccbfc85a90d265324a4c49a78a0a20ac07e808300e65e2c61489a1073659dc4d382f31472606c2c3827517f21a9ca584a398a0a08c461f91f130f23f9448289090bba222c43d81950206050405681f6934f08c410281771c1a325c9758eb3120e47c4a3b49a180e661141028dc2926f383406f8bdd05aa2fda47ccae314be01cc63048edaf32300a264cbef01be1324ae947b3977a1ecc5db459596a216546de8db68bdf3bec1fc951f0da5179e0658c1903ce3f422efc99d2601161e0d9830713a111d65a88085126d114eab8826f006a614a1d9c74f2bca20dc22997750e46502c20e433baf860d9a17cc26f00be0be452a958309b6315c19d826d05c60c6a19dc2f909aa136c21997c32eba1b64ac1805f0bba179c6348c5704de295441e9617063615442b482dd2d7e15ca17cc05f2b060be417189a104d90be602f9618844300fc7de405f8b0e088c57984730f2a187421c801100be49a41be84dd0bfe4214bc784cf09b6276c17c984b0416362414f822085f30be41118af308e61e54a1c847b238a017c267883924d26014c04861d0872004400985e306c2203c23a942f2c6e16f217cc22315e6017c842874b08e660143ca94391e5a018c5a889db0bbd017e1118af305f234bc41d995708e6017cc04938b017a4dda17cc05f063e088c57984730f2a50e423d89a708ee11a4231875f06fa17bc034405f84462bcc2398795287211ec4d3847708d2118c3af8a3900d2017c1d982f90676656a2f7c05f05f20ece892927f258a403402597231e750be6a718263267e183c2f788ad1fe24a0483c910724e651fc476819107662cc4a5382f880bf017c8c5916b23123ed4b9193308bbf23e42ef8054947328e4a16837c95e75f0cbb9975d15e5290e521878e95e70ce41b38c0495bb006c04f8ddc958f1a4c8174ab990f251022cac5a70b2a36c247ccd6b11f22ae253acac707522e72538c8391da51b5636a8c2c94db29c45798ced1a123334685457b9d8200642bd4a67adaa00b498349a7ab064b4a4a0c6b50d621accc6f96c0926f177c10c48959ca63be4a3a8f03044d18de3a8830730365ad416b86372799211e423826f22e262fc44a826f22e25084c5f98fd127e27041cd938b09c602242a28839126e45a440e86930d9e26744998add209124dec0087e0912b24fc4e0839b09ba4e2cc5a968f249e3b748b4484784de45c4c5f893f13820e6cc049169108e13749c598b52d1e493a423c9c107363db240bc6f70a1d04dea2c81368dcb1ad4359945888ff11fc4524699823a3ab2338c81f0ce21a640b38695148d1a6633886990dca291c3dac26f1c791b9616d8a468d3319c440f80732b4a3d346ae896312d202b45a188ef25d6383410182051e2e050419283371b3e56bc5e54671903e0c7c3388df50d2919c618f8df50ce25e445e646718ce2337c1378a668ce352dc3384695a09a5692338ca6d04de33fa334c8271046337a332c8212f8a60e2324c64f03f91866b6d8c568c2f206ca4f87d48b8b0694aaa42bd857a08222d9d3350d0a3d622bbc4af16a115b640b896c8acb08648ea833b064a450a2a5c669182514ee44f88cd058111f60fb940116a110d605c8b428853021457d805484c3177403441fb955e021402a40c390f25e0a034c0691fb20984a08406980d2088c918406980d23ba432292331cfa07ec21a86c70d8a11a490b854b20c6008c061915905664724907847d278a4e8c18f835500aa475c0e7853b0d265932061c0230c52012c214860b04963c1495597df00f6229c07f8101264a57ac39e8177018626d4492958b0ce21b922a5c1fb08d2485c02584291cfa48cc77480ad056e0ad48ac91c9004e3c14955807b0cea229c11893252b3221fcaf580e102ee250221ac1fb1cfa48cc322806908d2485c214804b021a456421a82b320c64724907847d278a008c127808d27460d5402a91d72bf20494a9c41fbaee6191403481fb246511fe39c879d0e12206c4908f70886b098496b41fba46209b47ec8ee922b2009c78288a7264a10d423492170852012c955807b10fe57ac070823102ee11fc05682b5128207ec8e4447fa2b248c47ec843508d2485c03d8f05114e4c94af581772fbe1cf4955823110fe0384086804b004e092c774906308fa030c38389b525f910d613084352f8611f6831847f08fa487a23fd23520c64d5423f89370fd231d223fd23504c2511404c8055244e269c907447da46248d433984ad08fa4ec4907447d9fb2) (ReplayFast.packedGroup 6 0x8bcc0a4183939a54ec16040f78b9e1ebc21f86b1229d03460a68ac8819b037c16e8bc4818b2334c2140a193820f0c034403784de274c6288b5d2d5e32aa00ac4790789000608b800103ce078470b85ff03da00dc1cd80a1002a105406282e3078a47ac1e1884f069e057c60c85331016620416c82272aba62742228b68818b000443840158142000470b85ff03da079c01b80d1002a397c2f483c507861ff47148c193101005627684e9000200dc06880a103ce07842ff943908d2032406280cd07824b9c11380f925ae00542fc82e6819b00dc00085ff1c2e562406681ed069e4b5c2fe93df017a38b46e940c5800200dc06880c9287213a405081e703c204b42ff81ed0ffa2014406834d018a0f0412b815f319a03dc1c882cf03060de428540c583c2079c4028001006e0344064943909d217fc973838301ee089a050c0cd0002079c0f08e1703da00dc05695b5005e13a4050943901a2201440694fb0e961d441a6873501ee1f8416a97890cb20de406240f7819a17fc0f68037015a627407b84c501f2057c2be80c5888a453447040a19c2e4bfc0f695b5005e13a4000803728720344bb0878f107638442f387e08003000406380c503ce027404f801b006e02b45ce80a109a250e496b880b0bf2446457280bd17b63d7c52340a1818a2e74274809f0142031c6dc8bb5076a5eec71e4bb5818a031c1794b9d8002031c70b81ed1cbe373a000c0c7018a033404f81e703c204b470b81ed038600dc7148f41201e3ed48058fc91f8600047f24b9189d25ca42764b8185660d9a5afc6290c5646a218ec31d1c3d2cf641a938691cb239425149c98faa41444e44b31a0a601a2572c6b51bb92b76239912694c35fec83e4a3987ea2d0a2e2c3ef0b891e1e2568d8e8a27144c3c349a78c1a32c2099c21502651bfe3a686fe8acf1fec2b340a98cfa02a2088c111276d218e0088adc8eef09bc3bb431180360c423bac61d0ee91b9613786e486c70d8c4314897847e5b62167c2cf09d9048ec958ea28117022c09147e19b0e0bca060c4ad018114ce6ef8e4a84a7094c29947bf842e35c2078d72f01e11b1e36387be87ff476c1ff46fd860e36122b9d4551ef112f62c984bc8acf201c2b34537905e1f82208c5731b890e4637e8536867f0c1c1c84327864e0cfc854400580920014192833086ef3ff470f4201944202e455641d797be08040eb8cad15ca0b8c23d8ca905c20b545308bf9046231cc15ed8732a36264c05693993085075e0eb8ca50a0a2d7c64684110402075c652850516be0b84530822b18e6652c16a8bf901be041443a9393191a1694a6b8679034e327a100cc73057a314c100837715ca08cc6548cad140e323215ec20106ee0af462981d7194a2b941198ca9195a1a4c41591f107ee304c2678c812c5e565c4e0899d1922520464f4377857a075c65284dd03ae329415e820119522984a6b8c9f06ee224c4959567099e32021bbc1d7194a14145af837718a6535c64f81a7191a0fac61f94f30b02652c66a8ae486ef314c0eb8ca50a0a2d7c11682bd040232a4415841f12120ddc53087d30b4a32321bbc1d709ba329215ecc53040232a441581d7194a269c2828b5f045a0af420f890911320ddc64685810b5a327cc1d8411829a2b921bbc9a72f861fa215ec1d7194a269c2828b5f18a60fac61f94f3134e075c652850516be31cc2c085ad191a327c0d382bd32962b941bb889719a90af664681d7194a269c2828b5f18a60fac61f83f518262f7c1168201195220ac16b8b3115ca2fe4659814d0d4e240415e84112732081416049a798c608046548c5303ae32946568a3915ca2cf48f88bdf18e61a4c5c085af193e269c53082d717f2135c9c88c809703075c65281b315ca08046318ca918a65f044d38a60967b314c1008ae5046632b46548b3d133e1a4c6394b3d995a31cc2d18c8c940f1a4c2d1899fa9925d021bbca612ab257d2100cc5303ae32941008b5f0a0a32b41bb8bf904de29844cf83f7182647c406f8ae509b61354aac8c81308a1ab41cd89c130b252c24cfc26f14c2037c0eb8ca50a0a32b44108ae5046e107c484887b09b63834631437785b22f7a100cbdf05b208046568c7304de070cca58c5307f220845308f2b17f108066398c5317be0804640826f14c2070cca581d7194a0b645fc8f1310e624ac79094d7193d08060eb84d51949075e5ef8c7306ee08040eb899f14c209bc1708a38933f2fe41008cad03ae4e145af43778402075c16a82d9147108060eb8b5f0ba2281c5ef8b3d18a60804763829b1c263814a0b83f51826267c4e04201967a08041bb82f0967b0ddc5308bdf040232a40eb8b5f05aa2fe4a868c7286ef2f7c1708c530402075c5af822f0ba2281c598903316790af616b8bf9120a238c4848b3105c2314c2038ae505224f54a09899f033e0bd4614837702ea0af2598c2e107364c0c4e08759ad6e1d564cf87590eaa54a2503cbdf03ae2d7c646859b187e08046548a0714c251044b7890b1662314c1f5946c9663075c5af822f191a166c61f82011952281c530944112d226649758963273225bc2e881a51f762b9416a8bf901be1e640ac95d3288e38344ba860b1749281e6468c3f03ae2d7c1708ae5272a314a100cbdf04de20c40eb8b5f140e2b941008c53191a4e546f38c3f1826614c3d796c70e52)))) (q (q (ReplayFast.packedGroup 6 0x322c0ce8ca30b362b8c0a68c110a2a0fbc5ee8c3d0f5e54dc1ee840f091e309a207c3b925aa616c31d914e87bb32ac074808515c6322c5ae814d03ae436c0068054832f32ac0748b5d19160674651859b106a2b8c0a6938d073600340eb83b92856309a006c39b195603a45ae8c8b033a328c2cd8ae3029a00dc52f8231140a280c41285d7286a53f40cb817502e201c447c80b9184e00341da898f010a17b456e40e9806e297c57182311916141465183dd106a4e1c64e85830baa259c445894501d230440a890c3184e5f3497a81d681d300dc52f8ae3046214146458ca307ba08fc41a9387193a160c2ea8967084e5f4c1da847b03ae3eec07443dd8a0a328c13b947118a10de63cf97ec847b00dc52f82d530422fda0cecbdd03860674b778c1115c60de411e8caa86f30674b7781c32fba2b8c60889db006e297c2ff8c710a2a535c1f78c9d187a12f43d78d29121e31fa0cec03714be0b545fb80df081a276c1cd81d7033a3044be58c2715c605d464596a32cc632aca6b8c9c833b0c7c01b8a5f13b60e6c0e18ae32fba0674638801f0172535c64e84bd034e31fc20784cf11f10676608814b038625fa074d59d184d00de01b816718a100de64589d306f2328c21e81d7006e141465580e918224c2463840e9833a309c1bc8ca3087a075c01b850519561c3412289d30bfe179c61e963503660c1c3fd88070f720f7c64e89cf17ba325407483dc8bcf0de4651843d03ae00dc2828cab0e1a274c20b8cfd04661e8c1f68d970647007c638419d86f2328c21e81d7006e1414655870d13a6105c67e823331c100de4e98379194610f40eb8827082e33f45ae8037029a20cc638801f2d0a0c8c5ee8c11187a06743d7841d0eaa309cb53970c86f351c420b8cfd0c6e10f44ae843d194618dcb728967128a31c400f8c8b13a6151c1bc8b5d029a3d9428e4379887a18dc2a384e318e2322c65183792dca258c477841713a65ddc1d491710eee30449ae81851d6632ac17a8ff7187a067c1f695ae887b18dc20b84dd0bce151408d843c8cb306942f7443d992a31844e984d70bba31fc638843d003e19648b884591fe60644a1d91088cb31a3490c46378cb2328c31b85e700d118de20b89d307360ea48b88c110ea25bf431b8caa8cb313742f3960f1ed918de31b8599191518de32c841700d2505c1d4917107da304431b8c3c8cb3179cbbd460381be2fda2f3c68306f30de464a8885073619621bcc39b13a605dc1bc85e7120a254c44586031d521d1c61383b718220544645468387361a0a301c39b0c063184341c4dd0cb351c46514603873610f463f947109ae328a1bcc9d302ee179c4a38953046610849a087ef1042328c655850518e2322c5ae801f029a34ec29083791939179e4e982331216224421093411042328c65585051916214c5ae45a584665aa4b344591834e02e4ae1967b11261fb44aa85628b1717f43018ee08b0b003c00b8281295515f618a86e51f3514ce3418e148a5f4fb4136452d90765e6a285c9352591132659884bb8f2a075a254d75d2f8611ec00482d705c258442188433126a17e42fd85fd001e004400984d70516128c1b384a90aa24c0c94480550632435400280b3180617748fe44a98866004c21885fd1eca5f0c70b8e3300be143405985dd30d5126e762920e888b0b7c2964415add21eca1cccba907310d360b383c4812f025c851433d8f466222198c5af09750c9e1d392a4847b0fec28a4207874e2bfa002c331000a0cf41934137826e205a0f8c22b01722b1a073d4e917dd007e0738581069a007c0599735088a14145ec858517b5039e1a680c9003d02ce1a6801f0a0a02cc13b993081670d3400f85050b02165c2c58c9b0f5a06d46b680e72c6608f417480ed044e02cc5708c4f03ae62b4649852f030a0282073c0c9040d02ce031977e803f0d342c080e7016612a4285801f0b46298c0da82412b8e090426d8cab03e21524c2541f198aa075c63c84cf0829007e28584a9069a02cc073858115b6312452b801f03ae3d8cb628c5b09b6322c6869016803f323c120984b0a92316c2a28c85107231244108a5715b606d42ff8a132f1631dc61084d519161a4c4d084c907360ea435f80f91812104411388012c4e060424d801f03e2032c179450b89520d340598581097711144ed44a98952323c2c58ca08953168c2c88c8688f30eb40eb4467989e5b145704445847e06d4316800103e510566868c8281cf02f4137810b082a039c22285a319162b6c6248f63046658bc581444584de13743e640e78b020d3411e84dd01ce323c2c58ca1036a571a20ac58102160d3411e826f082a075c26e984b0a8a135c0738cab18aa319464c8c83105610f435284671232246c4958997097612a436440e7869a08f42c084d73096151426e826f0b4640d46458adb18b6321463b869301cd1056085826f0ebe10542d1903519162b6c6248f630d4e1a4c3654415821609bc6558ae72df631521a6c34d29d62d542d48c8e869b5aec1a685a507223222073c0e71c7d0e461a685930b4a535c64343798e0e32d21a6cb550b162d64b5d94d716b50b9e77d924729050b3e2db8b4317b616041678bcd282e38141f58f751bea2f2cb9898c2859f2d0c5ed822f0b02059c5238bd1062e2f5406882cf020a080c06f969d178a20a416e8bdc859f) (q (ReplayFast.packedGroup 6 0x4e640ac862b174a1954aa3897d06e6597a0cecc5b0333295c0398ada832f38145ad418b842e4b820b6cbdb178e2f545f09449179503a65ed8ac9178e2f843388bce8033003417180192f9a5d4c1cd816d15922f1c5ea81510b0203a20b6d75307360b74be682e3047e09bc01781f503ee067c0a08bc517b6291c5e48ac9081a037c11c817512f103ae11f8dcb00024f4a074cbdb179250ac5644019801a276c1dc82dd05c608fc00c8037106e08fc4ed83b901d6136cbae80e881d715f450d40e989b65f0c23d89fc806f18e46024019906e00646dc87032d7a095cac94019805e50ba006c00d15c6322c0748c2702ea0064608839f006e297c118888918e103a60068c8b003230443898ae302a200dc52f823102da03a462888212afa0ea448288dd06920bd407581d7078a578c9ae8c9481d700dc52f8c8b15c6003400c8c1102da03a4628819716ba55f4482888b075203ac0a8818b0a9223e40cc419787521c4c0a8957d120a23741a589031346242444c88210b4e1f640ee98a5313e0de20c5c0eb10722b8c0068019182203a4628957d1206268c0b68c8b0e2656d48ae8dbe81d303ac074816f8772276a074c03700322b8c6458c1102a2003438987bd0e5e01247188a5f0462075c40d95e3192a05b4075925d01d23fb20b6c0eb001a322c00c8c110e262b8c0a887bd006e297c11883fb07ee2d746288bdd04825f341ba89db1082075c3978c711036578c0248c950002434477a8ef931ba150cbae40eb801a322c00c8c1115c6054401b8a5f0462328c0ff8599103e259c4b78945135e242cb70957d09de314407583fb16ba5f340eb90db22a2578ca1a8737192a05bc850934481d72b8c00680191822322c0ff896f121655f4628859927d21454be681d680332f740068ae3191600645ae819701d6309c0b681d70e1a1cfc0d583a7193a0c8c3d0861682db2b8c0758c2702ea065c00c8b5d2f1231448b8800d15c6322c01b8a5f046226fc484896b03fe328c482888b1042451475488f90282152426797db18e231fc295924b193903ae0cb800d191603ac651859903163144839816d19f9062e6ef818b187905b6645800d01d6328c0cb801916ba5e24a198c508197032c063825481d7065c006803714be5f2c6288821033a30f43d18323047a0e6c67e875101d61c1c4e440eb907200dc3c880eb0f2605b447c85dd1fcd08f600687a32f963144410803714be2b8c1188c8b137e240c4d187d52aa21c1c0eb83b70ea220e43c880eb0f2605b447c8fd2833b5f2c00c8b5d006e08f20cbc01916ba003401b819d18a20fb461e8197047b161c1784197801a06746288c8b22e2065cc2a8ca2832f00340ce8c5107da30f400c8b5d18e2065c0eb8839064e152411e84cf22ba1f2c63f93e7253e3272193cae3184e06740068c51104200dc52f978b18c108f6006819d18a20fb461e801916ba31c40cb81d7107245c40d99537061e208401b8a5f0bfe507c2a484cf2a8a457463f93e7193a58fc24392a117ee0d444e84197a2e2309c0068c51104200dc52f8ae30462322c3af870d22de06ac05083271946327447c89cf032d067600c8b5d001a00dc52f8ae30462322cbc481d7033a30f4204823d0316309c0ba83a70e7e57c44da82d50c0608220c5c23d001a10245718c8b00322d74bc481d70e1a206c01b8a5f046261741da97cb0ffa0b546518bf703fe166406f896712c626a44d788590fee57c40c59818847b00345718c8b00322d74bc481d70e1a206c01b8a5f0462080c0cf81ad193a31c400f81ab184e5f2c651956d015a65540a086208357003401b8a5f15c608c464596a1074e45bc0a097db194506765718c8b00322d74bc481d7001a1c3440d8417063e00dc52f8231140a280c1e382d51bbe0ff45fb8c2711f6103406f96a102ea0e9c39f916f12be0c9c0a0814f2be2328c03597db136a21340d58c9c8033003401b8a5f15c608c4645801907f20fcc6288c3d033a0b546ef8ca317ee309c0ff80df12d225bc4ba92eb039208f200cc00d19162b8c0a681c3063e00dc52f8a051406086400c931107ba067465181ff0d56259461e9393174e3274be4803f0fe50f765718c8b001a00dc62883dd187a17bc0d38c9d1d8e0bc21eec00d15c6322c32c8c5081d3150c47c400d801a314465580e916ba2b8c1ee8c1107ea14521eec00d18a232ac0748b5d15c6322c01b83dd19464e544168c3d17ba0e6c3ac917087bb32ac1ee872501d22d746458037196a32742c7840f1c66325427887a70b1623e4041850920060bfc802440f995603a45ae8c8b07ba1c9465a8c9d0b1e0e6c0068c5115c6322c65580e916ba053401b8a5f046234a461e96ab2f2650721eec00d18a22b8c6458cab01d22d740a6803714be075c67e8827105a328c20783c32ffe62b41ee88f9192a5ca4a6b8c7f193a12f4638440f801a33f403483dd95c600dc645800d18a232ac0748b5d19fa075c4168ca3104e0534bff98ad11f2065e2a18c94801b2b8c6458cab01d22d740a6803714be08c40ce8ca30b36065c10583dd081e075c7dd85d7001a259c4458207184e4e8461e8409034a2f7416a8bf701be4d0c0bb8c950eb65fd4c06935d135245f434f82a731b1103e0748b5d19160674651859b006e297c571823107761e9c63085d525da24da1eeccab032e083410580e916ba) (ReplayFast.packedGroup 6 0x104c3ca410f810e137425480688007137462b810f0006021c26e810b037601a2087c08700ca137408584a905d1000e04384dd021620e4001822308261e443a8942081db088cc024003821e03b441c8087022e091426e84d70236088c209879529da1dfc2ee84112eba3d948ab922b2452000c7eb40ed89ba5dca048d4a90cae3bb2043c4dd0122221413784d700ca024441c80870dee0914076415584be3b2a08ccf650f75021e11184dd2ee6021c048875f022e137426b811b01fa5d74218868d1eca4b4c3049003255e01dc9394087812220e43af8065022e137426b811b04de03f42ee85450f121e34bb9975d001210c47b2843325a618242fd80110026128c76582af18d215a41b18365010e046403b9274810f05540e892ab010e49aa157c01f30d503b60878bc281231374be1851480cb1374bb9826f0236137416b824501da0194172810b0cc2135c99a809104da177415785e508261044111877f0a6e3d9430b42af84da199c5e785f517a1024626b82e5022e09bc16b810b00ca198499a84dd01fa0244157866b15de0f1418f8b92855f02441728117048a09bc16b810b01da0194330841309ba5d74c258839044610c421999030f1e17ec0088951055e089ca1781bf1d1216f2048c4d705ca046c122826f05ae042c07680650cc2104c26e85dd0bca489420880911dca14cc22d8f650fd2185a048c4dd021617dc2f640658826091408d84dd00ca4084048984b0a2b5d742f64091823601948108413044613742f0975d0bda64acc8196131dcd0196122811b022e03b426e826f012248942f285dd05ae2f4426b806508260b9415d975d0bda1d7c2a28dc5206a3d9428a83652b6e5f7c00f9274812317942ee810b09ba045c16b826f17a2104c17282230c0644f4577923d012e12bc04846039cf210cc0078eea85cb0b94209c4dd2f850b9608d84dd08260b5c13782e50bba00247228603043610cc2188f65002617f428686178cba02045e7460385ca177416b826f1c8a50ec26e8413021617b432e913d15de48f22f6c4dd0216046c2f645f7aa4e0f12172c11b09ba104c0859021325a5d84bae82e48beb003400f864903ad17b617283c48bcf1a4c4cf45d78a6a089a2cac70d32a904ae0958a18882b10542ca4591890e16422e7c37f08461094ab045c9af3614320e3c08d038e3b422e0c08d2a723bc228cca512a56310a05fc0bf0725144e1d58b3888cb2b9c1fb8acc88bb31f469a4315a2ee464425690428427582c7e383148233088c95a4091844648da001c60f04260244c1881190ece22bc45688a9110626449898727134e441483b8519000502462c0860f004e096c02a851912da0d1c289845d114e22bc4549215090a4c94433931308ca0244a5742138426012430798310b82064493d8465129d117602a845d0a2612ac90e45a58d0a1ae219dc08506750bbe5ba82ef075a29d2217c6a7085d056610488cf02b11676349859d28ad0cce0fb83328b3f021424d458f965a2cac3328b1a8b174f6c7d2457d803e575a1eac7d307a915863b68d812cd1146e352851a8a5719cc508452981c209f2292c4f10ac1146e41186d0809f013c7eb43bf956e0efa1bbc3b506ed0e562ff97550ab102fe05f83948a2b5d74be1856889df542c9e6424d887a32241268b5514ae00342778bef2a1a31a2277c2d517a9093652b8adb001a13bc5ea823110760b545f78515191e018c9c38e8918d2321c3cd824c8a2b1a9c9278c6889df322421ec43d191e2b6c0068bd505aa2fbc6348a570462123e23d82bc887b091c56d800d0a0a5f4c0428c69087a0ee45ea935129ae0b545f78ba9091e295c05c8b54891f086452b823101be0414439939927760a4409c9413091e05d49b68da2891f2e1c6b483ef1a4510f61238426881f167cab644018a9a01a21bcc5a52916012c1bc43fd8e7e0e9cca643dd903e1674a91439f817231a21bcc821080e5e1c9b5966b0e7a1834b2786290e1225f49899325114a25c44cd86a90ff10bb615c82ec86e7062c2a9434b8002484a19dd4c701a6012200cc3bb003109262118248864f385c0fb43238002021214ccb650f5e1eda12ac76708ca3e4a11ed75d0675002e46985f70dd2002c45241dd83164f3c66c418b80c61fa4064818b035717e4218418b8d86062c17497890031062e41786d90a0a138c0ee85ff0dba018c84c81ab0f1e17242e782dd031607a411e80090bb508f61cd85811eba387c9df97148317138c07c86d9047a44641138009031508f607c85db232e45b411341dd80c64c320d5c0631b5506560428a2d00a905de4c6954e812b20ac0d583a3032a241cb838177046e101c06f889f079602520cac0df10564bac46689991c1a25640ac95d3307e1a445d2409583560ea40ee8195129221dc04a4195835620ac445894d012a4bac43d8907133a0654b834095880e08dc06f81770752077442c809527320564495824f074638347898959016e01ac11e9565117622dc97b8299278e17d4a348855129604a4292423d8e8a18bc29441c78d26146c9be4195880e08dc06f817703560ea40ee8859012a4e640ac83a31056574cc39983f26fa231446088fd116a100483a81c70329077641588731202264c78997072ba661cc05c851b1a4906ae06f882b0d4e08dcc3e96f92ade41c4ad986ef120a2404348807311c6))) (q (ReplayFast.packedGroup 6 0x19cca7c43418d1211fa080d1610202385c81e4101815a0024001847328765f0c8b381010bba02242768b0f1eca1b7c8af971f01326562080c0ad22c607dcbd08576808f0d041b195831fd2008c9328f0704320d3492680430856023c339847b22ca092c1b69267068e25b47078d7528fe229c457810101fe4c9c023886f2f46124c37081a70d4a08242ef434d86ca0d321b6c61d0dda49621a6c21906c602b4932834d24bd0d9604c925324b24c6402286ec86c741bc70b9258869b1d4c0fb8576868350ec92c432b80d20b9617186d90dbe0b86981893f279a190216dc48100d10b5e23b84e4855f569c15242ad85720ba2090ce9b1b49011e023812110890a96528941714b90a664018aac84a754bc129428f8172547212fc133014e089a11ec22d309d0756206853a818b02b406241d181be1fe44c588d106da27320d5cdb9165d05560aa826c82cf4944c9441578c1e62da0aac26f2ea64fb208ec5651b8e01541a0832b2281046e3189760822f18542b64115882e2dfc51d95a90791043e0b8817310a9042e39f892481fb441c941851724e503be00182f081c71c34abf40b3a7721f42055cbbf28850206850853c80f70ea448640778e2a0fdc0ab40658aaa303a010c5b7054e16fa00acc6915ae05345a8400b8ece075a003d16907da1b52002c8db1c3d000e08d8223000a11cc234802108f6019400a875f09a6000c003914902ce045cb0c91753276140a003c0050042088c08d847308d2118c07e8007201a4b1c93f804b2399001e12580050042088c23d811b08e611a403280150aea1d7c001826f000e3fc480886290ece01a403b800d02ce045c1e183c52c323e2c1b488c90d163c8c1a788a700163dfa003c11b044600142398469004211ec03280150ebe118c00180fd004e01ecb9294af2e424a0c8d380070ece01a40b381170786586483c836906fe3d14026407b800a11cc234802100ca1d7c03b80690ece0eb403d928280ef0c7c1a640158ebe03f49648b3123165a4c18f8347002a449a032c47b0042001423484730446046c07e8065258a403c940918b2332009c03b406584460014239802103ae640cbb0816700ca01a4001826f001a0204b0d94712dae3112040c5b91ba901961cd84ba8043059c001808100ca0324b4782d7022e50e4383800508d211cc26984630446046c07e892308f6003c15c8291015602cc1cd8115078a0f0c18f8ee324825a4cb9180210fba2eec2db82a52f92586465b81d70df25cb42568ba3292e2fc2010d1b100422d42059c0032d1e01a4001826f2e7633f44e08d991ec63b8c2cb93b512c64e6437c88c732b902ae08b800500ca11ec15c89230022020406482d702ce11cc2698223000602ac8f380690ea2211a055c82f05ae045477982b10f5e5f24b87406580ca02043bb8167015501960408167000a11a423984d3000602cc0328725105e0a645b287e726a626942db40658236000c00284732872059c08b8081016609bcbaf85810b6e2f7403280e30736113a071cb4300065a3c3838069197a336c08a814d30325f245b540b381c6059ca1c800508e6000c08d8b430166160410c849b029a0e6c66d4021a4fa00842578913012e3e2c955907881c7059c0018af101661604a0b8aea8167001408b943908e65d7a040c081000a11a423982230006046c07e847b148a16fc93e40878e9e0e92040c1172872000cba68117287207da010d8692d250016be1800504de00341118021010e045c7c3800302ce0e6c059801f01024b04bae974c816731bcbc88c44810f00140b3822302365f0c1e2975d119100860018553000a02cc1db80870006001407180b32eb2046cbe1839b02ce385cbae81f72782353cb5983b704de1d7c00484e301de5dcc111811d05ae0ae4af68e1f1f1e15e404092cd0c220082040c00d0d26586c7028c5480430204966912d03aa145c01040e3800a5f0c3c5975d1c2e000cbb986ed0bf6038c08e82d70572425cb8540e3800a02cc1db8086816700143c597c32eba002470b97730446059c08d83bd04de0e6c00184e301de02cc08e82d709f25cdc071838107b63ab435b8e271c9e0ae2059c167073602ae0018502810f001400481670006138c137811d05d25d0c96c87bf1dca3bdc0438661015611aa043c1ab0519001600184e30166002411197c3021e53b4c23975d2ee6021c137810b0dda02642fe854d300e563c16b83671f5a001427c410b82365dcc1118087021e2bcc00f826f001a000c27180b300125f0ca769847090a39e470b975d25a60b8425b80fd2efe042c0aa98e92172259449384b10d26366caee8c1482ab5dcc11e410f8166000c2a940b384463db4bb9808700d25d74be182e10ab5021e08d826d00061534be180090006138c111826f010e0b6c96c84850aa6122482f8af3323a2064059865d096224a44b485d317b5042e91b921923fa21a47ed4087810e5f0c111800304de154c219843129da14b400780110bf217ec156828f0cc1021ebe180090006138c077822326ba0614ac7813d0e0a154c28794ed099a15c434c4065905619a46704003800601943da4003810e13745798223021e000c043806509ba042c26b811b04de5dcc25481d101425fd467e801f03ae116412292bf24fe46242f097c32eba0554c739751224a4abc1d789b8848b193c0eb41d1810e) (q (ReplayFast.packedGroup 6 0x124e0018a468923000c52c448b80062922244c00314a911fe0018a4a88d7000c526445f800628da22ec00314a1116e0018a6488b3000c527445380062892227c00314e511260018a76888f000c515443f80062902213c00314ad10960018a8c8837000c550441980062a8a208c00315490f560018a80877f000c52e43a5800628821c8c00314fd0e160018a3086f3000c531437380062a221adc003143d0d1e0018a26867b000c27442f380062a12178c00314b50a1e0018a2e84df5abc634425f9a6a0ea422e4117868e045a0fdc64b18d1020e6e484af244101167f580831f0601147f384af08fa50ec7f241ed800611ccb11404581063e0c23d8fb11fca50ec98c86ed0bba086430e804509fe3f8c06080991fc1059600182f282ab0ae4094d60932010246162891105e20ed42118425050e52d412f40839c2e3f92019c83704da12449e682d9195d0086019822305c60084b9a808304da024439287790d5e02145578e63043102461718021010609b401989db012211cc223409185c60084b9a81ea810724d4010826f05c6276cb9a809d0a5e0b3cbaf402185c600841378f410106055404880331bc20b7404e81290a0a147c01a8ea10a9504a65a18085155e50047558fa2812300840aa8033013a09bc031877b0e3a1c8c2808b43010a1b6c7a08ccf280100860aa8033013a024403184db0f121dec38e8723010a1b6c010975e81232b240aa83c106d2134416e839b04de075c5e28bd314d61ab41378a47046227ac4f3846309b602445ed8bd100e201ac412913f003e556c761812912c505560198725076a11ec0aa84db03c9055613783b507363d045e78ac905ba09bc5238bc5179208c406f94b91e7100ce36e82e31f9620c4137815502ca560470f930d03da07ec1b3826d00664fac9d38e9d2956203a0fdc1651f960b7417193fb106256040aa8e1f0d2e1fa404e826f084611ec1da8377112e509ca2c84d5059d07b60b2930d2f0a3f2c418958102aa387c34b959b0fd22a442ee81ed08460ddc10e90a083db05943f485dd1062566c0aa8e1f15224c34bc28427041a42820f5d12b03f5059641887e902ca177423983732e3d059617193bf02ca05560aa803f05ba09bc0428db9047e2cbc268843282ab00fc98c82e305ba3f2c418980b0fd2566c0aa8581261e0ed40f284d51d4907960eb8bdb104a35f204ec6cd10620cf404e961f2e15059e1d581d682230444136409d867a07940f5812d01921b64b0f809d067a09bc418845305ba204c23d81ed03d64fec3d494bb09a213ac0b38135024e2f1a04ec2e90d6a0d2419e826f2d0607b40f58453106200bc724961f10c602741c283be8693385c136433dac3e1fa2144c02f078508b624f8b6714de32f41448121122d04a6245812883e7000c4ea4129881a4e644a48eed0cae014c39995a1117621640948854812308c4083887710e6222c9cc892b29160242089c241036a16bc089955d03e5044e0fa81f32be6044c1ad40a7979e0b8c053418ba2f6468a07bc0f719cd048657c913e81ef000c5348aed19d63d04ba740a79886062c62f84170006029c45983790736135411680f7082204849758907083259a45d083b703ad04862248b4e81ef08b426a84170006029c4598379073604843a883b7169e03dc20c890910f60cf42249616867b57d422c40f781ee2e2a090c0a7169e0de41cd84d5045a048405383910679048600196170242367219ec379082e08b400180a711660e6c19e974b07a90cf6be19852845b135420b8003014e22cc1bc839b147a2a5454b822d067a2a74b3489091266535c54d8f2108bd0cf6514839b082e1d441db8a7d07ea106448488990db2375421f87ad15162a6c2c98b9a845b2a545148a3d107a2a7c77d85a9121208b444c8a9b067a1d441db8a7d17362a2c36c891c867b28f454f8a29074a2a72053c18b18be0de41cd8003107a13542828241082608dc19e847b03ae209cb348c65120a26bc20d95b320e202b47a082b90db20b641a4870d014e1cdc3b740a7814e5d740f7441b88b6104a19ec37907361354282841308220edc19e44118006585c6ce98f11b4d0cf601782370a0a105c19e8b2d15fa2ca41fb87130b463bd42c7433d8a0a0cf44108c64867b13541a4833d000623b4c3f8d408693000c208433d8a0a31941fb82370842241446e85a302a21c4c1a4833d08360bd43cd9037185d104e0018a5286f3062c1b480030826113c62f8a530a0a319426a845b104e105c3af81bb2b66000c7a082372cd224049cc8909126624144d7894d1116242c36182d913ea2b5462c8be906f2024222dc4d501c23162227c18b18be104c20b875f0376000c4599669121221ec26a844f2c2e2a5422cd3971b39113e484887b00062d3c5298449851e3162209c1d708261b7441b97c30f21104e20b875103761d6c2a88068831751c42098417073606ec0c586dd0ea25bfc3578b8b28e5104e20b8413037651c2209cc650ba2105c3a89471073634e436e849128e615341f68eb3185d10466d4819d30fd0f26307860b22cd0e96b578a9885831124160437986f210b4ad0437b844649a21b6c50503ba154a173c00309d908b6116981705ce0fe425684f2863b000c27342b18562006c988831c86cb3684a6d96d31dc90d8eb488366869b05d43a189210de20dea0bcc179095a) (ReplayFast.packedGroup 6 0x83419e83d50b5a0e44b9782f3090e1774889420d84b21c94391871d00ca13ac05f814d0b5a083212cc71d0e46019436d800d0e4a02fc2c08707181e08a40a6823d90526062106cc0d180e12f46024195963e0d1c56b84bd164504e609c83191f5a190c7c740d780ca1c7439186db09d60cf2032c7dd0f061e0403481950e4a018c06b8085105e1f743c1802113b61c8c20e85030e9a1e0432080bf0e3a1ef4106823d16862d4416a8064847b1e0c4ed85590f0208f40a69127224a182c19e84b709321a1c88984fd260a40b211ec49b15d22c245838ad705aa543457a41958e4a018c042882f0fba10743a7874d0f02190438e8723032a083619b83350642435c85a8319062609ca0cad7650e4a018c04280bf01a6302c88e84f11819035e39287dd105e15643c0878305c201a205fc23d0e4a02fc06b87810e4620bc3c186410e32018c106839d18d24b5c0ca905d2b0602e42cf8abc841b0fa41068a38847b02fc41780d70f061904200872500c6155c21440d7817e20bc8de84010e3a1c8c0fc86db001a2fbc275869f00c61d7c3de80d7047a0964b478c89282e17dcab5950d2cb61f147008d8d28d239ac30586732cb2261c34d4259847a035c200871d0e4607e436d800d17de13ac12c84251b1a08ac06f8285020a524443981a5034e24ac6b98d9128d216b4822428588020964212839f0479096606b872500c6096404285330431096611e80d70e3a1c8c36d800d28f20964484423d81ae100438e87230db600342758063087e2e5c5d685a3046e20ac20f949b121224cca3484ad18d1035e38e87230db6003427587190802018c06b843f172e2eb46348d0d07522af206bc4010e3a1c8c0fc86db001a2fbc39284eb0e32018c1fa8a15327a285c2128d8d047a035c644423d884a535c6348d912eb60a3a106c641083a390c151850281af21e4b0340bf88021c9403187af0f5a02fc5be84d31a5a34dc06b8d5b092a0034415823d12122264c3683eb034a570c63440d788021c9405f8d3700c62df43d78d2d07d61eb46ac84d30b123c3a05fc7af08021c9403180bf07d264f205fc40100c602fc06b88f50f5a08342128d9317322e5c12cc7d318d1083605f88ef1202035ca368c8881af02fc47789010f5e10043928063092a18441c9800d07d251da05fc72301ae1eac3d687af0fba1e6c40284010e4a018c417828504b202141c983e904320c942e283d305ea1254364820d1ffe02fa106c6670f1217a410686990c091b26b528b128ccf0214402811d210a5dca24ac7230d911006010824c850b1ebc3928063050a0e4e0428666850b1c9403185d10e46035c3d687af0f36201441783e9050a0e6c82b4285810a086419283d30b8a0a145b88b12864b2c640a58b8e850b0bd4192935d0726100405f828508e61252364c4db086109666c98bb1010a096459d43e987d20fd45c745c58b8a555c5d7423d96fa08f46964663b2a2122a147c22b051d0ece33183b2860703d41814133841a04ca285c50b20391ae615a88d88c5f1744317427d8ba209f2058c02701610c6e18d848882131d0c08446b788f639b22dcc60d211d022e1d39414805300a4045430b861616e2358cd0d11451abe1d787da8d5b1344450403da64600f2355c073297d0dc66e286431ead0dbe36f8aaa8217102c0854159881a0dbc1b881588d53216cc0f44f989f206521b5c36b044d1a6614180ee857f4c54101956c85530afc154469789a21b6c8188cd731611a3641787e68a83034c10c4127824e089a108c2110a811a2e89f8967135e238c41283a702ea4dbc6748ed72b751a0e20680df113919c659990128cd75d248d246618b6a4e0433085b68cd316f4ca385b48c2f5c6c30b466795f664f410c466180c654ba32fc0a70781024602192c48007000c048422d800608b21b6c00306d90abe00182ae822b000c08a42a580060a920d5c003035514a600185288a33000c28c465b80065f8232cc0031c91080600182008bff000c476443d800610f2126c00304990666001819882ef000c0bb44ef8bfe13ba176c00305d909260018248832b000c0ca41dd8006077209bc003026d181e2ff86068caf000c5c8457b8bfe15ea1d9c5ff076519260018a6c8c87000ca2c429f80060a7a31dc0030cbd18de0019250806b000c01a46318bfe3d9a1b5c00306d518be00187c88997000c26546178bfe190a30ac0031db50676001819c862f000c18b4611800622ca304c5ff3199033e00180ce825f17fc09746058bfe54ca301c0030c0917e600187a48bef000c554427d800609f22fac0031d0117b600187e0852f17fc14b45e5800629ea24fc003093d1576001855c837b17fc0de45e18006467a2efc0030f09174e00195168b7317fca9645a9800639622d1c0031765164e00196dc8b1f000c8fc4579800639022bbc003294115d600195a68ae3000c537456d8006585a2b2c0031ed5156e2ff86fc8a9b17fc9d2454b8bfe213a29ec5ff2a1514ee00195788a67000c516452f8bfe1f92296c5ff283d147e0018f408a2b000cb4145038bfe5e3a280c5ff289d13fe2ff865a89f3000c51a44f380065afa276c0031d3113ae2ff8e9289d3000c85740d78bfe035a273c5ff25cd03ee00180fa89cb000c51944dd8006276226bc00313ad134e0018a828977000c53c44a980062a1a24dc0031445))))) (q (q (q (ReplayFast.packedGroup 6 0x5f0c538409f803e0b5c04f826123f9016e76c84730655016699a805900b6029435a8f270d020dbc3fe99110789029602d847b266a00bc156405b85c6108c16e8bc70db2008441f847b01ba201486880f105c2016c10b939d010a04d202dc02101ba201486880f105c220fc23d9335005e0f947d580a5026613cc07d818b02d6016a099d0d1107e00bc11383890782254409f8133031706ac310413382d604ca09fc881026704d45e340f189464ab4052c01700360294bde822681bb008441f8485005e3bbc33e841d09462dcc00880a5109618b426f8b432802147c26d8bc517a62f6c6f98be080b3250402c883f08460b7448881330cfa02a410f405981b2250423d933505d2560c1e283bd0ebe20dc3a880f10c820f9c33e903116e615bc3d884ff16da01645e88461003e57b206cc47b266a0272066c45d1c0a0efa04fc02f059a2f3caeb84d53275027601782b881370374083404f80c631d2017d5830dba385c017809f013600ec06394bb09a22394027809f000206bc04d80c7019a00ec2a5813f0c6252ec23480670dd6160410b820f05a20364366847b078658641e2852f06d2118c24f839b013a02b436180913286174c8cc818b07ba5f5a0d7c09f009e033400081ae8137013c04f80cd00021964a70809b0bea06be017961f0d6d0336366809f047e013c00082e3007615e4b438581005e02740568bdb09260334ac3956c827f04fc1718514827f00bc0d78001013a0f0c1e28309027e11c470f409f809e59e41718289013a00ecb3c84ed08f60b8c32d809f05b252ec1b4828b052a156cba4428b88c61b0c022804702023c141e4810d22f622a498986530c460a2c23491a0809f00bc1a482e31c2e1b3424f86dd009e0adc16c809d05ca366431e82f306ce05047b181d70b2a650a179c03b013a02b4a6584d10aca366431e827d0a5218bc1798d1686333df42568fb2862740b41ac91268317062c02242fd8b02020c6e484ab24450bce07080df1a3a346ca028af684bf097c69a8513163d0b863c1872c85b71124463841a854f0db4271856b0d590a8ea1d8326850f059476380ee850b00ac139c2db28a100ae7ee802b08f63eba12dc2b904d900ae0158f81009f385c034402b84e60a1401f9745115600ac0568fc10c26096c02282b910da0ccc256804f1fa90a1602282851f0209cc01f8055039e1e1c7ea82871fb6013e1518099009d0a8e30e86ed00d10a1e2c084af08f90a1601d8a8e84e74c6403442719bae182212ccffb1f1612b480741fd8086025c0fe84ab254d09466328b4f09f6310a11ece531eb2087ebe88226841b20ac73741f980821e520eec6a701be103411c936530c65a243cc86a912c625bc035807127324eec4e68675011a043cacc81db3079043e4ba885920ea043c45d41db81be076a014c14d0312052c014885883b706940d0818280f319d4046802300f2212443088652636229443682fd26f9065605c813882a70384682413981c234aa09bc063182504be2d0944112ca268c9c9896311de25bc40f84092b923bf40d281db0f4623dc05787d50dd2544c341885901ba1702061c7f70ddd02feaa780ee80cb118c020882f0dba339429b40638082018c31a930d08e638ba031c0630082077429c406380823a24031960f3205018e02085dd0fd101061118065025e030c09b812f00ca1c940619813228e57fc72f8db5008202fc031877b2e360a9c75b8399181a303c5a38589224504de9e693bc818704bc061878913b604da097c04101860194391882f02721ebc218846925ae248c30b8011025d04e6032868c826f11cc173412f82ca24e429340d78022248a020c7230e4a010413840c381861c8c21883b31246004cb23871d0db60e5423484d109b6118c00894450e4a4f1404e80212c42019405f8063105e1d7c3f394fb025e185c3d787ad279a129c34b86231c120e6c2c58ebf03fa0c5411283d7065d030e39186ec80cb1c940328063010a1502032c0d70e461c74032820d01861c9403180850db607e407787230e3a13ac2d6972f017e054436d81f90e4a20bc3af822313b6091c3c483b9027204dc8939125222652d486b911d0c160c742158673218209443798463043d030e106871d0e46019436d84eb0b0202fc39280630e0e030c299835b09ca0fd41f7834708a6054c1c2855d0479054e223872500c614cc04285ad13b62b5c9a982870f124092061c20d0e4a018c042871d0e46019427580bf018616b456b825907ea054c05c819513b61e2496b902c84b31c7439181f909d620342c080bf0e4a018c5588abb158254847908487156a24b4a4b84430df6255c14882751a624f540cf82150abe0e5c2788789268a2afa061c71d0e46019436d81f909d61a7c2c080630ebe030c5618ac515622aec11c88292cb63a3c3cc80df04e5030e106871d0e46019436d81f909d60fbc12c8b3513c2278c57b8b1701862cda12cc22b041a02fc0a9871d0e46019436d85810e0e096459f89430ba9096638e872300ca07e4565858100ca1a7c3af8ae101c208ac142420d8e3a1c8c03286db03f213ac34f85810e4a018c3af820d1566126c5848af5160208ac06f8259160e0a1641487c52cb63a3c139d5251d86182c6814259893616b456b8b05051e514c790420d8e4a018c5a3872500c6021438e872300ca1b6c27580bf029a) (q (ReplayFast.packedGroup 6 0x1fa4002801f062a0f0c35b826306d20c1c33588a72e924be40299242804b1b740058057005e1b0c16e82e30b9e007c18b8315130214448274021805e50ec2ee81f700321b7423980090016560c002865f003e26041e282e3062d0016013847308f6001402180270042002c3be836f0f12013c36c84e300ae00bcbae80250012387c17484cd057203cc1ec94da809f002c3be836f0db2138c3c48057005e0ef42ff975d004a00244fe82e9099a0e0415c820f07b20d92002c04309c6015c41b86d9004e00bca28801900121334079820f00161efc010802505d211ec04e975d0efa0dbc3c48063057201140f785bf29b6131c3f88005022a3002010c00b00420b8c1dd80e8804f006402b802728a201640f9801900ae002c013945100b2007c021839b019a15f4039806328062b84c538518804f006436e8057012211ec019860f0ebe1b0c231847700b2009c2f5898311624b6a021c4db00ae0064a28804f00b207cc021404f89aa151421984311eca004c2fe850d00ae00bc00f808930d5010e00c8057005e010c00f80648087015c00c945100b21b74048800b005e11ec01984d5106e1d7c36185e3110a5d74be183132da264b4c95878f2c0a637418f874b0e9a055c08b86291f9e49cc99d8bc2806700bc4f6401980862d4402780750a0a1354005839b0d86319c2448c7501c200cc00c9845188900ce02784db18ae00cc18d407589b615b2027c033188a002c1cd8d8a80872b5c0218075188a002c1cd8c692cfe013a041c1fb18dd01d602181c30016008417183bb0be211d2021c00b008600cc622847b073600bc5e882d9308212dc03a841105b64e6c2bf407583ae2fac2bf939b29c9010e01980430016311456b839b00ea1354ac640759b3a106cb628dae80871344633403385c62f42005c2f900ae002c01982610dbe010c11184730895010e0058068806700bc17e80832471009602b847300124b64271400b80ea010c00f8645004a118cac18057005e11a42398ed900161d7c41b80330f2e47143ca93cd0e9a029437a8b5f0ea218745e082e311e20acc11283148017009476c847300ea010c00f864509b6134402b802f03ae1da40059439062606445708ad9074a6144070896312de4e64495890b05b20b8c13e8acb15a60804b8394e51e420324c7c829127050296239822309b6015cc49879503f24f341be86768087009402b822308e60242012c0570446009402197c30015019694d9095095a4b02005c02f31ba1e540054043804a088c02b97c300861322012d773044601d402b802f00125f0cbae8025008607f494592cf232a44bc04484d5009606443598f652b7e019495c4025aeba0024bb9807500ae00bc00f8025147e0c540c8808909aa1acc266821d300e2b54032c4f70aa6019416f402580ea007cbe197732332560c017975d25a6002411180570d8660c413188a92626009468c9287251e022421987670b724b6400781d70c56141c8d5402584460024be195832ee600bcbae92d300ea466400f9831014a015c36184ad021a49c48818767004a10cc37681d724d6004c2fe88370b910296ac18057005e029431586292096298483d81d7011220dc96c8cc2814b098c4549313005e1b0c2dc81570ca609548404075ab06015c01786c304464bbc0529773013a183c00f80a72f865d7466492d304c6229c45788ab264e21bc9b380750b723e4c28580e5200101d602b802f2b065dccbae97c31992002404e822325de18a43388fef1f0a01d47fa40a780ae560c02c40a580ae560c2398058813b00bc18c8fb880eb022426a80c080b300bc12c40578dba015c02c84d12ee61354a28802f00ea0274136806905720b94bae97c31701027602c84d1054e0a8a03ac05909aa01d4b37809c80eb015c02c84d12ee65d74be1836706721fa403a897b0529027602c84d109aa5f0cb85407580b2134426a805705f2007c260807505c65ec4a28802f1302164c00f82a528e602e45ad407580b213542689451005e2f3c18b82cf1301015e017847b014e0ae404e86dd00b21344a2884c101ba0294017977100de652403a81f700ae046203ac075014e0b6402c990109a2029406c83b7098a13541248f8f12a210ca04ec075014e0b6402c86b31dca04a4053847b0139037603a80a50776016426a839b09a25cda06cc075014e0b6423d883700b21acc01781550839029e03a80a507760edc02c84d507361344270857100c632f467186ab19ba60bc66540a580b2135426880a5014e008407440a780b2134426a8075014a0ef41cd83b9014e147c2b88063197a626467186ab19ba61141fb82052dbd029602c86b300ea20dc268802f05b2029432081292ee60ae2052c2e3077901d602c807505c613441e180a703ae027e17184d50736134406c80a5013e51c428c40d9988a2b5ca3896c50831029617184d50736007c04f849f019a51c40908ad2813f119c1df407580b213541cd8075045a00845ed958709261a54564407580b2134426a839b01ed0166017933508f60ae403a8059013e136c6e64059813e136c03a8059090a00841dd82dd09262f6c5e98bc52b0e38d204fd34f2c4a128a03ac07501b23b6203ac0752f86016423d943b06cd01d623d9451266a00bc12d405b803e03342c980b9032d016636e805908f60be403a805b09c6276c04f9303127e) (ReplayFast.packedGroup 6 0x52ec0219339231e560c2188f6508665f0c2fe800f0026143c3dd918f025210ec52181fb0c9e047c95c40438126177401894bb00860c4c7b280992239010e04980310bba16b42f188330086010410d84cb1eca4472021c0930bba00c406c91248063024c2ee85ad0b021414267803103f2276c27c804308ea08640fd8afb00d207cc177859104bd010e28289db09f2133c04985ad0086304c0fd8055163a0bbc12f83f5097a3652021c50513b613e426780930b5a010c02a8b1d05de097c25e81f318020eb459141f387560ebc58240438a0a034a018c1f30126018c26785dd0a0a0f14021820105aa07f4049847b0b5a178c2c088330a0a13b49a5961f0c6e58546948030840359e40fec0d3062507ce234809308f6560c031839b0bba0f04771850501264ce42ee85ad0b02441c0f98fa3216a4494383860f00fd035e0aa8cc719f23404669968119f5010e049801700864c3429840938fd220cc3f394f30126080423d961f01ae149a053c35d1375024e0538201106614143f487e70f5607f4394860704160834b2b82b701260d84a1382830615083610580650401082e3f481fd0e5220cc11182c50c2e081623497c283fb1fa403188330fce1ea430e8730814f11ec3f48201014e080416a88330fd253ec03182c5078a0d440fe85e9310a0f0a100c1fd1cbe013a0fec5c30fd107ee5908c1280430acc01041f38a0a02140248ad718d22d4441981f31f961f8c23a879b03f61c446a68d4b034e14920fdcc1307de35ea0f9c5051a52015e634805715ad074656b88232e1a307202bcb51029a3114b9e91d300ae10446bf820c80eb5f2c4ed82d500ea06d615882d5078503de0da85af048207d4bed8c19102a140407b41598d4e037c206815903a107be353989483cb02b40e482b905220752054c04f0152005c0fd40a980c65cd459e8835047e1414986961503e602a477c81ef261e36e4c2e81e483f753ecb8d8b3d106a08fc23680a903e907ce41a8b3d261a115a0f6d33f10fe57acb2780e10e7a4bf4bb4810480cf019c0f5c0f5014907a615d80a4818b031478941af84661084482888b313656ca0cbc6a5085d062e122800c800b0014143417f800a07b2001c0050005046e002811a82ef001421e416b800a09320b4c00502ed059600282ec801b00140064157800a195a0aac00517b904fe0028618826700143244129800a5f72090c0051a8504760028d9a8233001414f4117800a155208ac0050c05043600285f881ef00142f640f3800a3eea078c0050cb903be0028b1081d30014b0d40e5800a178206ec0050b51036600297f8819b001431940c1800a1b0205fc0051085027e0028d54813b00146b34089800a0c7202bc0051b81014e0028b40806b00146b74017800a010c00b80350b5a01bc5c282d308f6587c1764035800a088c00b804300820cf4260809d006a015c06480530a9e3bfc3ab8607010a0e84069805480af001401a809d08f6015c19e84c50086333c0208089013e153c29a836a806b027423d8035017d027e74f80a6806b001401a8057067a13040218ccf0082027c9ee4035813a11ec02b803527ba02fe0608005067a005c02187dd0fbe010405f4035800a027423d833d002e010c3ee87df008200d406080bf817e1a1430e854d014102fe00280be81830b5475780a7ac3e0ae201ac035013a015c02187dd0fbe01049ea95152a6e0ad4052806903ae230cb10861d2872153468f960d242202e429d40a5800a03ba04ec005013a059204fc351070605fc3fa409d800a015c19e84c50982005c0218ccf013a108c1138389013e00141a8863b12e6504a04fc041078102763ef8bb9059d022621185d70a9d015e0028057041608542d9833d1ca6005c26285a500eb0164032c47b057101660028e3c80af00147298215067a131473b8052802f00143ef87dd0b9a005c3038043199e015c01a8505067a127423d805906c23b34007892280b310dc0f4827080af005c3ef87dd0b9a181c0298057099e5f0a02bc5ad01ae1282029c0052c820cf200bd61f0fbe010402182532a5e394c3ee85cd0dea333c00b82b91272358c1c693ac802f1f7c00b93870082010c3ee85cd2a5e394c667804f03d60e1c211828c809f00140b24017809e1f7c020804304a654bc7298ccf0b02198403784a50b6e0ae40088017003600d40b48ecd04ee188408e8cb8809f0104a978043199e1f7c3ee85cd0bc608f41c791ac8087001426196f50b5a0cf2019c7cb008d00c60198031099900ce1bb8135180a2ffc6068be32a42301a017c00505cd009e002833c8043187c9e4872b00c6187c0108355282500960028cfc80434f24398401996b638145a6400b8dea094c0319796800b006436e80570d8611ec01080910066560c3078059021a3c144559367001611a4002400b805e1b0c83c928112c249b2002c025000a006402b80210016560c02c81d70736138c28f82e3013e5cda012c05700320084ac1805909b6147c16c82e3004200bc005847b00ae0064ac1805909b6009436e84d5012200cc78288a725f200140eb86c3021a0e6c05085190c220da4b349075121224cc81c975d281a5f0c35b402588f600bc12084310a3e5d742fd82d9212e0ae2010c00508e6154c0108019001611ecac18009005e50ec96985dd00ae1b740fe81f7063e11ccbe18e1f004a))) (q (ReplayFast.packedGroup 6 0x1a4c25a407985aa116a03ac0571826018c6008c0f045e00342cd93b512de242c77d8c1480bb04dc02bcc0f00ae300432580570ebe4c0a02bcc05181e070c5e382d5022d014605c840e808761f4484893328d219cc01187c7210e18a4025860b01c2240447785c11616345403c81712cfa1ac201fd59526de5bec315827a80632b3411880df0d4e000c0078c01105600c401f8d451a7e54045cf976d2df23cfc5bb80ad1aee0e6c60d8275048250bc15e9323306900fe706887d2e0500c60078c011056000c566875f01be1a9c09080731c1a16acad994b110e64bac1cd82752732241c1bd93bb2e0e00c45ca8d2101da0bfc1ab40318d2602546b0401b85760162009c75f0f7a0cea007c9db0026003cbcf8030801f006c1dd80850026003c5e8401b8086133c00983b90776000c00d85bd08ea2de4be484f5266a06e200dc47b04465f6c0218549002605dc1dd8247000611a400d94ad04361d2c2848d3323ba131c602401b87720eec1cd961f010e50bc47940138026088c02183bb04d60c8c2a483b9048e210401d961f151e30dcbb099031c8600fc50d89fd0c71004e0218549002650e400980030776010c267884108f620447968b8d18f5004e02184cf048e21042f4822307720eeca56821b2ec2640c3a58013048e21042f4962d1b7202140f18257066222041f1847b01f60b541ff817a80270eec11180432f3e52b4498854932065d84234847b2b06133c12388410006014409a812313fa085c10e805d0026006c09e866911ca06f2028c0430a92088cbb0821b2f3e11a423d958302ee133c23183bb0ebe091c420800300a2026448f83712f8e0cc416a8b630a81014696980fd1a66000c006863901a6305499f8693225d010ea5d816f077600c40bb80431cbe1514bae80031cbe360c0449451048e21040fb8051098613146e2856908f604d42ff4051975611ec00484331eca10c402092d9002617ec2fe80a3286e142420a986a808702241dd94510446091c42085dd2eba11ecbe184331eca10c408d8885295a004c4a885fb1eae048c7ac85ff17f90106aa78164807f13b4b2b8187019d00c62b68ad7077605bc86a839b09123074118817503262f4416a888d164e2faa00acc690006600a008d7cb15ae000c63a81d718da12240068c1d10361e84118840b0e7e1a74ace8c57127a133c3528c66801f0b54120975d007e133c0d540038a0a20cc04985810b5a177400184410062543c69480630fc61eac3d4800f00ae01d45e8400f8a0a000c0188833012600443f187a90f56005498685ad001e018c2ee950f069e34a418f93110882010403a82a91686124c05c88d48083024c00880030a0a05742f18441009e029415c82c7044100c600180a70021005600180930b5a20cc282930d26223be2008c00301261774282950f287211ec1b1400fa7de577c3d487e28007141404985dd0062010c06880030b5a1bec00783c706a2587c7ff801708f60c7c2c08a6701225f0c26789ed0c1e099445388d300220054086812b2561005602684ad02564a42008cf4f20d9003eb0f801708f61ef453380152226449c29590b48007024c06880410e0e16b42828003001e5f0c2678c6916a2055467a8cf319a233bc41186a50dae33c4cab81d0801f000c021803101261774068961f1ffe005c383847b07360c7c28295832f860814969846313da003c0488b430c1e1b9c13288a711524c9498980110122183c8369079039a07b4a57400f8736003c00880971c7201fc8134011886a124a007cf7b1f3e12b47d440038062010c06880930bba587c3908729002e11ec2d682b90522000c0078c692b06248c00880130262477c667873713da5f0c231820518d200341a8961f1ffe1c1c1cd831f062602447e795c505d6183cb5688a700a2208c3b792f9281a1b9c4d5848d29ba5c9a007c03101a2010c04985dd2c3e11ec15c800306a21c8439487dd002e0104383831f0b5a178c41985052b06248cbe1800f0022004c26781c10262477c30a8227199e0e2406c866f0c021d7429180b116a2075c0e8800c81635f0c23192d3040a27b47ff825d114e22bc992886701ae403c82d971d2d9e047c216812720fe44340a280b0824f57ac45f91c0823f4ae4af5927881af0974453932501ae047c256908a81af3ffc309825d114e4c94125842d1f9e035c45295e90de647a208fd1af117e49aa06cc7290e42587c23d82b9026213640c340d79efe403c7fd84ad2b3e1bcc7c440d18062010c23d80930b5a178c41985051c3e34a43f196150f561ea406c80d105725cac58a812681a32f4402185051066024c2f185ad0bba00c406b930d1c3e34a454887e30f5227a4b0a80d90f56013cbe588951686034418940d78126010c01885e31066141470f8d292c2a035c06cd657019e0e0440740d7808620cc3f187a90f5634a40188e1f00c6035c049847b0b5a178c282804f01b20ae206bc09318d200c402185ad0b0220cc28283bb2f963f2c70f87e3284e1eac3d480132cae10cc03a84cf01ad03660da972b162a0e0411340438062010c06c411995224d743f58aa70a11036623d8366808700c44ed80930bba16b42f188330a0a1f7439487212b0611ec21889232c3e08141b084cf001e2a4413682b902320294b95861531d60a5c11386bd171100c611180930bba16b441985050062) (q (ReplayFast.packedGroup 6 0x36c3b2407f8462411cbec405d834a20742d085d900b90016002807e81a3133c623407f81a2313c03f80d718aa034406a40d780c6075a06acc450f7a2b4c006845d189e3124414913b12ce253462685830462075c92786930b6a1fdc9608d3b0a8e312a068cc4d189200340018c550b1a034462284cf188e0246048970881a3000c62a800d0a3251446228693019f40540bf900e819b0a84bc140c192720292058c22b04520e92053c81b084e5a8c3eb846b1bbe1162051c003005d027e3af818a813b062c02340938002367a01dc4790015000670b8001036659e2000c00104da00ec11f812c80770444000d67929c203ac11f98332aee201c02c8001076a06dc01d82d31bae159c049403b80765092049ce7705a618fc5c44001aaee1fec23d8059100e60cc000823f013a0f6c07c800b1c3a024c013409d801e20ec04e83b9077609ac1a580a3047e03ac0538515013d029e02c86b9058e15ccaa940a3813a0eec1a5826b00160ee441d80d5013e016421186b9058e15cc75b409f8776002c1dc883b04460f7c6f58122813b20ec5dc811081330ce41b3800a812f064415f4095899e3192049c0030e5d0246a40899c811303e435f85d101b901fe2e8802e80c31214259404baabe25944d1939312c623bc2d087a307e6176477e941b27963b5c005403d848206cc76389d12ad2161c14d8a91061a2014403803d0c4a0b4c030885f171218c41088353057100f607a86311ba100de2e8802680630eac9bc4023a68a0e2cac740178e5e604c2db8017037e1dd4c33401b801e000c397833a80270fec3e98693138e0bea005c03d0006305400d803d0016300400780030e5e004c609401b807a002c01b8c008017002c006882b08fe008c20b803d00060a54b83400b921221ec23f8023001600f4001801b1706354414784cf1aad006e005803d120e2664006802300362d44b8480308037003400d847e8063133c5bd4023801600f4267803d0006008c58680891aad008e018847f046e008c04f8d47140e354a011c07f1826208401881c30016118c23f8237080e0384006976329365c1c34989091202241c43d893313324e5ca428e6b0a36008c02588510dc218a44359325089a1cf4363966a80ff00c401e800b0a9256d42c08091001a1d7c23f8237082e267c03f869327e9024623f8237013e179c6a34031980e00f40018031161a02266a8803d00060274005847f2d2e3434609839b074615240768d268063105c02783ed17fe00f4120800b00621d7c41c854901120e6c03f800c811306cca9b84ef113640dcabb86ff0182190470c86430ae501fe23f800b08c661f468687c7141a283c0438ad68063208423f80e1038608dc2038c13001a1a94018987d1a1a1f1cc3f8b252df224245068a0f15ae1934323807112660d044049484806311fc609803d046e105cb3b8b1d29a604e400e80ad1dea2c12005c03d00063054006847f00162d1c00dc4fb1809002e604800d00fe304c01e801b180611fc0018237082e2b346028be3140e268482a800b20cd006e23f803d0062006a043c0e10d4a20ac11b840712122404483887b126626649cb84bf2b2e01ac314868f0d1254fc32a879d12fa24849928741089901fe01e8003182a0034415847f00fe5c1c4828907135e2664601864f29ce1fdc604875f0e021daa03fcc0308fe5b1401e800308c9017602e8143283101e620697830f32259c4b186c7135e4bf201ec03d1811015e02b88e680bb51044b29393047204bc0a4941a80af1cfc205944112ca268c4b389af11c6222c4b18829074e4dbca37942b07fa4ccc374812500e2193424688bb1172220c4c888d702b61c6c18286c72b9100f65e38c0f007a01fc60080792606381201ec05700fe300403c805d181e018c01e844f09523814a0b83ed001612ea01ec05d17c601e4607800d00fe300411d93b512de242cc3e8f0f00ae018c82a800b8736226c14d893f100a1fec40383110b0a18c415c800b007a39e4c77853d1312186c066405780ae2d1a03fc2d500ba2f8a03ccc0f0b02165c2c1807900fe352203ccc0f0b2e015c5a88c0f18025b944b7890b047635246008063182609dcb34405d981e01742c085970b0607a403c807fa77a1eb46a640799a92017615d805d014901d69da8963273225ac4b786a71c02215c4148e8f2cb64eec4e68023038e0f2c1e6868319ee05640c68763076223ac83a405d80ae2d1c0068c0f217225a44cc8963273225bc353840d047e11fc11c80df1d1e596c3cc93bb139a02b40468023049e27bc566810f10f207740cf8bff30e621740fa8c150b62303202bc0571826018c60a805d181e003403f8075304e166cb2d822f276a25a49759821016a266441495d312c64e649dd8675011a093c3538967128a070c03c814d324901fe03a8c0f0b3608bc00693b512ca4e4c0e184a9097614cca0d407588fe0f1c607859b00ae017400686a7045e4ed44b4899925d6258c9cc8967128a20a4a8693bb01be6084b2d89cd2ba65cfc1278d25011a19d4011862b0c16230498d9313130a195434d8d0700ea01e40a389df030501e62cd94190a3a10b40ed4075845e073c9d8995480bb01d4607859b03860034042805d0b7e01e468780e71a221a4c896407980f2303c117800d0b364ed44b28927010e01fc16a8cc4810f0b5465d407f8172) (ReplayFast.packedGroup 6 0x2b9c0eb86a7329e540440e8995155a268c1988adf2d1a2b6a044c7130a4101fe2cd814d057d01a6484887b120a222c11b807f00d22682043c087006d01a60c88145029e041c081809b01a90156034943b00a901be2038239103e1c349fb859928e251cc055977d12c61d8c3e186c5124101761f9805c80af125c02b406d856e0acc3818d9e80cf08e411a83a4802702940338bf500262d140018bfb001a003c0eb802506622fa45f98beb17de1c3400e84cf17d9004e0338bf500062fec00985a717dd004e0338bf500da001400781d70916000c5fd800d17d6004c00597cb15962f94b518bee80db122c006806717ea000c5fd84fb17d5019e0528bef1596122c006882900ce2d142cd814d0cc60afa033c05917de019c0648bfa80cf2b2c2458239001a07fc2cc89671116019c0eb870d01561a4c5f5406795965e24be6800b21862f92029c005316a4e2c003988f22d101163498c8e806b3bec48488ff11320fe42d387a10cca60ec28b954080670094209402b801a27dc24481dd17d50096011800308c601b40338025001a09140eb802b000a00cc1d2856506f208cc3b8870d033900ce0118067004a118c036800d048a075c0158033000a000cb628ae7006a002404440358006047491e4033800a075c006824507365c0400183a506f208cc3b8870d033100ae006882308c6147c00182d513b6011cbe5839b00560de4235848b0e7e1a9c50e87c3205100ae006882300e62b9c5658acf081a5dac353873f132e25dc4d787c0804b075c2319451004601b404f806f20360094015847b20323edc01a80a5000a0f0c15d8045006600141d280032e02014a022c369104e00ac357823312da59a4453890525f2234c44589af1b76066c3b98fcd02e61cec1bf827f1f7d00d604f846300da5144012802b203201bc80d80670046000c1da80450f9604cc16a8ae7006a08c41bc4035813e00d42418823001900d601a8373122a344a012c023073600944ed8004804b008c0018417001231e4012856501130a6427d831a80df118ca288023000601bc1cd89db008a00140048c7907f20a62037c707013e019c18f846328a201b4015847b06ba0d4480c8fb7008a3e9c7e68613005a049413288ad11fa4034b3690130f9e074c20198292679019e23194510046000c036800b00ce075c04f806f008a0d0c1a2832d1f6e3e9c9918fcc80df1cbc80d406780de002c0118003001a09140eb8089000a02641d28ae7046e1c3c033409980e62a4c1bc408983ae0034231851f00de002c011800305aa0264039848b01120de204cc1d7001a000c5738acb01131c3c92b406f80460e6c4ed930280cf030c2b0403997c20b545fd4027801a124c5ed8be117aa1c34bbe402388c600ba004c04f004e00140b3800b004601b41cd8009019200944e0856503760224122809d00720294bb994bb127100e6a28806d067e40340398eba8013009c011839b1382154c2a897db00123b52013d75d004700140b3800b227a270404c815f02c2008c0f080c703ce18c427381eb044d008e01c800502ce002c04c8161227a2704011839b004e4b8c96e95b927be029423d893905720e5c16487fd100a56ac2bd806f01b9009e00281670016026489e89c1014a05840af94251f1a139c14e8026807300140b3800b01322704011854f007217740b080a504823304240828108de172a01cd13d000a059c00580230a9e0904240809902c2057c4e081e1018e3064318803909ce019a04cc39b000a059c005913d04ee030405f82670132187472e40c1800a059c005913d0736587c47440bf814a27041cd9929017e32fc1408585101a04544918098817f44f40028167001607dc2c089c1014a161c2b282771b323c3c0eb940531f1009e15c82690871008e1cd8277227a00944e0856526ba035c2a184811b3202fcbc189690182009c01140c1a5d627041cd935d06124a2489e8565004a001406280c10c620c0ccae40278a860adc991826903ee111435d802681af4d7418492891dc65fd422a863108f624e2068c40b0e922492051c46925b102260be81810c6263ba030c5dd200900de3529300800b00140278037189e000c62a80610112028c62680d701ee0292051cc45189200dc627800318aa028c002800d0e1a007406840d78ebe002c1e293030e1e416491d4089806e313c0018c55009e028c006845d169a31140f88b6f185a3b1c62687a102a6034201bc03700c3007c622403795a600140308c55006e003422e944112d226644b2892712ce25340518c4501ae1a4cc39936b17ce312c07c86bf08a20224266406180c2033c5a640d78876311401b800d08ba51044b4899912ca249c62a869330e62f9c96c8089890a12c2030cc45001a1174a20896925d601841478c4680c3003422e944112ca54345f381c30b26249c0308088819f032402740a3819e028c62a40cf81ae033c002875f01de01b428c9451201a177480987cf008d035e002875f01de01b428c94512031033e627800d000a1d7c077845d30be5df2002c005005e11745698231001a311400f8005189e035c62a869328ae02ac306924f0d461a844f889f308c654fc3858c48800b003406b8c5508ba00146168c4503e22d3400f81d71072033c2a4915d099e31346238f1b13665c22067c00d01ae31546228693003e1464a2880ce81ab)))) (q (q (ReplayFast.packedGroup 6 0x51dc48488991202029420380432712014403580ff005260eca0d8c6d1d8e30c2028c005001208cc01a803b001a51dc484887b020e080c2f78c68808700140048233003200ec00196748077003400f85e6803302940118009000a08cc001800d052a5d247ba829b003200ec1fc8b5116921a4c1d181752df25c14b1787f7120a2d4c47194a302d100ee0118003052a5d247ba80a50536006401a8017000a00240068b6118ea45a405c8d0d06be320c0398094806f007c3e940358926000c1bc8009000a08cc0068427014a00d4a3b8903134600dc22c89b1091100de1bc8ec709120394abd82f0806b000c0028017006a0294249837907ee010c2ba4035814a0024002800306f2117c1198493084e17bc01a81a5006d008e05280230926000c1bc8009000a075c1d7801704660034b828903134600ec24480e5003e544497d8459008700f4005403b800a0de422f96af084d00de1788ec708b1008e052803b002e010c01185af0b020034004800503ae015402796cd1206268c00182bb00b601446348c6d006e038c01e946480b70024002800d2d9a241c4cc8903134624144d783af002e20ac349951100ee1b3c00587f7007a57c461a404380b6003400b8009000a075c01d8055009e000cad587fb099e029415d889b006e31d4b4b8c82806f001400696cd120e266448189a3121224cc43d89012d8a0ebc1198037003e5a5c3499511186500de477800d000a20ac4fc89f718ce641c61880e10d4a51a49cb80372b2e526c4ad808f0ce6193402187392926537a02dc47300ab00ec02781d7001a002400296c50006319400b96cd120e2664119882b027e315cae9801f0026267cae6803d036100ee006800903ae0014b6280030076094462b403b8012000c002801703ae003401d8c752d2e014e2678c8280770024002801703ae00ec00684fb04dd0146267801680770034b628b51169e5a5c2678b528047075c0048005001a5b3448489332d8a005c0018c65315e150c26780a11906647c9d54019860e592c10a83de802f00140018017001600640118c7517a25634a53938b16a200ecc8380bd282d00ee00485870055008e00c8017001600240028233001a20ac001801f276a258c9cc80230746505c027803b2e9215dc01f84f5014a16ec15d805100a62d845a48693249e02ac18386a10602481a029c0b9012e36b2028c01f001a47443498b61191e02e403f403f85220a6c9dd80128077002400282330032070c00f800300460ebca0b8017001a00ec03a801300160e6c1d181d7007e014c3a8858501960144162829d30b61824c7740518ea216140658064807f007c006830f0366161c14d889b13a230ac0db879b0ff61a4c2ce94430c8a1c1c2e3403b8012001400182330032008c00f801700160abc249858f0b0e0292011c00d003e4ed44b7890b2e0a001200cc017001600240028233000600340748c6f194e0efc5ed801f09f602944cf8b5b2fae06cc2c3829b07be62d461282f52df261f40ba87f72b95005e00480050466000c006831f0752563400f801701d2329c6af899e802f27ec00240038012000c01f800b002e001406783a90032020c5a84019800a0ea4006882b003e00640ef807b01720efa00bc0630006008c00b8317007e002c00481d717a22f6c5a1801f26f5005e0288009007e018c01d81d7000603cc011883509d2034cbbc80550e0e0f04b1c805b21a206140ab80170652020200bd52f0076015415c82d50846005c727405b807e034c04280030a9e2d5c2488c6b017240b2028c003004620d403740238192008a015c02b18dd008e03181d70006008c59e8009179e02a402c800d17a22f6c2498bd9227e258c495956701462f4a01fc003007e20d403180f300a2617423d80c91af9014601f806303ae000c079800909d2003402d8067227e1a2c4b1896512d225bc4aa939325d60b5400996890056007c028845f08d6377c22c81a5013233542134099801a1a4400f8063000603cc41a84e90f7a02ec0bc948f05e2566c21387070a7d014600f800d0d4e10349cc80cd01be60843cc89cd049e02340289863016e41d44f2806b11762ae4087885503522d2a015c9f90055019e004803f00b6000c41a8b5b00ce01beb0f977880cf000c1df8c6f017200fc00484e9001a0b5400980df020a21cc9cc809b2775016e0018bdb062e2d0c001806301e6124c03f8bd4807f033c00280030012003403181d72c3219fc1d7801f00b60a1403383bf14022d6cb66806b00e202e45929711120a242410180df01b61d6447188990cf200fc6124067a80a001202dc00300c65864004867f019e0f0c00f800500c6075c1d78003014a501402d97110f5e0c1c4e5403185aa004a004c00901320b5456440098012027c0174009801202fc002806308ca3aec04f8ae1001a2b9ca538aad061e2b240d995370a5a019c56b811d003e629c055839b014a1c1c73c889a801302fc0eb8ac9000a027c57083a5001a2b6c018937900de002c1cd800913822b9c556875907d62b4205fc005013e51cc570409f9592027c16a8098813f2b240018005017e3aec2328ae7001a0e9456b84fb013d02fe1d2823715ce003408e8ad7003e267a04fcaad013b00f4052409980b2026400983a501be003457086a9019a02b404dc29100c9026656b83a5001e000c009800d023a) (q (ReplayFast.packedGroup 6 0x273442b808d00e2043a00dc00d06f228245058be10032310463a8031033e51044b4899912c64e644148e8f2776574c0568291079e188415c8dfd0099006655c8030802b000c00f8c748023000c008800f06f20034653800518ea543401c40118386002400784e9000e118c0028003001a00441df85df0926012c22c82d50026103435388571c020054006868f0d12557c4b184dd09ae20741fd87c3001624846ef862708d61a2c3a1953e802b0034004800f0022124c0028427029a000c0e185df09d20efc40e940712ca4e4ca0d845905aa004c353896327321b4c5d3820305820bc2008c1c3001e001c231800500060024006801517b60b3c8a589e713d60174008800d2882259c4a28bcb0032075c00d800b029602240b5401b90760eec1118d2f17aa2f5c62e8f088033003490280570016377c5e44015801a20740e18009001e13a4003800500060054500801700261a9c06f80190036007464d87a1004630ec01497131bbe30940ba8da308f60792014c00d09d228043d0802301be1a9c20689ff103a118ca4880af016a00b40148893132626f40ec86d12ba64f2c9a3818f0c4e1a243b086e32a7d00a606f86a7081a4e644aa88592776158c0b8867b0305008e06f86a7081a20741f98023020e21cc43a939911de256c42c89a3058605cc014401d81be2804274800d003a30eca8483f3004600b638b814d1911008e1f980df0d4e103440e806b0046233c47a89c719ee0b0c014d3470525008e44c82090312506a00ec0df001a1a9c0e184e909ea0a4401f81d5119e05d444c8c251912377cb8986d28037037c00789ff1402070c00484e9001a069c0d081a3034a326c61d97c909ea00fc467939910f6264c08281072ba602d40e281c900d6211410c88a702c65d1408040198386291200bc2d500090056231800d009600c4008d55f12d2266497589632732168440e86a703de596cc1080df2776574c161860b0c56349446088b5262641d432a83a70e7e01e2007c005000e000c004800d0036004400b8015001e2d54647833118d2321c00e9016801f0024002801b2f96004400b8003000e0054011800f00321604014400f93b60e6c006800f03ae208c22f846b06621cfc17895f1135a5e52014c00f03ae276c23d97cb063e00344118231236a0d741a88223099e0434239918b224e4b140168263028a229c46984b91aca270c4e2959d1332565c60f402580260af402c402388f65f2c006800f03ae208c1bc8c2b16c208c4198959d004a31d200ac47b2f96003400781d71046008c386837918562d8411883312b3a0054012cca1125e559c0294023af96003400781d710462d546478c210662102c39f8c870f4219b43529016802f004400d80050032003c0038003001200340588017004a109c64784cf00460052012c47b2f96003400781d710461c34615959d132e565c029401783865f2c4ed839b001a003c0eb88230052005c3eb970d029a00bc60b85430b7a65248934017801e075c05397cb001a133c00b8023832a31da008c00500365f2c006800f03ae000c00480250022008c014402f801a208cb86814d2c72308a014c00d104630acb868c8e8023009400289db003611ecbe5831f0736003400781d71046000c004802900220de46158b610462102c0ba873f06625674a4492fd194221dc4658145135626dc01c88df0d061a9c06f93bb26de0d340d681cb02090046002801b001a1a4c23d800f16a20cc40084029801a22f46474025803600140078003001200340128029191e1a4c00a402993b611ecbe5839b001a003c0eb88230e1a0de46158b61046205d439f83312b3a00546508877119624bc01c8f210d4e037c12193bb1906041413a8291015a0102012c005003611ecbe5800d001e075c4118003001202c4012870d029a0de4615959d040e022c4658887111e1b1446f810b00724dbc3cd93bb05ea0f4414883e118810096be5800d001e075c64780238d26005a00dc00513b60e6c00c800d001e075c41182471082001c001800900364164a6383c10662008c16a8375004a039411880292c720124a1d85e51d621014b788c6a8053002c0018009001a43540a88044804b001400d800f0006531c00c90590b0246d2011c007000a006c0078003298e4164078847325910066003800508e6397a00bcc692d463072003c005005e000c004800d001e001c118802518ca2f3c16a8013091e315a003c00f00650016004800d000a08cc00b8023006a00640e18037000e00eca3b8029001a315c63489f713f201a2014c90713321d7c006846313ee27e4267808718cd001e01b8019002e008c41c8005000600341f680070a9245742678029320e30e40488c328053005c00c804f000a00dc1fb809d0015001e002803707ee002c1f680170032001c5e7809d185d001e0028035001a20ac00480290006008c0028037009e00d40048073001a51441fb800b002e00641cd8043003e1a4c80a85dd014a03b401e800680870e6c02f8022806f008c00b8019048200d4002800300122f846478c75003e00dc1cd83a922d20dec00580ed022632642398ca1023213c4a288c6500e6018201bc00d105634346418095005301cc0d74019806a002400282330006003400c9477121200a45b0803718e900a60028009046600d400c803b17a22d444fc89f7001a) (ReplayFast.packedGroup 4 0x5354056943b1b3d00661df800d2592008400bc02518dd00060078bdb002a00042cc8bd48003124c0088009000a001c00780151686000c000801700325e240b640199792075c345871e802f00240028007002a00445a1800117965f340eb8017076a002c1f893e8802f00440048005000e003c274801516865f340eb800117961e8c11f800d288225944d18003177201643fe87ff002e0614944935d17aa05b401395b905560b2c2f9870d02763594b75958f0d8a2f4c21d91f6802f003c2a7801500120014003800f09d200445a1800117961e8c204800d2882258c4958967135e25344b5881d00060064be6801703ae2f5c9b5873d298a10ec4908cf700161a9400983b517a609b42ed847b0ca25ce407887070155006600a8009000a001c0088b4300022f2c3d1800d2882259c471894d12d620742318bc900360e6ca15814100322f5c3a380d1032e568a00dd80f04da42241394019979200445a18005001200640eb868b07810066bc48213001611ec75b4001847e0034a208963125606cc000809303ea0504a1d807d04da0e6c49d8bd7002e50ac5e44017801a3b8cb94843b1cd62f4a00ac00317c200240018005001e329c0088b61002a006c1bc800d2882258c9cc896f1412282c27480191882102400b80130d4e037c747965b2776))) (q (ReplayFast.packedGroup 2 0x42400d806d002d006e00680130d4e3094005875f13fe280440e8463187654244ee83f105ee55340238c930a8e084c8f0919b0d121a3c13c953e803300040028011001e2d6c00a8003001232240eb80192a120b54386800d00261a9c40e80bd01d202ca00cc1d70e1a13a407482d500260efc006881d0032) (q (ReplayFast.packedGroup 1 0x1a9c927802a800700040068015103a0044004800f09d2001c0028003077e2d6c11f80192f1220ec16a980f04465f3400580130736309420686a702ea) (ReplayFast.packedGroup 0 0x300020054004800f09d2001400682d50026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37388 : (runProg 6 (evenMask 217) (s37388,get4 s37388 0) p37388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h44 h76 h84 h88 h94 h98 h102 h104 h106 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37388 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3251 127),Z6862,(R u1 Z4 1)⟩,⟨(R u15 Z731 15),(R (R Z4239 u20 20) u84 84),(R (R Z7625 u44 44) u118 118),(R u15 Z731 15)⟩,⟨(R Z1525 u22 22),(R (R Z5224 u20 20) u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2530 113),Z6026,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3417,Z7008,(R (R Z191 u76 76) u84 84)⟩,⟨Z960,Z4818,(R (R Z7789 u44 44) u118 118),Z960⟩,⟨(R u104 Z1862 104),(R (R Z5290 u20 20) u84 84),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2743 113),Z6204,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z364,Z3614,(R Z7127 u94 94),Z364⟩,⟨Z1257,(R Z4971 u76 76),Z1257,Z1257⟩,⟨Z2107,(R (R Z5401 u22 22) u106 106),Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R (R Z6515 u44 44) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3799,Z7279,(R u79 Z555 79)⟩,⟨Z1370,Z5112,Z1370,Z1370⟩,⟨Z2348,Z5701,Z2348,Z2348⟩,⟨Z3109,Z6719,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3268 63),Z6888,Z35⟩,⟨(R u79 Z753 79),(R (R (R Z4734 u20 20) u76 76) u84 84),Z7663,(R u79 Z753 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6079,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3464,Z7033,(R u65 Z227 65)⟩,⟨Z1057,(R Z4868 u102 102),(R Z7811 u44 44),Z1057⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z5306 u20 20) u84 84),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u63 Z2808 63),Z6248,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3666,(R Z7161 u118 118),(R u1 Z408 1)⟩,⟨Z1289,(R (R Z5005 u76 76) u106 106),Z1289,Z1289⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z5512 u102 102),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z2998,(R Z6596 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z619 15),Z3842,(R Z7344 u94 94),(R u15 Z619 15)⟩,⟨Z1398,Z5156,Z1398,Z1398⟩,⟨Z2364,(R Z5756 u102 102),Z2364,Z2364⟩,⟨(R u63 Z3127 63),Z6742,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u127 Z3300 127),(R Z6912 u44 44),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u79 Z788 79),(R Z4761 u106 106),(R (R Z7700 u44 44) u94 94),(R u79 Z788 79)⟩,⟨Z1774,(R (R Z5257 u20 20) u84 84),Z1774,Z1774⟩,⟨(R u113 Z2636 113),Z6124,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3519,(R Z7063 u44 44),(R Z272 u22 22)⟩,⟨(R Z1153 u24 24),(R Z4916 u76 76),(R (R Z7844 u44 44) u118 118),(R Z1153 u24 24)⟩,⟨(R u104 Z2004 104),(R Z5335 u22 22),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2855,Z6292,Z2855,Z2855⟩⟩,⟨⟨Z459,Z3706,Z7215,Z459⟩,⟨Z1305,(R Z5055 u76 76),Z1305,Z1305⟩,⟨Z2241,Z5543,Z2241,Z2241⟩,⟨(R u63 Z3030 63),(R Z6654 u44 44),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z669,Z3875,(R Z7395 u118 118),Z669⟩,⟨(R (R Z1444 u76 76) u84 84),Z5189,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5814 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3184,Z6781,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3351,Z6976,(R u65 Z128 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4782 u20 20) u84 84),(R (R Z7728 u94 94) u118 118),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1817 u97 97),(R (R Z5274 u20 20) u84 84),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2687,Z6159,Z2687,Z2687⟩⟩,⟨⟨(R u15 Z309 15),Z3574,(R Z7107 u94 94),(R u15 Z309 15)⟩,⟨(R u88 Z1222 88),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u104 Z2076 104),(R Z5371 u22 22),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2912,(R Z6452 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z502,Z3756,(R (R Z7243 u44 44) u94 94),Z502⟩,⟨(R Z1335 u94 94),(R (R Z5072 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2318,Z5576,Z2318,Z2318⟩,⟨Z3073,(R (R Z6683 u44 44) u118 118),Z3073,Z3073⟩⟩,⟨⟨Z702,(R Z4089 u76 76),(R (R Z7586 u94 94) u118 118),Z702⟩,⟨(R Z1495 u94 94),(R (R (R Z5207 u20 20) u22 22) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u104 Z2494 104),Z5968,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R Z3224 u118 118),(R Z6831 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3255 127),Z6873,(R u1 Z12 1)⟩,⟨(R u15 Z741 15),(R (R Z4249 u20 20) u84 84),Z7629,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6032,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z195 1),Z3433,Z7015,(R u1 Z195 1)⟩,⟨(R Z965 u84 84),Z4837,Z7793,(R Z965 u84 84)⟩,⟨Z1874,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1874,Z1874⟩,⟨Z2755,(R Z6216 u44 44),Z2755,Z2755⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3618,Z7141,(R (R Z379 u24 24) u40 40)⟩,⟨Z1264,(R Z4976 u76 76),Z1264,Z1264⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z5416 u22 22),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z2966,(R (R Z6528 u94 94) u118 118),Z2966,Z2966⟩⟩,⟨⟨Z567,Z3813,(R Z7284 u44 44),Z567⟩,⟨Z1377,Z5127,Z1377,Z1377⟩,⟨Z2352,(R Z5723 u102 102),Z2352,Z2352⟩,⟨Z3113,Z6725,Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3272 63),Z6893,(R u1 Z40 1)⟩,⟨(R u15 Z759 15),(R Z4741 u76 76),Z7674,(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5245 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6088,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3489,Z7040,(R u65 Z238 65)⟩,⟨Z1070,(R Z4885 u106 106),Z7816,Z1070⟩,⟨Z1932,(R (R Z5310 u20 20) u84 84),Z1932,Z1932⟩,⟨(R u63 Z2820 63),Z6260,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3675,(R Z7166 u44 44),(R u1 Z424 1)⟩,⟨Z1293,(R (R Z5014 u76 76) u106 106),Z1293,Z1293⟩,⟨(R Z2214 u44 44),Z5522,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3009,Z6607,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z630 15),Z3854,Z7366,(R u15 Z630 15)⟩,⟨Z1406,(R Z5160 u102 102),Z1406,Z1406⟩,⟨Z2368,(R Z5761 u106 106),Z2368,Z2368⟩,⟨(R u127 Z3151 127),(R Z6746 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,Z6916,(R u1 Z91 1)⟩,⟨(R Z810 u76 76),(R (R Z4769 u20 20) u84 84),(R Z7706 u94 94),(R Z810 u76 76)⟩,⟨Z1787,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1787,Z1787⟩,⟨Z2653,Z6136,Z2653,Z2653⟩⟩,⟨⟨Z287,Z3536,(R Z7077 u44 44),Z287⟩,⟨(R u88 Z1159 88),(R (R (R (R Z4921 u20 20) u22 22) u76 76) u84 84),(R (R Z7848 u44 44) u118 118),(R u88 Z1159 88)⟩,⟨(R u104 Z2010 104),(R Z5346 u22 22),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2880 u40 40),(R Z6344 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z470,Z3716,Z7221,Z470⟩,⟨Z1311,(R (R Z5060 u20 20) u84 84),Z1311,Z1311⟩,⟨Z2285,(R (R Z5552 u102 102) u106 106),Z2285,Z2285⟩,⟨(R u63 Z3037 63),Z6663,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z679,Z3879,(R Z7429 u44 44),Z679⟩,⟨Z1452,(R (R (R Z5195 u20 20) u22 22) u84 84),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5852 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3194,(R Z6813 u44 44),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z6981,Z141⟩,⟨Z908,(R Z4789 u22 22),(R (R Z7732 u94 94) u118 118),Z908⟩,⟨(R u104 (R u98 Z1845 98) 104),(R (R (R (R Z5278 u20 20) u84 84) u102 102) u106 106),(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R Z2696 u84 84),(R Z6163 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z328 79),Z3579,(R Z7113 u44 44),(R u79 Z328 79)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z4938 u22 22) u76 76),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5379 u22 22),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6473 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3761,(R Z7247 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1341,(R (R Z5081 u22 22) u106 106),Z1341,Z1341⟩,⟨Z2328,(R Z5591 u106 106),Z2328,Z2328⟩,⟨Z3089,Z6691,Z3089,Z3089⟩⟩,⟨⟨Z710,(R (R (R Z4190 u20 20) u22 22) u84 84),(R Z7600 u44 44),Z710⟩,⟨Z1501,(R (R Z5212 u20 20) u84 84),Z1501,Z1501⟩,⟨Z2503,Z5995,Z2503,Z2503⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6836 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3259 127),(R Z6877 u44 44),(R u65 Z20 65)⟩,⟨(R u79 Z745 79),Z4419,(R Z7639 u94 94),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5232 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6040,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3439,(R Z7025 u118 118),(R u1 Z206 1)⟩,⟨Z1023,Z4857,(R Z7803 u44 44),Z1023⟩,⟨Z1893,(R (R Z5298 u20 20) u84 84),Z1893,Z1893⟩,⟨Z2765,(R Z6227 u118 118),Z2765,Z2765⟩⟩,⟨⟨(R u88 Z391 88),Z3644,Z7146,(R u88 Z391 88)⟩,⟨Z1273,(R (R Z4982 u76 76) u102 102),Z1273,Z1273⟩,⟨(R Z2135 u97 97),Z5430,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2981,Z6579,Z2981,Z2981⟩⟩,⟨⟨Z579,Z3823,(R Z7288 u118 118),Z579⟩,⟨Z1388,Z5137,Z1388,Z1388⟩,⟨Z2356,(R Z5733 u106 106),Z2356,Z2356⟩,⟨Z3119,(R Z6729 u118 118),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3292 127),Z6898,(R u65 Z63 65)⟩,⟨(R u15 Z763 15),(R Z4747 u76 76),(R Z7679 u44 44),(R u15 Z763 15)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R (R (R Z5249 u20 20) u84 84) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106)⟩,⟨(R u113 Z2621 113),Z6098,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z251,Z3496,Z7045,Z251⟩,⟨Z1075,(R Z4906 u76 76),(R (R Z7835 u44 44) u118 118),Z1075⟩,⟨(R (R Z1945 u34 34) u40 40),(R Z5317 u22 22),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R u127 Z2837 127),Z6272,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3684,Z7171,(R u65 Z440 65)⟩,⟨Z1297,(R (R Z5025 u76 76) u102 102),Z1297,Z1297⟩,⟨Z2223,Z5532,Z2223,Z2223⟩,⟨(R Z3015 u106 106),(R Z6612 u44 44),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z646 79),Z3861,(R Z7372 u44 44),(R u79 Z646 79)⟩,⟨(R Z1418 u20 20),(R Z5174 u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2384,(R (R Z5797 u102 102) u106 106),Z2384,Z2384⟩,⟨(R u127 Z3162 127),(R Z6753 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3323,Z6929,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4773 u20 20) u84 84),(R (R Z7718 u44 44) u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1796,(R (R Z5265 u20 20) u84 84),Z1796,Z1796⟩,⟨(R Z2669 u20 20),Z6147,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z296 u102 102),Z3543,(R Z7096 u94 94),(R Z296 u102 102)⟩,⟨Z1168,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1168,Z1168⟩,⟨(R u104 Z2062 104),(R (R Z5354 u22 22) u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6430 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z475,Z3722,(R Z7225 u118 118),Z475⟩,⟨Z1318,(R (R (R Z5064 u20 20) u84 84) u102 102),Z1318,Z1318⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5558 u102 102),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3051 127),(R Z6674 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z689,Z3883,(R Z7484 u118 118),Z689⟩,⟨Z1465,(R (R (R (R Z5199 u20 20) u22 22) u84 84) u102 102),Z1465,Z1465⟩,⟨Z2454,Z5871,Z2454,Z2454⟩,⟨Z3198,Z6817,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z152,Z3380,(R (R Z6990 u94 94) u118 118),Z152⟩,⟨(R Z914 u84 84),(R Z4798 u22 22),Z7775,(R Z914 u84 84)⟩,⟨(R u104 Z1850 104),(R (R (R Z5282 u20 20) u84 84) u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2705 49),Z6172,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3591,Z7117,(R u79 Z340 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4948 u22 22) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2084,(R (R Z5384 u22 22) u102 102),Z2084,Z2084⟩,⟨(R u49 Z2930 49),Z6480,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3765,Z7264,(R u15 Z513 15)⟩,⟨Z1351,Z5102,Z1351,Z1351⟩,⟨Z2339,Z5653,Z2339,Z2339⟩,⟨(R Z3095 u44 44),Z6705,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z719,(R (R Z4209 u20 20) u84 84),(R Z7607 u44 44),Z719⟩,⟨Z1507,(R (R Z5216 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u49 Z2515 49),(R Z6011 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),(R Z6851 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3264,(R Z6881 u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z749 79),(R Z4553 u102 102),Z7656,(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),(R (R Z5236 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z6060 u94 94),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3456,(R (R Z7029 u44 44) u118 118),(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),(R Z4861 u106 106),Z7807,(R Z1048 u22 22)⟩,⟨Z1911,(R (R Z5302 u20 20) u84 84),Z1911,Z1911⟩,⟨(R Z2777 u22 22),Z6234,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u88 Z396 88),Z3652,(R Z7150 u118 118),(R u88 Z396 88)⟩,⟨Z1285,(R (R Z4995 u76 76) u106 106),Z1285,Z1285⟩,⟨Z2155,Z5462,Z2155,Z2155⟩,⟨Z2989,Z6587,Z2989,Z2989⟩⟩,⟨⟨(R Z589 u44 44),Z3829,(R Z7292 u118 118),(R Z589 u44 44)⟩,⟨Z1393,Z5143,Z1393,Z1393⟩,⟨Z2360,Z5749,Z2360,Z2360⟩,⟨Z3123,Z6736,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3296 127),Z6904,(R u65 Z67 65)⟩,⟨(R u15 Z767 15),Z4754,(R Z7683 u118 118),(R u15 Z767 15)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R Z5253 u20 20) u84 84),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106)⟩,⟨(R u113 Z2632 113),Z6104,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z262,Z3503,Z7050,Z262⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4912 u76 76) u102 102),(R Z7840 u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1993,(R Z5329 u22 22),Z1993,Z1993⟩,⟨(R u127 Z2847 127),Z6282,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3699,(R Z7183 u44 44),(R u65 Z449 65)⟩,⟨Z1301,(R Z5034 u76 76),Z1301,Z1301⟩,⟨Z2236,Z5538,Z2236,Z2236⟩,⟨(R u63 Z3019 63),Z6625,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z657 79),Z3866,(R Z7386 u118 118),(R u79 Z657 79)⟩,⟨Z1427,Z5178,Z1427,Z1427⟩,⟨(R Z2397 u106 106),(R Z5802 u102 102),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3166 127),(R Z6762 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,(R Z6966 u44 44),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4778 u20 20) u84 84),(R (R Z7724 u44 44) u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1812 u97 97),(R (R Z5269 u20 20) u84 84),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2673 u20 20),(R Z6152 u44 44),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z300,Z3560,Z7103,Z300⟩,⟨(R u88 Z1212 88),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u104 Z2066 104),(R Z5363 u22 22),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6446,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z483,Z3739,(R Z7233 u44 44),Z483⟩,⟨Z1328,(R (R Z5068 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2312,(R Z5567 u106 106),Z2312,Z2312⟩,⟨(R u127 Z3062 127),(R Z6678 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,(R (R Z3983 u20 20) u84 84),Z7577,Z694⟩,⟨Z1491,(R (R (R Z5203 u20 20) u22 22) u84 84),Z1491,Z1491⟩,⟨(R Z2478 u40 40),Z5959,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3202,(R Z6824 u44 44),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3395,(R Z7004 u44 44),(R Z165 u20 20)⟩,⟨Z935,Z4814,(R Z7785 u118 118),Z935⟩,⟨(R u98 Z1858 98),(R (R Z5286 u20 20) u84 84),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2717 49),(R Z6192 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3598,(R (R Z7123 u44 44) u94 94),(R u79 Z346 79)⟩,⟨Z1239,(R Z4966 u76 76),Z1239,Z1239⟩,⟨Z2096,(R (R Z5390 u22 22) u106 106),Z2096,Z2096⟩,⟨(R u113 Z2946 113),Z6492,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3773,Z7269,(R u15 Z524 15)⟩,⟨Z1363,(R Z5106 u102 102),Z1363,Z1363⟩,⟨Z2343,(R (R Z5673 u102 102) u106 106),Z2343,Z2343⟩,⟨Z3100,(R Z6712 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z4219 u20 20) u84 84) u102 102),Z7620,(R Z723 u94 94)⟩,⟨Z1516,(R (R Z5220 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6019,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z6857,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3252 127),(R Z6869 u44 44),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),(R (R Z4241 u20 20) u84 84),(R Z7626 u44 44),(R u15 Z732 15)⟩,⟨(R Z1526 u22 22),(R (R Z5225 u20 20) u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2531 113),Z6027,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3418,Z7010,(R (R Z192 u76 76) u84 84)⟩,⟨Z961,(R Z4819 u106 106),(R Z7790 u44 44),Z961⟩,⟨Z1864,(R (R Z5291 u20 20) u84 84),Z1864,Z1864⟩,⟨(R u113 Z2744 113),Z6211,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3615,Z7137,(R (R Z376 u24 24) u40 40)⟩,⟨Z1259,(R (R Z4972 u76 76) u106 106),Z1259,Z1259⟩,⟨Z2108,(R Z5411 u22 22),Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R (R Z6516 u44 44) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3800,(R Z7281 u118 118),(R u79 Z556 79)⟩,⟨Z1371,Z5114,Z1371,Z1371⟩,⟨Z2349,Z5704,Z2349,Z2349⟩,⟨Z3110,(R Z6720 u94 94),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3269 63),Z6889,(R u1 Z36 1)⟩,⟨(R u79 Z754 79),(R Z4737 u76 76),(R Z7665 u118 118),(R u79 Z754 79)⟩,⟨(R u88 Z1649 88),(R (R Z5241 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2594,(R Z6082 u44 44),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z232 65),Z3465,(R Z7034 u118 118),(R u65 Z232 65)⟩,⟨Z1058,(R Z4872 u102 102),Z7812,Z1058⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z5307 u20 20) u84 84),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u63 Z2811 63),(R Z6250 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3668,(R Z7163 u44 44),(R u1 Z411 1)⟩,⟨Z1290,(R Z5007 u76 76),Z1290,Z1290⟩,⟨Z2189,(R Z5514 u106 106),Z2189,Z2189⟩,⟨Z3002,Z6598,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z620 15),Z3847,(R (R Z7348 u44 44) u94 94),(R u15 Z620 15)⟩,⟨Z1400,(R Z5157 u102 102),Z1400,Z1400⟩,⟨Z2365,(R Z5757 u102 102),Z2365,Z2365⟩,⟨(R u63 Z3128 63),(R Z6743 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z88,Z3316,Z6913,Z88⟩,⟨(R u79 Z792 79),Z4764,(R Z7701 u94 94),(R u79 Z792 79)⟩,⟨Z1783,(R (R Z5258 u20 20) u84 84),Z1783,Z1783⟩,⟨Z2645,(R Z6128 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R Z273 u22 22),Z3521,(R Z7066 u118 118),(R Z273 u22 22)⟩,⟨(R Z1154 u24 24),(R Z4917 u76 76),(R Z7845 u44 44),(R Z1154 u24 24)⟩,⟨(R u104 Z2006 104),(R Z5336 u22 22),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2859,Z6316,Z2859,Z2859⟩⟩,⟨⟨Z460,Z3708,(R Z7216 u94 94),Z460⟩,⟨Z1306,(R (R (R Z5057 u20 20) u22 22) u84 84),Z1306,Z1306⟩,⟨Z2273,Z5548,Z2273,Z2273⟩,⟨(R u63 Z3031 63),(R Z6655 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z671,Z3876,Z7396,Z671⟩,⟨(R (R Z1445 u76 76) u84 84),Z5192,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5846 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3186,(R Z6788 u44 44),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3352,(R Z6977 u44 44),(R u65 Z129 65)⟩,⟨(R Z888 u20 20),(R (R Z4783 u20 20) u84 84),(R Z7729 u94 94),(R Z888 u20 20)⟩,⟨Z1818,(R (R Z5275 u20 20) u84 84),Z1818,Z1818⟩,⟨Z2690,Z6160,Z2690,Z2690⟩⟩,⟨⟨(R u15 Z314 15),Z3575,Z7109,(R u15 Z314 15)⟩,⟨(R u88 Z1223 88),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5372 u22 22),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u49 Z2914 49),Z6460,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3758,(R Z7244 u94 94),(R Z506 u76 76)⟩,⟨(R Z1336 u94 94),(R Z5074 u22 22),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2319,Z5580,Z2319,Z2319⟩,⟨Z3080,(R (R Z6684 u44 44) u118 118),Z3080,Z3080⟩⟩,⟨⟨Z704,(R Z4091 u76 76),(R Z7587 u94 94),Z704⟩,⟨(R Z1496 u94 94),(R (R Z5208 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u104 Z2495 104),Z5982,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6833 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3256 127),(R Z6874 u44 44),(R u1 Z16 1)⟩,⟨(R u79 Z742 79),(R (R Z4251 u20 20) u84 84),Z7631,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5229 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6035,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3434,(R Z7022 u44 44),(R u1 Z199 1)⟩,⟨(R Z966 u84 84),Z4839,(R Z7794 u118 118),(R Z966 u84 84)⟩,⟨Z1875,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1875,Z1875⟩,⟨Z2756,Z6219,Z2756,Z2756⟩⟩,⟨⟨(R u88 Z382 88),Z3619,Z7142,(R u88 Z382 88)⟩,⟨Z1265,(R Z4977 u76 76),Z1265,Z1265⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z5417 u22 22),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z2971,(R Z6532 u94 94),Z2971,Z2971⟩⟩,⟨⟨Z568,Z3814,(R (R Z7285 u44 44) u118 118),Z568⟩,⟨Z1381,Z5128,Z1381,Z1381⟩,⟨Z2353,(R Z5724 u102 102),Z2353,Z2353⟩,⟨Z3116,(R Z6726 u44 44),Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3273 63),Z6895,(R u1 Z41 1)⟩,⟨(R u15 Z760 15),(R Z4743 u76 76),Z7675,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5246 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6091,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3491,Z7041,(R u65 Z239 65)⟩,⟨Z1071,Z4900,(R Z7817 u118 118),Z1071⟩,⟨Z1933,(R (R Z5311 u20 20) u84 84),Z1933,Z1933⟩,⟨(R u63 Z2824 63),Z6262,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3680,Z7167,(R u1 Z426 1)⟩,⟨Z1294,(R Z5016 u76 76),Z1294,Z1294⟩,⟨Z2217,(R Z5523 u102 102),Z2217,Z2217⟩,⟨(R Z3012 u106 106),Z6608,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z633 15),Z3858,(R Z7368 u118 118),(R u15 Z633 15)⟩,⟨Z1407,(R Z5164 u102 102),Z1407,Z1407⟩,⟨Z2369,(R Z5773 u106 106),Z2369,Z2369⟩,⟨(R u127 Z3152 127),Z6747,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3320,Z6923,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4770 u20 20) u84 84),(R (R Z7707 u44 44) u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1788,(R (R Z5262 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2655,Z6138,Z2655,Z2655⟩⟩,⟨⟨Z290,Z3539,(R Z7080 u118 118),Z290⟩,⟨(R u88 Z1161 88),(R (R (R Z4922 u20 20) u76 76) u84 84),(R Z7849 u118 118),(R u88 Z1161 88)⟩,⟨(R u104 Z2013 104),(R Z5348 u22 22),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2881 u24 24),Z6404,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z471,Z3718,(R Z7222 u44 44),Z471⟩,⟨Z1314,(R (R Z5061 u20 20) u84 84),Z1314,Z1314⟩,⟨(R Z2289 u106 106),(R Z5553 u102 102),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6667 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z682,Z3880,(R Z7477 u118 118),Z682⟩,⟨Z1455,(R (R (R Z5196 u20 20) u22 22) u84 84),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5865,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3195,Z6814,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z146,Z3372,(R Z6986 u94 94),Z146⟩,⟨(R Z911 u84 84),(R Z4791 u22 22),Z7770,(R Z911 u84 84)⟩,⟨(R u98 Z1846 98),(R (R (R Z5279 u20 20) u84 84) u102 102),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2698 u84 84),(R Z6164 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z331 79),Z3581,Z7114,(R u79 Z331 79)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z4941 u22 22) u76 76),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u104 Z2081 104),(R Z5380 u22 22),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u49 Z2926 49),(R Z6474 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z510 u106 106),Z3762,(R Z7260 u44 44),(R Z510 u106 106)⟩,⟨Z1343,(R Z5084 u22 22),Z1343,Z1343⟩,⟨Z2329,(R Z5599 u102 102),Z2329,Z2329⟩,⟨(R Z3092 u44 44),(R Z6696 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z712,(R (R (R Z4191 u20 20) u22 22) u84 84),Z7601,Z712⟩,⟨Z1503,(R (R (R Z5213 u20 20) u84 84) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2509 49),Z5996,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z6837 u94 94) u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3260 127),Z6878,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),Z4511,(R Z7642 u94 94),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5233 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),Z6044,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3451,Z7026,(R u1 Z207 1)⟩,⟨Z1038,Z4858,Z7804,Z1038⟩,⟨Z1894,(R (R Z5299 u20 20) u84 84),Z1894,Z1894⟩,⟨Z2767,(R Z6228 u118 118),Z2767,Z2767⟩⟩,⟨⟨(R u104 Z392 104),Z3647,(R Z7147 u44 44),(R u104 Z392 104)⟩,⟨Z1280,(R (R Z4984 u76 76) u106 106),Z1280,Z1280⟩,⟨Z2142,Z5442,Z2142,Z2142⟩,⟨Z2984,Z6580,Z2984,Z2984⟩⟩,⟨⟨Z586,Z3826,Z7289,Z586⟩,⟨Z1389,Z5138,Z1389,Z1389⟩,⟨Z2357,(R Z5734 u106 106),Z2357,Z2357⟩,⟨Z3120,Z6730,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3293 127),(R Z6899 u118 118),(R u65 Z64 65)⟩,⟨(R u15 Z764 15),(R Z4748 u76 76),(R (R Z7680 u44 44) u118 118),(R u15 Z764 15)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R Z5250 u20 20) u84 84),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106)⟩,⟨(R u113 Z2622 113),Z6099,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z256,Z3498,Z7047,Z256⟩,⟨(R u88 Z1103 88),(R Z4907 u76 76),(R Z7836 u44 44),(R u88 Z1103 88)⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z5319 u22 22),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R u127 Z2840 127),(R Z6274 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3686,(R Z7172 u118 118),(R u65 Z441 65)⟩,⟨Z1298,(R (R Z5027 u76 76) u102 102),Z1298,Z1298⟩,⟨Z2224,(R Z5533 u102 102),Z2224,Z2224⟩,⟨(R Z3016 u106 106),Z6615,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z647 79),Z3862,Z7374,(R u79 Z647 79)⟩,⟨(R Z1420 u20 20),(R Z5175 u106 106),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2390,(R (R Z5798 u102 102) u106 106),Z2390,Z2390⟩,⟨(R u127 Z3163 127),Z6756,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3324,Z6931,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4774 u20 20) u84 84),(R Z7720 u94 94),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1799,(R (R Z5266 u20 20) u84 84),Z1799,Z1799⟩,⟨(R Z2670 u20 20),Z6148,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R Z297 u102 102),Z3553,Z7098,(R Z297 u102 102)⟩,⟨Z1181,(R (R (R Z4926 u20 20) u76 76) u84 84),Z1181,Z1181⟩,⟨(R u104 Z2063 104),(R (R Z5356 u22 22) u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6432 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z478,Z3724,Z7226,Z478⟩,⟨Z1322,(R (R Z5065 u20 20) u84 84),Z1322,Z1322⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5559 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3056 127),(R Z6675 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z690,Z3885,Z7487,Z690⟩,⟨Z1470,(R (R (R Z5200 u20 20) u22 22) u84 84),Z1470,Z1470⟩,⟨(R (R Z2475 u40 40) u44 44),Z5891,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3199,(R Z6818 u94 94),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z159,Z3392,(R Z6991 u94 94),Z159⟩,⟨Z915,Z4799,(R Z7782 u44 44),Z915⟩,⟨(R u104 (R u98 Z1855 98) 104),(R (R (R Z5283 u20 20) u84 84) u102 102),(R u104 (R u98 Z1855 98) 104),(R u104 (R u98 Z1855 98) 104)⟩,⟨(R u49 Z2706 49),Z6175,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3593,(R Z7119 u94 94),(R u79 Z341 79)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z4951 u22 22) u76 76),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2086,(R (R Z5385 u22 22) u102 102),Z2086,Z2086⟩,⟨(R u49 Z2932 49),Z6482,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3767,Z7266,(R u15 Z517 15)⟩,⟨Z1355,Z5103,Z1355,Z1355⟩,⟨Z2340,(R Z5656 u106 106),Z2340,Z2340⟩,⟨(R Z3096 u44 44),Z6707,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4211 u20 20) u84 84),Z7609,(R Z720 u94 94)⟩,⟨Z1510,(R (R Z5217 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z6012 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z6852,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3265 63),Z6882,(R u65 Z28 65)⟩,⟨(R u79 Z750 79),(R Z4561 u106 106),Z7659,(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),(R (R Z5237 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2571 113),Z6067,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3458,(R Z7030 u44 44),(R u65 Z221 65)⟩,⟨Z1051,Z4863,(R Z7808 u44 44),Z1051⟩,⟨Z1912,(R (R Z5303 u20 20) u84 84),Z1912,Z1912⟩,⟨(R Z2778 u22 22),Z6242,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3654,Z7151,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1286,(R Z5002 u76 76),Z1286,Z1286⟩,⟨(R (R Z2157 u34 34) u44 44),Z5484,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨Z2990,Z6588,Z2990,Z2990⟩⟩,⟨⟨(R Z590 u44 44),Z3830,(R Z7321 u94 94),(R Z590 u44 44)⟩,⟨Z1394,Z5144,Z1394,Z1394⟩,⟨Z2361,Z5752,Z2361,Z2361⟩,⟨Z3124,(R Z6737 u94 94),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u127 Z3297 127),Z6905,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u15 Z768 15),Z4757,Z7684,(R u15 Z768 15)⟩,⟨Z1765,(R (R Z5254 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6106,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z265,Z3505,(R Z7051 u118 118),Z265⟩,⟨Z1129,(R Z4913 u76 76),Z7841,Z1129⟩,⟨(R Z1998 u40 40),(R (R Z5331 u22 22) u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2849 127),(R Z6286 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3701,Z7187,(R u65 Z450 65)⟩,⟨Z1302,(R (R Z5038 u76 76) u106 106),Z1302,Z1302⟩,⟨Z2237,Z5540,Z2237,Z2237⟩,⟨(R u63 Z3023 63),Z6626,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z658 79),Z3868,(R Z7389 u44 44),(R u79 Z658 79)⟩,⟨Z1433,Z5179,Z1433,Z1433⟩,⟨(R Z2398 u102 102),(R Z5807 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3175,Z6763,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,Z6970,(R u65 Z118 65)⟩,⟨Z864,(R (R Z4779 u20 20) u84 84),(R (R (R Z7725 u44 44) u94 94) u118 118),Z864⟩,⟨(R Z1813 u97 97),(R (R (R Z5270 u20 20) u84 84) u106 106),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2678,Z6155,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z302 15),Z3561,Z7104,(R u15 Z302 15)⟩,⟨(R u88 Z1216 88),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u104 Z2073 104),(R (R Z5366 u22 22) u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u88 Z2903 88),Z6447,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z484,Z3746,Z7237,Z484⟩,⟨Z1329,(R (R Z5069 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2313,(R Z5568 u106 106),Z2313,Z2313⟩,⟨(R u127 Z3063 127),(R Z6679 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,(R (R (R Z4053 u20 20) u76 76) u84 84),(R (R Z7583 u44 44) u94 94),Z695⟩,⟨Z1492,(R (R (R Z5204 u20 20) u22 22) u84 84),Z1492,Z1492⟩,⟨(R (R Z2479 u40 40) u44 44),Z5963,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3203,Z6825,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3397,Z7005,(R Z167 u20 20)⟩,⟨(R Z940 u20 20),Z4815,Z7786,(R Z940 u20 20)⟩,⟨(R u98 Z1859 98),(R (R Z5287 u20 20) u84 84),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2719 49),Z6199,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z349,Z3601,(R Z7124 u94 94),Z349⟩,⟨Z1247,(R Z4968 u76 76),Z1247,Z1247⟩,⟨Z2102,(R (R Z5398 u22 22) u106 106),Z2102,Z2102⟩,⟨(R u113 Z2947 113),(R Z6500 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3774,(R Z7270 u118 118),(R u15 Z531 15)⟩,⟨Z1364,Z5107,Z1364,Z1364⟩,⟨Z2344,(R Z5678 u102 102),Z2344,Z2344⟩,⟨Z3101,Z6713,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4229 u20 20) u84 84),(R Z7621 u118 118),(R u15 Z726 15)⟩,⟨Z1519,(R (R Z5221 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u113 Z2526 113),(R Z6023 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),(R Z6858 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3253 127),Z6870,(R u1 Z8 1)⟩,⟨(R u15 Z735 15),(R (R Z4243 u20 20) u84 84),Z7627,(R u15 Z735 15)⟩,⟨Z1553,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z6028,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3420,(R Z7011 u44 44),(R (R Z193 u76 76) u84 84)⟩,⟨Z963,Z4821,Z7791,Z963⟩,⟨Z1871,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z6214 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3616,Z7139,(R (R Z377 u24 24) u40 40)⟩,⟨Z1260,(R Z4974 u76 76),Z1260,Z1260⟩,⟨Z2109,(R Z5413 u22 22),Z2109,Z2109⟩,⟨(R u113 Z2958 113),(R Z6520 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3810,Z7282,(R u79 Z557 79)⟩,⟨Z1375,Z5116,Z1375,Z1375⟩,⟨Z2350,Z5716,Z2350,Z2350⟩,⟨Z3111,Z6722,Z3111,Z3111⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3270 63),(R Z6890 u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z755 79),(R Z4739 u76 76),Z7666,(R u79 Z755 79)⟩,⟨(R u88 Z1650 88),(R (R Z5243 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2595 49),(R Z6083 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3467,Z7035,(R u65 Z233 65)⟩,⟨Z1064,(R Z4874 u102 102),Z7814,Z1064⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z5308 u20 20) u84 84),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u63 Z2814 63),(R Z6252 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3670,(R Z7164 u44 44),(R u1 Z414 1)⟩,⟨Z1291,(R Z5008 u76 76),Z1291,Z1291⟩,⟨(R Z2211 u44 44),Z5519,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3004,Z6599,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z621 15),Z3848,(R Z7349 u94 94),(R u15 Z621 15)⟩,⟨Z1401,(R (R Z5158 u102 102) u106 106),Z1401,Z1401⟩,⟨Z2366,(R Z5759 u102 102),Z2366,Z2366⟩,⟨(R u63 Z3137 63),Z6744,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,Z6914,(R u1 Z89 1)⟩,⟨(R u79 Z793 79),Z4767,(R Z7702 u94 94),(R u79 Z793 79)⟩,⟨Z1785,(R (R (R Z5259 u20 20) u84 84) u102 102),Z1785,Z1785⟩,⟨Z2647,Z6134,Z2647,Z2647⟩⟩,⟨⟨Z275,Z3522,Z7067,Z275⟩,⟨(R u88 Z1156 88),(R Z4918 u76 76),(R (R Z7846 u44 44) u118 118),(R u88 Z1156 88)⟩,⟨(R u104 Z2007 104),(R Z5339 u22 22),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2860,(R Z6330 u44 44),Z2860,Z2860⟩⟩,⟨⟨Z463,Z3710,Z7218,Z463⟩,⟨Z1307,(R (R Z5058 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2274,Z5550,Z2274,Z2274⟩,⟨(R u63 Z3035 63),(R Z6656 u44 44),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z676,Z3877,(R Z7418 u44 44),Z676⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R (R Z5193 u20 20) u22 22) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5848 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3188,Z6810,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3353,Z6978,(R u65 Z130 65)⟩,⟨(R Z889 u22 22),(R Z4785 u22 22),(R (R Z7730 u94 94) u118 118),(R Z889 u22 22)⟩,⟨Z1828,(R (R Z5276 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2694,(R Z6161 u118 118),Z2694,Z2694⟩⟩,⟨⟨(R u15 Z317 15),Z3577,Z7110,(R u15 Z317 15)⟩,⟨(R u88 Z1224 88),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5373 u22 22) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u49 Z2917 49),Z6464,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3759,(R Z7245 u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1339 u94 94),(R Z5076 u22 22),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2326,Z5583,Z2326,Z2326⟩,⟨Z3082,(R Z6686 u44 44),Z3082,Z3082⟩⟩,⟨⟨Z706,(R (R Z4123 u20 20) u84 84),Z7597,Z706⟩,⟨(R Z1497 u94 94),(R (R Z5209 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2497 104),(R Z5987 u94 94),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R Z3226 u94 94),(R (R Z6834 u44 44) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3257 127),(R Z6875 u44 44),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R Z4385 u102 102),(R Z7632 u118 118),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5230 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6036,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3436,Z7023,(R u1 Z200 1)⟩,⟨(R Z967 u84 84),(R Z4852 u106 106),Z7795,(R Z967 u84 84)⟩,⟨Z1879,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1879,Z1879⟩,⟨Z2761,Z6223,Z2761,Z2761⟩⟩,⟨⟨(R u88 Z385 88),Z3620,(R Z7143 u118 118),(R u88 Z385 88)⟩,⟨Z1267,(R Z4978 u76 76),Z1267,Z1267⟩,⟨(R (R Z2133 u97 97) u106 106),Z5420,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2977,Z6571,Z2977,Z2977⟩⟩,⟨⟨Z573,Z3816,(R Z7286 u44 44),Z573⟩,⟨Z1382,(R Z5129 u102 102),Z1382,Z1382⟩,⟨Z2354,(R Z5725 u106 106),Z2354,Z2354⟩,⟨Z3117,Z6727,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z3274 63),(R Z6896 u44 44),(R u1 Z43 1)⟩,⟨(R u15 Z761 15),(R (R Z4744 u76 76) u106 106),Z7677,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5247 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6096 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z247,Z3493,(R Z7042 u94 94),Z247⟩,⟨Z1072,(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z7833 u44 44),Z1072⟩,⟨Z1934,(R (R Z5312 u20 20) u84 84),Z1934,Z1934⟩,⟨(R u63 Z2826 63),Z6264,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3682,(R Z7168 u118 118),(R u65 Z434 65)⟩,⟨Z1295,(R Z5020 u76 76),Z1295,Z1295⟩,⟨Z2218,(R Z5525 u106 106),Z2218,Z2218⟩,⟨Z3013,(R Z6610 u44 44),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z634 15),Z3859,Z7369,(R u15 Z634 15)⟩,⟨Z1410,(R Z5165 u106 106),Z1410,Z1410⟩,⟨Z2377,(R Z5791 u102 102),Z2377,Z2377⟩,⟨(R u127 Z3153 127),Z6751,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3321,(R Z6927 u44 44),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4771 u20 20) u84 84),(R Z7709 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1789,(R (R Z5263 u20 20) u84 84),Z1789,Z1789⟩,⟨Z2658,Z6139,Z2658,Z2658⟩⟩,⟨⟨Z294,Z3540,Z7081,Z294⟩,⟨(R u88 Z1162 88),(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z7851 u118 118),(R u88 Z1162 88)⟩,⟨Z2029,(R Z5351 u22 22),Z2029,Z2029⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6408 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z472,Z3719,Z7223,Z472⟩,⟨Z1316,(R (R Z5062 u20 20) u84 84),Z1316,Z1316⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5554 u102 102),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3049 127),(R Z6668 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z683,Z3881,(R Z7479 u44 44),Z683⟩,⟨Z1456,(R (R (R Z5197 u20 20) u22 22) u84 84),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5868,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3196,Z6815,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z148,Z3375,(R (R Z6987 u44 44) u94 94),Z148⟩,⟨(R Z912 u84 84),(R (R Z4792 u22 22) u106 106),(R Z7771 u44 44),(R Z912 u84 84)⟩,⟨(R u98 Z1848 98),(R (R (R Z5280 u20 20) u84 84) u102 102),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2699 u84 84),Z6168,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3585,Z7115,(R u79 Z334 79)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z4942 u22 22) u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5381 u22 22),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u49 Z2927 49),(R Z6476 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3763,Z7261,(R (R Z511 u76 76) u106 106)⟩,⟨Z1349,(R Z5087 u22 22),Z1349,Z1349⟩,⟨Z2330,Z5606,Z2330,Z2330⟩,⟨Z3093,Z6700,Z3093,Z3093⟩⟩,⟨⟨Z715,(R (R Z4198 u20 20) u84 84),Z7604,Z715⟩,⟨Z1504,(R (R Z5214 u20 20) u84 84),Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z5999,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),(R Z6838 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3261 127),(R Z6879 u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4525 u106 106),Z7654,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5234 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6052,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3452,(R Z7027 u44 44),(R u1 Z211 1)⟩,⟨(R Z1045 u22 22),(R Z4859 u102 102),Z7805,(R Z1045 u22 22)⟩,⟨Z1896,(R (R Z5300 u20 20) u84 84),Z1896,Z1896⟩,⟨(R Z2775 u22 22),Z6231,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u88 Z393 88),Z3649,Z7148,(R u88 Z393 88)⟩,⟨Z1282,(R Z4989 u76 76),Z1282,Z1282⟩,⟨Z2143,(R Z5447 u106 106),Z2143,Z2143⟩,⟨Z2986,(R Z6583 u44 44),Z2986,Z2986⟩⟩,⟨⟨(R Z587 u44 44),Z3827,(R Z7290 u118 118),(R Z587 u44 44)⟩,⟨Z1390,(R Z5139 u102 102),Z1390,Z1390⟩,⟨Z2358,Z5745,Z2358,Z2358⟩,⟨Z3121,Z6731,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u127 Z3294 127),Z6900,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u15 Z765 15),(R Z4749 u76 76),(R Z7681 u44 44),(R u15 Z765 15)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R (R Z5251 u20 20) u84 84) u106 106),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u113 Z2623 113),Z6100,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z258,Z3500,(R Z7048 u44 44),Z258⟩,⟨(R u88 Z1105 88),(R Z4909 u76 76),Z7837,(R u88 Z1105 88)⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z5327 u22 22),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u127 Z2841 127),(R Z6276 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3688,(R Z7177 u94 94),(R u65 Z446 65)⟩,⟨Z1299,(R Z5032 u76 76),Z1299,Z1299⟩,⟨Z2225,Z5534,Z2225,Z2225⟩,⟨(R Z3017 u106 106),Z6619,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z648 79),Z3863,Z7376,(R u79 Z648 79)⟩,⟨Z1421,(R Z5176 u106 106),Z1421,Z1421⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5800 u102 102) u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3164 127),(R Z6759 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,(R Z6941 u44 44),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4775 u20 20) u84 84) u102 102),(R (R Z7721 u94 94) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1800,(R (R Z5267 u20 20) u84 84),Z1800,Z1800⟩,⟨(R Z2671 u20 20),(R Z6150 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R Z298 u102 102),Z3557,Z7099,(R Z298 u102 102)⟩,⟨(R u88 Z1210 88),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u104 Z2064 104),(R Z5359 u22 22),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2891 104),(R Z6444 u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z480,Z3733,(R Z7227 u94 94),Z480⟩,⟨Z1323,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1323,Z1323⟩,⟨Z2295,Z5563,Z2295,Z2295⟩,⟨(R u127 Z3057 127),(R Z6676 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z691,Z3886,(R Z7567 u94 94),Z691⟩,⟨Z1471,(R (R (R (R Z5201 u20 20) u22 22) u84 84) u106 106),Z1471,Z1471⟩,⟨(R (R Z2476 u40 40) u44 44),Z5955,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3200,Z6821,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3393,Z7001,(R Z162 u20 20)⟩,⟨Z917,Z4803,Z7783,Z917⟩,⟨(R u104 (R u98 Z1856 98) 104),(R (R (R Z5284 u20 20) u84 84) u102 102),(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,⟨(R u49 Z2707 49),Z6184,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3595,(R Z7120 u94 94),(R u79 Z343 79)⟩,⟨Z1235,(R Z4952 u76 76),Z1235,Z1235⟩,⟨Z2089,(R (R Z5388 u22 22) u102 102),Z2089,Z2089⟩,⟨(R u113 Z2940 113),(R Z6488 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3769,(R Z7267 u44 44),(R u15 Z518 15)⟩,⟨Z1356,Z5104,Z1356,Z1356⟩,⟨Z2341,Z5661,Z2341,Z2341⟩,⟨(R Z3097 u44 44),(R Z6710 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4213 u20 20) u84 84),Z7611,(R Z721 u94 94)⟩,⟨Z1512,(R (R Z5218 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u49 Z2519 49),Z6013,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3238 63),(R Z6854 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z3266 63),(R Z6883 u118 118),(R u65 Z31 65)⟩,⟨(R u79 Z751 79),(R (R Z4593 u102 102) u106 106),Z7661,(R u79 Z751 79)⟩,⟨Z1629,(R (R (R Z5238 u20 20) u84 84) u102 102),Z1629,Z1629⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6068,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3460,Z7031,(R u65 Z225 65)⟩,⟨Z1052,Z4866,(R Z7809 u44 44),Z1052⟩,⟨Z1913,(R (R Z5304 u20 20) u84 84),Z1913,Z1913⟩,⟨(R Z2779 u22 22),Z6244,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3661,(R Z7158 u44 44),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1287,(R (R Z5003 u76 76) u102 102),Z1287,Z1287⟩,⟨(R (R Z2158 u34 34) u44 44),Z5486,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z2992,Z6591,Z2992,Z2992⟩⟩,⟨⟨(R Z591 u44 44),Z3831,Z7331,(R Z591 u44 44)⟩,⟨Z1395,Z5146,Z1395,Z1395⟩,⟨Z2362,(R Z5753 u102 102),Z2362,Z2362⟩,⟨(R u63 Z3125 63),Z6739,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3298 127),(R Z6906 u94 94),(R u65 Z69 65)⟩,⟨(R u79 Z786 79),Z4758,(R Z7685 u118 118),(R u79 Z786 79)⟩,⟨Z1770,(R (R Z5255 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z6120,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3506,Z7052,(R Z268 u22 22)⟩,⟨Z1141,(R (R Z4914 u76 76) u106 106),(R Z7842 u118 118),Z1141⟩,⟨(R Z2001 u40 40),(R (R Z5333 u22 22) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),(R Z6288 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3703,(R Z7197 u44 44),(R u65 Z452 65)⟩,⟨Z1303,(R (R Z5040 u76 76) u106 106),Z1303,Z1303⟩,⟨Z2238,Z5541,Z2238,Z2238⟩,⟨(R u63 Z3024 63),Z6627,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),Z3873,(R (R Z7390 u44 44) u118 118),(R u79 Z659 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5186,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5810 u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3177,(R Z6774 u44 44),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3335,(R Z6971 u94 94),(R u65 Z126 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4780 u20 20) u84 84),(R (R Z7726 u44 44) u94 94),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1814 u97 97),(R (R Z5271 u20 20) u84 84),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2681,Z6156,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z305 15),Z3566,(R Z7105 u118 118),(R u15 Z305 15)⟩,⟨(R u88 Z1217 88),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u104 Z2074 104),(R Z5369 u22 22),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6448,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z485,Z3747,(R Z7239 u94 94),Z485⟩,⟨Z1330,(R (R Z5070 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2316,(R Z5569 u106 106),Z2316,Z2316⟩,⟨Z3068,(R Z6680 u44 44),Z3068,Z3068⟩⟩,⟨⟨Z696,(R (R (R Z4055 u20 20) u76 76) u84 84),(R Z7584 u94 94),Z696⟩,⟨Z1493,(R (R (R Z5205 u20 20) u22 22) u84 84),Z1493,Z1493⟩,⟨(R u104 Z2491 104),Z5964,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3209,(R Z6827 u118 118),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3399,Z7006,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z941 u20 20),Z4816,(R Z7787 u44 44),(R Z941 u20 20)⟩,⟨(R u98 Z1860 98),(R (R Z5288 u20 20) u84 84),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2738 113),Z6200,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3602,(R Z7125 u94 94),Z353⟩,⟨Z1254,(R Z4969 u76 76),Z1254,Z1254⟩,⟨Z2104,(R (R Z5399 u22 22) u106 106),Z2104,Z2104⟩,⟨(R u113 Z2952 113),(R Z6504 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3793,Z7271,(R u79 Z550 79)⟩,⟨Z1366,(R Z5108 u106 106),Z1366,Z1366⟩,⟨Z2345,(R Z5679 u102 102),Z2345,Z2345⟩,⟨Z3107,Z6714,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4231 u20 20) u84 84),(R Z7623 u44 44),(R u15 Z727 15)⟩,⟨(R Z1521 u22 22),(R (R Z5222 u20 20) u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2527 113),(R Z6024 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),Z6860,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3254 127),(R Z6872 u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z738 15),(R (R Z4246 u20 20) u84 84),(R Z7628 u118 118),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5227 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6031,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩⟩,⟨⟨Z194,Z3432,Z7013,Z194⟩,⟨(R Z964 u84 84),Z4825,(R Z7792 u118 118),(R Z964 u84 84)⟩,⟨Z1873,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1873,Z1873⟩,⟨(R Z2750 u118 118),(R Z6215 u44 44),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3617,(R Z7140 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨Z1262,(R Z4975 u76 76),Z1262,Z1262⟩,⟨Z2128,(R Z5414 u22 22),Z2128,Z2128⟩,⟨Z2965,(R Z6521 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),Z3811,(R Z7283 u44 44),(R Z562 u76 76)⟩,⟨Z1376,(R Z5120 u106 106),Z1376,Z1376⟩,⟨Z2351,(R (R Z5718 u102 102) u106 106),Z2351,Z2351⟩,⟨Z3112,Z6723,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3271 63),Z6892,(R u1 Z38 1)⟩,⟨(R u79 Z757 79),(R Z4740 u76 76),(R Z7673 u44 44),(R u79 Z757 79)⟩,⟨(R Z1655 u94 94),(R (R Z5244 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2596 49),(R Z6084 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3488,(R Z7036 u118 118),(R u65 Z237 65)⟩,⟨Z1065,(R Z4875 u102 102),(R Z7815 u118 118),Z1065⟩,⟨(R Z1923 u97 97),(R (R Z5309 u20 20) u84 84),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z2815 63),Z6258,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3672,(R (R Z7165 u44 44) u118 118),(R u1 Z415 1)⟩,⟨Z1292,(R Z5010 u76 76),Z1292,Z1292⟩,⟨(R Z2212 u44 44),Z5520,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3006,Z6600,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z622 15),Z3849,(R Z7365 u44 44),(R u15 Z622 15)⟩,⟨Z1404,(R Z5159 u102 102),Z1404,Z1404⟩,⟨Z2367,(R Z5760 u102 102),Z2367,Z2367⟩,⟨(R u63 Z3140 63),Z6745,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3318,(R Z6915 u118 118),(R u1 Z90 1)⟩,⟨(R u79 Z794 79),(R (R (R Z4768 u20 20) u22 22) u84 84),(R Z7704 u94 94),(R u79 Z794 79)⟩,⟨Z1786,(R (R Z5260 u20 20) u84 84),Z1786,Z1786⟩,⟨Z2652,Z6135,Z2652,Z2652⟩⟩,⟨⟨Z281,Z3524,Z7070,Z281⟩,⟨(R u88 Z1158 88),(R Z4919 u76 76),(R Z7847 u44 44),(R u88 Z1158 88)⟩,⟨(R u104 Z2009 104),(R (R Z5345 u22 22) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2870,(R Z6332 u44 44),Z2870,Z2870⟩⟩,⟨⟨Z466,Z3715,Z7219,Z466⟩,⟨Z1308,(R (R Z5059 u20 20) u84 84),Z1308,Z1308⟩,⟨Z2276,(R Z5551 u102 102),Z2276,Z2276⟩,⟨(R u63 Z3036 63),Z6659,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z677,Z3878,Z7422,Z677⟩,⟨Z1447,(R (R (R Z5194 u20 20) u22 22) u84 84),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5849 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3192,Z6812,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z139,Z3357,(R Z6980 u118 118),Z139⟩,⟨Z907,(R Z4788 u22 22),(R Z7731 u94 94),Z907⟩,⟨(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R (R Z5277 u20 20) u84 84) u102 102),(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R (R Z1839 u34 34) u40 40) u44 44)⟩,⟨(R Z2695 u84 84),(R Z6162 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3578,Z7112,(R u15 Z320 15)⟩,⟨(R u88 Z1228 88),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5378 u22 22),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u49 Z2920 49),Z6472,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3760,(R (R Z7246 u94 94) u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1340 u94 94),(R Z5077 u22 22),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2327,Z5585,Z2327,Z2327⟩,⟨Z3086,(R Z6688 u44 44),Z3086,Z3086⟩⟩,⟨⟨Z708,(R (R (R Z4189 u20 20) u22 22) u84 84),Z7599,Z708⟩,⟨Z1499,(R (R Z5211 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u104 Z2498 104),(R Z5988 u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6835 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3258 127),(R (R Z6876 u44 44) u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R Z4387 u102 102),(R (R Z7638 u44 44) u94 94),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5231 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6038,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3437,Z7024,(R u1 Z201 1)⟩,⟨Z969,Z4855,(R Z7796 u118 118),Z969⟩,⟨Z1880,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1880,Z1880⟩,⟨Z2764,(R Z6225 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3642,Z7144,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1268,(R Z4980 u76 76),Z1268,Z1268⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z5422 u102 102),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z2978,Z6572,Z2978,Z2978⟩⟩,⟨⟨Z576,Z3817,Z7287,Z576⟩,⟨Z1387,(R Z5131 u106 106),Z1387,Z1387⟩,⟨Z2355,Z5730,Z2355,Z2355⟩,⟨Z3118,Z6728,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3291 127),Z6897,(R u65 Z62 65)⟩,⟨(R u15 Z762 15),(R Z4746 u76 76),(R Z7678 u44 44),(R u15 Z762 15)⟩,⟨(R u98 Z1754 98),(R (R Z5248 u20 20) u84 84),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2610 49),Z6097,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z249,Z3495,Z7044,Z249⟩,⟨Z1074,(R (R Z4905 u22 22) u76 76),(R Z7834 u44 44),Z1074⟩,⟨Z1944,(R Z5313 u22 22),Z1944,Z1944⟩,⟨(R u127 Z2834 127),Z6270,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3683,(R Z7170 u118 118),(R u65 Z437 65)⟩,⟨Z1296,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1296,Z1296⟩,⟨Z2219,Z5531,Z2219,Z2219⟩,⟨(R Z3014 u106 106),(R Z6611 u44 44),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z645 79),Z3860,Z7371,(R u79 Z645 79)⟩,⟨Z1413,(R Z5173 u106 106),Z1413,Z1413⟩,⟨Z2378,(R Z5794 u102 102),Z2378,Z2378⟩,⟨(R u127 Z3154 127),Z6752,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3322,Z6928,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4772 u20 20) u84 84),(R Z7711 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,(R (R Z5264 u20 20) u84 84),Z1791,Z1791⟩,⟨Z2664,Z6140,Z2664,Z2664⟩⟩,⟨⟨(R Z295 u102 102),Z3542,Z7095,(R Z295 u102 102)⟩,⟨Z1167,(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z7852 u118 118),Z1167⟩,⟨(R u104 Z2061 104),(R Z5352 u22 22),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6416,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z474,Z3721,Z7224,Z474⟩,⟨Z1317,(R (R Z5063 u20 20) u84 84),Z1317,Z1317⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5555 u102 102),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3050 127),Z6672,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z688,Z3882,(R Z7480 u44 44),Z688⟩,⟨Z1464,(R (R (R Z5198 u20 20) u22 22) u84 84),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5869,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3197,(R Z6816 u118 118),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z150,Z3378,(R Z6989 u94 94),Z150⟩,⟨(R Z913 u84 84),(R Z4795 u22 22),Z7773,(R Z913 u84 84)⟩,⟨(R u104 Z1849 104),(R (R (R Z5281 u20 20) u84 84) u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2700,Z6170,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z335 79),Z3589,(R Z7116 u118 118),(R u79 Z335 79)⟩,⟨(R u88 Z1232 88),(R (R (R Z4945 u22 22) u76 76) u106 106),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2083,(R (R Z5382 u22 22) u102 102),Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z6478,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z512,Z3764,Z7262,Z512⟩,⟨Z1350,Z5088,Z1350,Z1350⟩,⟨Z2338,Z5651,Z2338,Z2338⟩,⟨(R Z3094 u44 44),(R Z6703 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4199 u20 20) u84 84),Z7606,(R Z718 u94 94)⟩,⟨Z1506,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1506,Z1506⟩,⟨(R u49 Z2514 49),Z6007,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3233 63),Z6848,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3263 127),Z6880,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R Z4527 u106 106),(R Z7655 u44 44),(R u79 Z748 79)⟩,⟨Z1606,(R (R Z5235 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2569 113),Z6056,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3455,(R Z7028 u44 44),(R u1 Z212 1)⟩,⟨(R Z1046 u22 22),Z4860,(R Z7806 u118 118),(R Z1046 u22 22)⟩,⟨Z1897,(R (R Z5301 u20 20) u84 84),Z1897,Z1897⟩,⟨(R Z2776 u22 22),Z6232,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3651,Z7149,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1283,(R Z4994 u76 76),Z1283,Z1283⟩,⟨Z2146,Z5456,Z2146,Z2146⟩,⟨Z2987,(R Z6584 u44 44),Z2987,Z2987⟩⟩,⟨⟨(R Z588 u44 44),Z3828,Z7291,(R Z588 u44 44)⟩,⟨Z1392,(R Z5141 u106 106),Z1392,Z1392⟩,⟨Z2359,Z5747,Z2359,Z2359⟩,⟨Z3122,Z6735,Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3295 127),Z6901,(R u65 Z66 65)⟩,⟨(R u15 Z766 15),(R (R Z4751 u20 20) u84 84),Z7682,(R u15 Z766 15)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R Z5252 u20 20) u84 84),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u113 Z2624 113),Z6103,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z260,Z3501,Z7049,Z260⟩,⟨(R u88 Z1114 88),(R Z4910 u76 76),(R Z7838 u118 118),(R u88 Z1114 88)⟩,⟨Z1977,(R Z5328 u22 22),Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6278,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3697,Z7179,(R u65 Z447 65)⟩,⟨Z1300,(R Z5033 u76 76),Z1300,Z1300⟩,⟨Z2231,(R Z5535 u106 106),Z2231,Z2231⟩,⟨Z3018,(R Z6624 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z656 79),Z3864,(R Z7383 u44 44),(R u79 Z656 79)⟩,⟨Z1424,(R Z5177 u106 106),Z1424,Z1424⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z5801 u102 102) u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3165 127),Z6761,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3326,Z6945,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4777 u20 20) u84 84) u106 106),(R (R Z7723 u44 44) u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1809,(R (R (R Z5268 u20 20) u84 84) u102 102),Z1809,Z1809⟩,⟨(R Z2672 u20 20),(R Z6151 u44 44),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R Z299 u102 102),Z3559,(R Z7102 u44 44),(R Z299 u102 102)⟩,⟨(R u88 Z1211 88),(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u104 Z2065 104),(R Z5362 u22 22),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2892 88),Z6445,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z482,Z3735,Z7232,Z482⟩,⟨Z1324,(R (R Z5067 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2300,Z5565,Z2300,Z2300⟩,⟨(R u127 Z3061 127),(R Z6677 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z693,(R (R Z3981 u20 20) u84 84),(R Z7573 u44 44),Z693⟩,⟨Z1490,(R (R (R Z5202 u20 20) u22 22) u84 84),Z1490,Z1490⟩,⟨(R Z2477 u44 44),Z5956,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3201,Z6823,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3394,Z7003,(R Z164 u20 20)⟩,⟨Z934,(R Z4804 u102 102),Z7784,Z934⟩,⟨(R u104 (R u98 Z1857 98) 104),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R u49 Z2712 49),Z6188,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3596,(R Z7122 u94 94),(R u79 Z344 79)⟩,⟨Z1236,(R Z4958 u76 76),Z1236,Z1236⟩,⟨Z2090,(R (R Z5389 u22 22) u102 102),Z2090,Z2090⟩,⟨(R u113 Z2943 113),Z6490,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3771,Z7268,(R u15 Z519 15)⟩,⟨Z1362,Z5105,Z1362,Z1362⟩,⟨Z2342,Z5671,Z2342,Z2342⟩,⟨Z3099,(R Z6711 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4217 u20 20) u84 84) u102 102),(R Z7618 u44 44),(R Z722 u94 94)⟩,⟨Z1513,(R (R Z5219 u20 20) u84 84),Z1513,Z1513⟩,⟨(R u49 Z2524 49),Z6015,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3241 63),Z6855,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u63 Z3267 63),Z6884,(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z752 79),(R Z4733 u76 76),(R Z7662 u44 44),(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),(R (R Z5239 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2576 113),Z6072,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3463,(R Z7032 u118 118),(R u65 Z226 65)⟩,⟨Z1053,Z4867,(R (R Z7810 u44 44) u118 118),Z1053⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z5305 u20 20) u84 84),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2806,Z6246,Z2806,Z2806⟩⟩,⟨⟨Z406,Z3665,Z7160,Z406⟩,⟨Z1288,(R Z5004 u76 76),Z1288,Z1288⟩,⟨(R Z2159 u44 44),Z5510,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2995,(R Z6595 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z618,Z3832,(R Z7338 u44 44),Z618⟩,⟨Z1397,Z5147,Z1397,Z1397⟩,⟨Z2363,(R (R Z5754 u102 102) u106 106),Z2363,Z2363⟩,⟨(R u63 Z3126 63),Z6740,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u127 Z3299 127),Z6911,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u79 Z787 79),(R Z4759 u102 102),Z7686,(R u79 Z787 79)⟩,⟨Z1773,(R (R Z5256 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u113 Z2635 113),Z6122,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3517,(R Z7057 u94 94),(R Z270 u22 22)⟩,⟨(R Z1150 u24 24),(R Z4915 u76 76),(R Z7843 u44 44),(R Z1150 u24 24)⟩,⟨(R Z2002 u40 40),(R Z5334 u22 22),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z6290,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z455,Z3704,Z7198,Z455⟩,⟨Z1304,(R Z5051 u76 76),Z1304,Z1304⟩,⟨Z2240,(R Z5542 u102 102),Z2240,Z2240⟩,⟨(R u63 Z3025 63),Z6628,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),Z3874,(R Z7391 u44 44),(R u79 Z660 79)⟩,⟨(R Z1442 u84 84),Z5188,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5813 u102 102),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3182,Z6776,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3341,Z6974,(R u65 Z127 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4781 u20 20) u84 84),(R Z7727 u94 94),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1815 u97 97),(R (R Z5273 u20 20) u84 84),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2684,Z6158,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z308 15),Z3572,Z7106,(R u15 Z308 15)⟩,⟨(R u88 Z1218 88),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2075 104),(R Z5370 u22 22),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6450 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z491,Z3749,(R Z7242 u94 94),Z491⟩,⟨Z1334,(R (R Z5071 u20 20) u84 84),Z1334,Z1334⟩,⟨Z2317,(R Z5571 u106 106),Z2317,Z2317⟩,⟨Z3071,(R (R Z6682 u44 44) u118 118),Z3071,Z3071⟩⟩,⟨⟨Z697,(R Z4067 u76 76),(R Z7585 u94 94),Z697⟩,⟨(R Z1494 u94 94),(R (R (R Z5206 u20 20) u22 22) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2492,Z5966,Z2492,Z2492⟩,⟨Z3215,Z6828,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3412,(R Z7007 u118 118),(R Z190 u84 84)⟩,⟨Z943,(R Z4817 u102 102),(R Z7788 u44 44),Z943⟩,⟨(R u104 Z1861 104),(R (R Z5289 u20 20) u84 84),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2739 113),Z6203,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z354,Z3613,(R (R Z7126 u94 94) u118 118),Z354⟩,⟨Z1256,(R (R Z4970 u76 76) u102 102),Z1256,Z1256⟩,⟨Z2105,(R (R Z5400 u22 22) u106 106),Z2105,Z2105⟩,⟨(R u113 Z2953 113),(R (R Z6514 u44 44) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3794,(R Z7278 u44 44),(R u79 Z551 79)⟩,⟨Z1369,Z5111,Z1369,Z1369⟩,⟨Z2347,Z5700,Z2347,Z2347⟩,⟨Z3108,Z6718,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4237 u20 20) u84 84),(R Z7624 u44 44),(R u15 Z728 15)⟩,⟨(R Z1522 u22 22),(R (R Z5223 u20 20) u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2529 113),Z6025,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),(R Z6861 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37388 ok37388)
