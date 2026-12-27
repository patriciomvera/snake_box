import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s37812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 107763548422186) (lf 57349)) (node (lf 10805813393) (lf 7084333429808762830864) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 963875879145439272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16644907238) (lf 9150593986731289870426) (lf 16644907238) (lf 16644907238))) (node (node (lf 9887580933094851559428) (lf 3408207) (lf 882808893406150712) (lf 9887580933094851559428)) (node (lf 1433647) (lf 9150287705672744402968) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 9150548926545760272430) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9445818464107210014928) (lf 107764085678130) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182981046451145187346) (lf 3391869) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 93696104730989123407757334) (lf 7822347312344609701912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248956272724) (lf 131954281152576) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905775456441) (lf 6789149491433807593480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537050976269) (lf 14228676692) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559197) (lf 123155772080156) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 963883575726948428) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 1044942875085570060) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 909828284765110320) (lf 1409359877)) (node (lf 56628540203047) (lf 7896071233846752313360) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465414) (lf 136347495530536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478797) (lf 107764958461964) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222795) (lf 3293529) (lf 8707800052675719594040) (lf 11745222795)) (node (lf 62126769446959) (lf 95667712540696) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 116560447045686) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 111063829307466) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 878301993096364056) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023607) (lf 8265123213309972791320) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 8855392024062220468288) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 6936804508817045258248) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638229) (lf 963883583041880142) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 8855364982673246896156) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 1117012562409111628) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658067569) (lf 909808493555744788) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1122313) (lf 3506487) (lf 111063828348976) (lf 1122313)) (node (lf 31338833174537) (lf 1008885487811264528) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712209) (lf 1135039055815114792) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 1004418175557320724) (lf 7449927727) (lf 7449927727))) (node (node (lf 82209907429036952849072136) (lf 3162467) (lf 8707908141265799938108) (lf 82209907429036952849072136)) (node (lf 16308953267) (lf 7084387477402337886232) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 864793388137316410) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 129757338959980) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 1008913529384468508) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711688377) (lf 1134992876326158364) (lf 16711688377) (lf 16711688377)) (node (lf 51133398229021) (lf 16107044940) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658288700) (lf 1044942874817134600) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778273) (lf 1135030264486920288) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 9298239962830412316700) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 9150548944137946316878) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 990899680093896724) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2885787659) (lf 3506497) (lf 1099008059235991600) (lf 2885787659)) (node (lf 12550758539) (lf 9298122862643030704144) (lf 12550758539) (lf 12550758539)) (node (lf 132505178595473) (lf 11677564974) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695729) (lf 105015708942384) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3422724115) (lf 3375473) (lf 1044950575425060946) (lf 3422724115)) (node (lf 1515669) (lf 10201169944) (lf 1515669) (lf 1515669)) (node (lf 135804116066455) (lf 1116994970222952506) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 1062972122370768988) (lf 16577880279) (lf 16577880279))) (node (node (lf 828750302635262088) (lf 963877534855512118) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9224227823600260169882) (lf 8855274910680699322396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 119861129461846) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 1044912086343614476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826967) (lf 7084252365015470014480) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 100060658843688) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 8855446078252865290324) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 882806693174902822) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548869) (lf 3440927) (lf 909834888277475370) (lf 548869)) (node (lf 12953329817) (lf 7895990169053459496976) (lf 12953329817) (lf 12953329817)) (node (lf 59929625469003) (lf 622632) (lf 59929625469003) (lf 59929625469003)) (node (lf 7181262891) (lf 9298276029010826690656) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940491) (lf 3211601) (lf 8707709980683172020280) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 837753097467265048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211795902611) (lf 9150666020136072118318) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731804368) (lf 107764488331320) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 86321931657363) (lf 3359103) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 9150512885654113337368) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 963875879145537600) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 882798994580127752) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85835946946058649289785356) (lf 16107044899) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548445) (lf 927827290380402716) (lf 1548445) (lf 1548445)) (node (lf 1843423) (lf 963886874261880908) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 7748542315054057996300) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 1044936275599491120) (lf 4764803079)) (node (lf 100617059360903) (lf 9150449830861283524624) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967755) (lf 1008922871206674472) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429734148749317144652) (lf 1004396185324437524) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892968591) (lf 3178845) (lf 9003002001051137835064) (lf 13892968591)) (node (lf 62125695639569) (lf 8855220865286147522584) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045651) (lf 136351656640566) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 114362363404368) (lf 2007157) (lf 2007157))) (node (node (lf 12282175639) (lf 107212584878104) (lf 12282175639) (lf 12282175639)) (node (lf 35737953443865) (lf 9298239960631389061144) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675162) (lf 8855401031261475225664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 8117396129536604045320) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719763613) (lf 1008922871206674467) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288176160) (lf 8265096193911231774748) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1153045214564843680) (lf 1135030259721961548) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658034785) (lf 882803393432010772) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9739988966106397196292) (lf 3359035) (lf 127556503011376) (lf 9739988966106397196292)) (node (lf 57728186064937) (lf 7822347307946563190800) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192783) (lf 7084387489496965791790) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 1062972117538930708) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697059465) (lf 3342691) (lf 1062958376864809030) (lf 114908697059465)) (node (lf 133602945163411) (lf 7896044216647034552344) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098999269653364932) (lf 8265006138411358617658) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980582645) (lf 1004423676470984774) (lf 16980582645) (lf 16980582645))) (node (node (lf 84626873552489231146975240) (lf 107215269134376) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 7822203199355556839452) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 117661569302606) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245805) (lf 8707908112678497615880) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664369572614215221262) (lf 684626310882066448) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14228693186) (lf 864786790262095912) (lf 14228693186) (lf 14228693186)) (node (lf 7852630117) (lf 9298140911126400680014) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 7748542319452104507412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10403029131) (lf 3211591) (lf 8560136024794692288562) (lf 10403029131)) (node (lf 1053944579064422538) (lf 9150666003643397701648) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131955422773392) (lf 119858445107246) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991999184944) (lf 13154902064) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10403094675) (lf 3539313) (lf 1062970471492714588) (lf 10403094675)) (node (lf 2007229) (lf 119856968712216) (lf 2007229) (lf 2007229)) (node (lf 1108007568553853078) (lf 8265105217603160948794) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 5460866824533992112136) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 954870335869190202) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 864776895462899740) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 138552827412566) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513899808129212) (lf 7453313345080875483148) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1318945) (lf 7895909104260166680592) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385855918146) (lf 1116992771199516712) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642343) (lf 9298276022413756923988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 882808892198191142) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1098986072627380266) (lf 1138823)) (node (lf 15101075617) (lf 100065222246416) (lf 15101075617) (lf 15101075617)) (node (lf 51132727140365) (lf 14630469672) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726059) (lf 14966882367) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3195219) (lf 945863686236028984) (lf 1171471)) (node (lf 855780147877691534) (lf 954846689523728408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 105565330604086) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 107764756766780) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408787) (lf 3539327) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 8855392002071987912728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 1116998268757835840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 107761266720776) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 1008892084881031196) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1117009263874179148) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 882796796362145812) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 891816085010481200) (lf 11208302727)) (node (lf 100067236438150) (lf 116557896908816) (lf 100067236438150) (lf 100067236438150)) (node (lf 131405532717255) (lf 1008923970718318632) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091627) (lf 1004406080929234964) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398543) (lf 3318163) (lf 909834889485434940) (lf 44533509398543)) (node (lf 11216124826914795094032) (lf 7084369463003828371480) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7852433429) (lf 9150512902146787754038) (lf 7852433429) (lf 7852433429)) (node (lf 13724936103172250681444) (lf 122609640964178) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 981891931351760920) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617518104) (lf 837755296490520604) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 53332555817045) (lf 9150666030031676768320) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 7674692286165279014920) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6936696433977169445004) (lf 1008923977362178134) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 8265105201110486532124) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942183) (lf 7896161339924160348238) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 882806691966943252) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740061028098951421956) (lf 3178813) (lf 1044946171204288560) (lf 9740061028098951421956)) (node (lf 1400875) (lf 9298086833846011674640) (lf 1400875) (lf 1400875)) (node (lf 53331750395921) (lf 864786791067549742) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 122608701194278) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817673) (lf 3260777) (lf 990902981850005578) (lf 114909770817673)) (node (lf 1548467) (lf 105563317338136) (lf 1548467) (lf 1548467)) (node (lf 1098999269653250196) (lf 12482871354) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 1099000918181838922) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 131954482479144) (lf 88520954912905) (lf 88520954912905)) (node (lf 94902964506261946789871642) (lf 7084369465202851627036) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556749) (lf 136353267253326) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067180221) (lf 7674512144379207122956) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1564833) (lf 83572547584016) (lf 1564833) (lf 1564833)) (node (lf 12027736546106338197510) (lf 963865983540641832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 9298239990318203011150) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 846767993437683750) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13624270987) (lf 3342663) (lf 936856486578618418) (lf 13624270987)) (node (lf 12684976269) (lf 6715317487938654404632) (lf 12684976269) (lf 12684976269)) (node (lf 1728595) (lf 138550143057966) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 114362027737136) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12013756563) (lf 3277173) (lf 1099008064604766316) (lf 12013756563)) (node (lf 1499191) (lf 138548666662936) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 9298239979323086733370) (lf 5839167513) (lf 5839167513)) (node (lf 70926621122617) (lf 882782501905465352) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14698127515) (lf 1135014320964337722) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656265465884) (lf 8855301932278463594524) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103053717661) (lf 138553095848026) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056879) (lf 9002839847275296391180) (lf 1056879) (lf 1056879))) (node (node (lf 6509830173) (lf 9664004112) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 102259682132008) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282160193960349040680) (lf 9298140915524447191126) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490065) (lf 936856485773312038) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 107764085309488) (lf 1597579)) (node (lf 1368103) (lf 7822257235954015617040) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 16912449576) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 107764958429192) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3178841) (lf 1098986073566904376) (lf 9731956875)) (node (lf 35737416622121) (lf 1116976278524985368) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 8855301946572114755638) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662547) (lf 1062972120223285308) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 954870333050617872) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 8265105198911463276568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 9150512907644345892928) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 1098953083654111240) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230805) (lf 136347495530531) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 7822347314543632957468) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095471648) (lf 1080981565829988428) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958079) (lf 801722100888240148) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 1044938474622779440) (lf 11208417415)) (node (lf 1035927981531652230) (lf 131951059927056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8191291231262545068174) (lf 1080987063388209192) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554573168874) (lf 1004411578487455764) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 44533509398537) (lf 3473761) (lf 1044942878306795580) (lf 44533509398537)) (node (lf 11289920813158002606098) (lf 8264961083723387158552) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330785941) (lf 9150566945342316298294) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250566740) (lf 127556503011423) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1253401) (lf 13087506460) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 954848888546983964) (lf 12416639129) (lf 12416639129)) (node (lf 51133398294605) (lf 14227767372) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329235005) (lf 909834885995773960) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414155484147122316) (lf 1008926176385433690) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 9298140883638609985564) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 9298113889528636407886) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 891820488291565588) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9664798854) (lf 3375425) (lf 1062970465587003440) (lf 9664798854)) (node (lf 10994736881380117200906) (lf 9298113855443775946768) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396644407632502292496) (lf 8265006131814288850990) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1974385) (lf 107763548807210) (lf 1974385) (lf 1974385))) (node (node (lf 936836693155233932) (lf 3260781) (lf 990906280384888912) (lf 936836693155233932)) (node (lf 2007219) (lf 8265006119719660945432) (lf 2007219) (lf 2007219)) (node (lf 5839052823) (lf 131953878499386) (lf 5839052823) (lf 5839052823)) (node (lf 16712130803) (lf 1004423677276291154) (lf 16712130803) (lf 16712130803))) (node (node (lf 720660063086346376) (lf 1008913530592428078) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7010609527555859234970) (lf 9150404801462079504412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 105181121531399715726983244) (lf 123159530176596) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224653501) (lf 846753699786522636) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564827) (lf 8855121781696298680336) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 1135002771930857512) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 9150548947436481200212) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 1044926379994775590) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7453250302387237781643) (lf 3260747) (lf 1062957276145221682) (lf 7453250302387237781643)) (node (lf 1941693) (lf 702645109854011416) (lf 1941693) (lf 1941693)) (node (lf 50033618214931) (lf 1116988373153185838) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303419347177) (lf 129755190755376) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 3539321) (lf 8707908152260916215888) (lf 1220629)) (node (lf 65424767508503) (lf 1008889885857775640) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967253) (lf 116561118134336) (lf 8120967253) (lf 8120967253)) (node (lf 8121032761) (lf 882786899952041992) (lf 8121032761) (lf 8121032761))) (node (node (lf 14698111115) (lf 1080971125838446656) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 113260167282716) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520860) (lf 136355548954736) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974959) (lf 909834886264209420) (lf 974959) (lf 974959))) (node (node (lf 4362346513) (lf 1008885487810969616) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 1135009369000722472) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803303) (lf 9150666042126304673878) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227925) (lf 1098986072358944806) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 990885382684278826) (lf 90117)) (node (lf 12953329821) (lf 95667175669776) (lf 12953329821) (lf 12953329821)) (node (lf 51132727140427) (lf 1008911876090232872) (lf 51132727140427) (lf 51132727140427)) (node (lf 16644964585) (lf 9298167939321234718810) (lf 16644964585) (lf 16644964585))) (node (node (lf 9887797105876965343236) (lf 3457359) (lf 7453331383668640809016) (lf 9887797105876965343236)) (node (lf 26941189349415) (lf 9297861658262689251352) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020456222074355730) (lf 8855446057362144362542) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 122608701292594) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981044251920580612) (lf 3416479) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730988573316399126) (lf 7896134288639582126104) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054145634328) (lf 136352327729216) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141303956283625) (lf 882796795556839432) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237020685) (lf 14362894422) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980123837) (lf 131951865233436) (lf 16980123837) (lf 16980123837)) (node (lf 778331) (lf 981897974504865868) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1062957273595084812) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 936849882931986480) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 8043645186436697161744) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929465358) (lf 138546787221544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930661) (lf 107761535541260) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706443) (lf 3359067) (lf 9002947957855609290808) (lf 13892706443)) (node (lf 62125695688721) (lf 783709903146827800) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241820755) (lf 117659958689846) (lf 6241820755) (lf 6241820755)) (node (lf 16846315699) (lf 111063828521034) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 878304192119652376) (lf 5838921751) (lf 5838921751)) (node (lf 31339772715033) (lf 9150566928849641881624) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410684874907) (lf 9150539929242110165056) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 882806691161636872) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 1008919579315667022) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222010417) (lf 9150512887853136592924) (lf 35738222010417) (lf 35738222010417)) (node (lf 1013431976714698912) (lf 1135026961187029068) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658067553) (lf 936830091722620948) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 22541666164743) (lf 3178809) (lf 114362363281456) (lf 22541666164743)) (node (lf 57728185999399) (lf 1080943082922934288) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412365) (lf 1135043453861691432) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 990873288258060308) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429036952849055752) (lf 3195235) (lf 9003056046445689634876) (lf 82209907429036952849055752)) (node (lf 12550824083) (lf 102264782405656) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 7600923351756606799930) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549875) (lf 134153573490804) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677893641) (lf 1116999920441557020) (lf 1677893641) (lf 1677893641)) (node (lf 16711622809) (lf 6862972507520915324956) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 16643981388) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 1062957273326649352) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221199) (lf 1117024657037197347) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 133056612319426) (lf 9298122896727891165262) (lf 133056612319426) (lf 133056612319426)) (node (lf 17248952513) (lf 1044942875622440980) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 5033271307) (lf 3522881) (lf 882806693980209202) (lf 5033271307)) (node (lf 15772115115) (lf 8855419019271705673744) (lf 15772115115) (lf 15772115115)) (node (lf 132506252353681) (lf 113261375242286) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722499121) (lf 105015977410608) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570207763) (lf 3457393) (lf 1062964973934575698) (lf 5570207763)) (node (lf 2007225) (lf 113259898847256) (lf 2007225) (lf 2007225)) (node (lf 1108007568553951430) (lf 8265096210403906191418) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 1099000919389798492) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 1008913531129298998) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 9150422815860589019164) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 123159664394326) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 882803392895139852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564815) (lf 85771570872336) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 954863182198259752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 9150593983432754987092) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 7674674288259443916838) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 90119) (lf 3473695) (lf 936856486041747498) (lf 90119)) (node (lf 15100813465) (lf 8855220860888101011472) (lf 15100813465) (lf 15100813465)) (node (lf 51132458688525) (lf 13825065000) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040960235) (lf 105015306608690) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246859) (lf 3244369) (lf 9002857885863061717048) (lf 10537246859)) (node (lf 91277957943850287122137102) (lf 864774695634141208) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361361107) (lf 9298239972726016966702) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011597586640) (lf 122608701341752) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10268876947) (lf 3383707) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 9298086838244058185752) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 981890277923455040) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 801715503818473480) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85837127537679366701088780) (lf 16107044931) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2072765) (lf 954848888547278876) (lf 2072765) (lf 2072765)) (node (lf 1827035) (lf 981901273039798348) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 8117504218126684389388) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3506479) (lf 1062950674377408560) (lf 4765048839)) (node (lf 127005875364007) (lf 9298023783451228373008) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300559) (lf 1080980466318344232) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314408012) (lf 105013292957716) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7600842263877932630150) (lf 3244381) (lf 8707908139066776682552) (lf 7600842263877932630150)) (node (lf 62126769446929) (lf 9150368770466037219352) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135158293) (lf 138550679928886) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 122609506746448) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429659287) (lf 927848735823216664) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023593) (lf 9298275989428408090648) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 8855446067257749012544) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 8560117987306438590472) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572181645) (lf 1008922877850550356) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268019740704) (lf 9150539909450900865052) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 843877) (lf 1117024657037197388) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 7674647256766074994708) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9740061023700435124228) (lf 3391803) (lf 129755526299696) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 7896134284241535614992) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412305) (lf 102266258800686) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 1099000914557960212) (lf 16175194287) (lf 16175194287))) (node (node (lf 88520417976457) (lf 3178857) (lf 1098987173883838534) (lf 88520417976457)) (node (lf 1089973376620322962) (lf 8855274908481676066840) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 990909030104334484) (lf 8855301948771138011194) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712114389) (lf 1004418179181199434) (lf 16712114389) (lf 16712114389))) (node (node (lf 84122774184073) (lf 1597480) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487979) (lf 8264925057125391384604) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057741) (lf 119860592590926) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067245789) (lf 666609713886167052) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319067) (lf 6420151563962208682000) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 11677319208) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9150593980134220103758) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 8117504222524730900500) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476770955) (lf 3227975) (lf 8707709977384637136946) (lf 11476770955)) (node (lf 1548459) (lf 9298239956233342550032) (lf 1548459) (lf 1548459)) (node (lf 1080987069898670224) (lf 123156980039726) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225344864161882050265136) (lf 13154115632) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161191059) (lf 3178869) (lf 1098999268511744092) (lf 14161191059)) (node (lf 16443220117) (lf 123155503644696) (lf 16443220117) (lf 16443220117)) (node (lf 9076798001593970114710) (lf 9298140900131284402234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 630578717843881992) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 981891933633462330) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 7600923335263932383260) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 123159932829786) (lf 139103322218709) (lf 139103322218709)) (node (lf 9335178535360133824700) (lf 7674674273965792755724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2214830105) (lf 819734300642836496) (lf 2214830105) (lf 2214830105)) (node (lf 99740291179273090748661770) (lf 1135007169977434152) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642281) (lf 8265123247394833252438) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375377) (lf 7305757421183091310630) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 8117504234619358806058) (lf 1204359)) (node (lf 319523) (lf 9150404794865009737744) (lf 319523) (lf 319523)) (node (lf 59928820162573) (lf 15033172008) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 13154902111) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3227987) (lf 990899682509815864) (lf 3154255887)) (node (lf 1071961176664260774) (lf 963853888912687128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953375891) (lf 864791189114060854) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 122608701374524) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537345173) (lf 107212047712272) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925158) (lf 9150539907251877609496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 1135012667535753280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 990866690986606600) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663781805736230924) (lf 116561319460940) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 1080949679992700956) (lf 516155) (lf 516155)) (node (lf 6510321745) (lf 1135023662652096588) (lf 6510321745) (lf 6510321745)) (node (lf 2023647) (lf 765693303735009300) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 936852081955274800) (lf 13355786375)) (node (lf 126456052433063) (lf 117657408552976) (lf 126456052433063) (lf 126456052433063)) (node (lf 113813078204559) (lf 1117010363385823272) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177963) (lf 107764958527508) (lf 16175177963) (lf 16175177963))) (node (node (lf 26939175837705) (lf 3375457) (lf 936856487249707068) (lf 26939175837705)) (node (lf 1466419) (lf 100065759117336) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 7896161326730020814902) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681428) (lf 120959433171036) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429642887) (lf 1008913529116033048) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242404392) (lf 864776894657396764) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 53332555817037) (lf 9298239982621621616704) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 8117414143935113560072) (lf 2072701) (lf 2072701))) (node (node (lf 8117288054694580748428) (lf 1080981571400237142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151776) (lf 8855401011470265925660) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942187) (lf 8043735292514105196622) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 8117396136133673811988) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 84122371432583) (lf 3277117) (lf 990906273405468720) (lf 84122371432583)) (node (lf 10994520702000933650442) (lf 7896161305839299887120) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62127843418129) (lf 7822284274044454305838) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 1004423674323501094) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3309929) (lf 1044946177378549834) (lf 720655664502898824)) (node (lf 12685041813) (lf 864774696439644184) (lf 12685041813) (lf 12685041813)) (node (lf 1761367) (lf 116560715481146) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 990906273606893648) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094446217) (lf 878307492130979886) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 100066027552796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 138552290541646) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719085) (lf 747674507178983436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826977) (lf 684626313297985552) (lf 1826977) (lf 1826977)) (node (lf 12027736550504384708614) (lf 1008901980485435432) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 9298276019115222040654) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 107763279986726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476885643) (lf 3162443) (lf 945863685833375794) (lf 11476885643)) (node (lf 15906349227) (lf 6862891440528599253016) (lf 15906349227) (lf 15906349227)) (node (lf 50033618231379) (lf 954858784151928878) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107241) (lf 122609505796144) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161240211) (lf 3309941) (lf 8707773038774536716358) (lf 14161240211)) (node (lf 31339772796967) (lf 927825091357147160) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967255) (lf 9298276008120105762874) (lf 8120967255) (lf 8120967255)) (node (lf 8121131113) (lf 8117197971152999383048) (lf 8121131113) (lf 8121131113))) (node (node (lf 12550627475) (lf 13087801408) (lf 12550627475) (lf 12550627475)) (node (lf 12953559227) (lf 9150449837458353291292) (lf 12953559227) (lf 12953559227)) (node (lf 1135030266232520916) (lf 131956428636256) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056863) (lf 882808890453360652) (lf 1056863) (lf 1056863))) (node (node (lf 2214797329) (lf 79169937801232) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 954865381221548072) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196222757368004648) (lf 8855446079352376918102) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522833) (lf 945863685028069414) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597587) (lf 3424553) (lf 990889780730806320) (lf 1597587)) (node (lf 30239724216359) (lf 105562780467216) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806791) (lf 113254932774952) (lf 61028331806791) (lf 61028331806791)) (node (lf 15772246187) (lf 107761267105800) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3211609) (lf 8560199078488010473528) (lf 9731956871)) (node (lf 26941189333009) (lf 1134990677302902808) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929188018558074372242) (lf 9150449851752004452406) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 108864806051910) (lf 16443662515) (lf 16443662515))) (node (node (lf 954848893111279762) (lf 963877532305375248) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1515577) (lf 8855401009271242670104) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 9298086860234290741312) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 6936777487219280986120) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 136347495530563) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 7896134290838605381660) (lf 1564859) (lf 1564859)) (node (lf 141302345474257) (lf 1117010363385823308) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445859000902036996286) (lf 828743699055116308) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355901063) (lf 3326259) (lf 1062952873400696880) (lf 13355901063)) (node (lf 31339370061863) (lf 136349106503696) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125297806) (lf 1117015860944044072) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 1004413777510744084) (lf 1957999) (lf 1957999))) (node (node (lf 82208726765350394861289480) (lf 3490145) (lf 1062957276816310332) (lf 82208726765350394861289480)) (node (lf 11289920815357025861650) (lf 8855256894083166552088) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470319301) (lf 9298167919530025418806) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 127558315704424) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910037) (lf 107212853313564) (lf 1677910037) (lf 1677910037)) (node (lf 16711622839) (lf 1008892084880736284) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 14362001484) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 936856483760046088) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615890572) (lf 1117012567442522202) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 8855446047466539712540) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 8043744299713359953998) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 909834886801080340) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10201669766) (lf 3408193) (lf 1098999263142838320) (lf 10201669766)) (node (lf 12550791339) (lf 8265105194513416765456) (lf 12550791339) (lf 12550791339)) (node (lf 12396716473473078771728) (lf 8855301942174068244526) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856946281) (lf 122608701227050) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936836693155233928) (lf 3309933) (lf 1044949475913433168) (lf 936836693155233928)) (node (lf 16443138197) (lf 8855301930079440338968) (lf 16443138197) (lf 16443138197)) (node (lf 135804116164807) (lf 136351925076026) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 1062964968028889170) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302635278484) (lf 1080971124630487086) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9224227824150620029098) (lf 102265050841116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105180088500219139439820828) (lf 131955623329876) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139104664527069) (lf 107761535156236) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826971) (lf 9150269686876188377104) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 837769590141796392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 8265123246295321624660) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 1098969576328527910) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1155085) (lf 3293515) (lf 1098986073164251186) (lf 1155085)) (node (lf 1941645) (lf 7822122132363240767512) (lf 1941645) (lf 1941645)) (node (lf 102158438020456222141603906) (lf 8855392014166615818286) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507057856721) (lf 134153237332016) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15944596496403) (lf 3187075) (lf 9003056057440805912656) (lf 15944596496403)) (node (lf 93694038668630720082395158) (lf 1080947480969445400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510256153) (lf 117660629778496) (lf 6510256153) (lf 6510256153)) (node (lf 113643749955258445950943288) (lf 7674512142180183867400) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698373275) (lf 1116999922857476160) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 116558702215196) (lf 12685107357) (lf 12685107357)) (node (lf 1135028616763703452) (lf 138554572243056) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974943) (lf 936856484028481548) (lf 974943) (lf 974943))) (node (node (lf 6509830161) (lf 1080943082922639376) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 12885426216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355549880550) (lf 9298239994716249522262) (lf 136355549880550) (lf 136355549880550)) (node (lf 3277077) (lf 8560226090190170095654) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 882803394908405802) (lf 155653)) (node (lf 15100813469) (lf 783705505100316688) (lf 15100813469) (lf 15100813469)) (node (lf 59928820162635) (lf 1116998268757737512) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742795) (lf 9150666047623862812768) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797112474035109892) (lf 3490127) (lf 8117414170323392626744) (lf 9887797112474035109892)) (node (lf 26941189349391) (lf 783709901133512728) (lf 26941189349391) (lf 26941189349391)) (node (lf 120410953392339) (lf 9150593962542034059310) (lf 120410953392339) (lf 120410953392339)) (node (lf 1085498367919587536) (lf 1062972119552196658) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981046450943836164) (lf 3506557) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 8043708241229526974488) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449786155032) (lf 138551351017536) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 141303956283577) (lf 8560036922513145774088) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569877) (lf 14631329882) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980123837) (lf 136349911810076) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 1117005965339246668) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1098986070614114316) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1105927) (lf 3309867) (lf 945857082320945200) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 8265006115321614434320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 1008919572671741992) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 122608700981260) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222791) (lf 3391835) (lf 8560280143281303289912) (lf 11745222791)) (node (lf 35737416572945) (lf 7895990173451506008088) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852433491) (lf 123157516910646) (lf 7852433491) (lf 7852433491)) (node (lf 16309182643) (lf 122609104093258) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893331) (lf 878307490654584856) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136297) (lf 9150593950447406153752) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 9298113881832055013440) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 7453313342881852227592) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638221) (lf 1135020368882270286) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241712) (lf 7896161312436369653788) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564941984) (lf 1080987063388209228) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 990873288056373268) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 22541666230281) (lf 3277113) (lf 115461874925616) (lf 22541666230281)) (node (lf 57727112241161) (lf 1116971880478769168) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434573) (lf 6863008546213539004462) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194347) (lf 1004423673115541524) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 3260771) (lf 909835989533933638) (lf 79724190736521)) (node (lf 16308986035) (lf 837753098675372056) (lf 16308986035) (lf 16308986035)) (node (lf 134705007206549) (lf 7822284280641524072506) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662549) (lf 134153572876383) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825410069) (lf 1135014318951071772) (lf 3825410069) (lf 3825410069)) (node (lf 136902151184537) (lf 7084333436405832597532) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555767885) (lf 16912449612) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852565098911132447113276) (lf 1098986070345678856) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 778267) (lf 1135043453861691459) (lf 778267) (lf 778267)) (node (lf 14228693186) (lf 819750793317302312) (lf 14228693186) (lf 14228693186)) (node (lf 7315726437) (lf 8855419053356566134862) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 1062957274131955732) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 5033517067) (lf 3547567) (lf 882808893003497522) (lf 5033517067)) (node (lf 15771984011) (lf 9150593946049359642640) (lf 15771984011) (lf 15771984011)) (node (lf 131956429430990) (lf 116559910174766) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129454063665) (lf 122608163455024) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570453523) (lf 3482023) (lf 1098993770953605202) (lf 5570453523)) (node (lf 16443187349) (lf 116558433779736) (lf 16443187349) (lf 16443187349)) (node (lf 999917328870719638) (lf 9150539925943575281722) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 1062977062656868447) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 1116999922186387510) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 9297996768450533867548) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 131955757547606) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131196) (lf 6936804511016068513804) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826959) (lf 7600761199080276983824) (lf 1826959) (lf 1826959)) (node (lf 50033081294923) (lf 1008906378532012072) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266164902) (lf 9298167936022699835476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 8117396146029278461990) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 1044942877098836010) (lf 155659)) (node (lf 12953329809) (lf 9150368766067990708240) (lf 12953329809) (lf 12953329809)) (node (lf 59928551710733) (lf 14227767336) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846266603) (lf 105015709261880) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537279629) (lf 3342673) (lf 909834889216999480) (lf 10537279629)) (node (lf 91277957943849737030778894) (lf 10200875032) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410819158163) (lf 7084387493895012302902) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990771) (lf 1062950674377728056) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418983) (lf 7896161310237346398232) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978123) (lf 1008911876090331200) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812360888) (lf 828737101985349640) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736280084) (lf 16107724912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 963856087936237596) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 1008922871206674508) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 9003056020057410568204) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3522863) (lf 1098979471933243440) (lf 9597689991)) (node (lf 127005338427527) (lf 9664299024) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405666967751) (lf 1117009263874179112) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845590604) (lf 860285395295158292) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1187857) (lf 3277149) (lf 9003074058645175894072) (lf 1187857)) (node (lf 11215908654132681310224) (lf 9297942723055982067736) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7852499029) (lf 1116992771199696950) (lf 7852499029) (lf 7852499029)) (node (lf 68727597867093) (lf 115461875818578) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 954870333587488792) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 783712100156768284) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 9150593972437638709312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 8707691939896383438856) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730837) (lf 1117009268907638868) (lf 121508719730837) (lf 121508719730837)) (node (lf 869299194305118368) (lf 9298113862040845713436) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876645) (lf 1135039055815114828) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 8560090972305744085012) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9740061028098481635332) (lf 3506491) (lf 134153572876336) (lf 9740061028098481635332)) (node (lf 57728185999369) (lf 8043708236831480463376) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434513) (lf 9297996778346138517550) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 107764958674982) (lf 16040943823) (lf 16040943823))) (node (node (lf 114908697043081) (lf 3211625) (lf 936859786321461322) (lf 114908697043081)) (node (lf 1515699) (lf 9150422813661565763608) (lf 1515699) (lf 1515699)) (node (lf 1098995421161226388) (lf 9150449853951027707962) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549845) (lf 1004423676739420234) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715094462613) (lf 116553870016547) (lf 101715094462613) (lf 101715094462613)) (node (lf 33539064422427) (lf 8855220867485170778140) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555702301) (lf 123159127523406) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245757) (lf 6789068428839538032652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319063) (lf 6715299469142098378768) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511682) (lf 95662612267048) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 9298167932724164952142) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 801731996492890150) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13624254603) (lf 3260743) (lf 891820490304831538) (lf 13624254603)) (node (lf 1400973) (lf 702645107438092312) (lf 1400973) (lf 1400973)) (node (lf 1080987069898670224) (lf 131953073193006) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991998988336) (lf 14966882352) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013723795) (lf 3195253) (lf 1062977068562481256) (lf 12013723795)) (node (lf 2007189) (lf 131951596797976) (lf 2007189) (lf 2007189)) (node (lf 6510272597) (lf 9150593969139103825978) (lf 6510272597) (lf 6510272597)) (node (lf 66528440393785) (lf 6789032397843495747592) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537361547) (lf 1008913531397734458) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656265465914) (lf 7822284264148849655836) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 123709890928797) (lf 131956025983066) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872510601273245884) (lf 8117396131735627300876) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 2214830097) (lf 837748699420753936) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233316286277107722) (lf 864793387331960872) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196226605860044900) (lf 8855419057754612645974) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408145) (lf 8560136018197622521894) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 828760191729549360) (lf 1597575)) (node (lf 352291) (lf 7084387473004291375120) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 16107044904) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 115461539487826) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3277139) (lf 1044942878038360120) (lf 5301739535)) (node (lf 1071961176664260750) (lf 1008889885857480728) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 7822284278442500816950) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 990896933999181884) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525703317) (lf 878297594512916496) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 9298113859841822457880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 7896134310629814681664) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410180968632) (lf 1044909887320358920) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 86322065875085) (lf 117660831105100) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 1116978477548535836) (lf 516151) (lf 516151)) (node (lf 8657838173) (lf 981902372551442508) (lf 8657838173) (lf 8657838173)) (node (lf 2023615) (lf 6567806583544469602324) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 945859281344233520) (lf 11208351879)) (node (lf 126455515504774) (lf 119856431841296) (lf 126455515504774) (lf 126455515504774)) (node (lf 131405532684431) (lf 1117012562409111592) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484331) (lf 107762072412180) (lf 16980484331) (lf 16980484331))) (node (node (lf 44531361882121) (lf 3408225) (lf 945863686504464444) (lf 44531361882121)) (node (lf 11289668611578869858322) (lf 819738700165857304) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510330785989) (lf 9150539923744552026166) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724918087124272316500) (lf 122610312052828) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429905047) (lf 1116999920173121560) (lf 14429905047) (lf 14429905047)) (node (lf 11511308765289750265880) (lf 10469310492) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725987057755) (lf 9298276011418640646208) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 8560136001704948105224) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939732) (lf 1117010368419266646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231119008) (lf 9150548916650155622428) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106994141370981130044981282) (lf 8265096221399022469198) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 882808890990231572) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 83572548509830) (lf 3326269) (lf 1044949469739221040) (lf 83572548509830)) (node (lf 10994736881380318601250) (lf 8043735258429244735504) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62128917192721) (lf 7896071250339426730030) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 105014769352746) (lf 16040714415) (lf 16040714415))) (node (node (lf 7674566190327676371080) (lf 3178861) (lf 1062960575888064586) (lf 7674566190327676371080)) (node (lf 16443220147) (lf 7822284261949826400280) (lf 16443220147) (lf 16443220147)) (node (lf 5839151175) (lf 117660227125306) (lf 5839151175) (lf 5839151175)) (node (lf 7986798647) (lf 1062963868517261392) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349897) (lf 13087653934) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124558541550600218) (lf 7822239228152575868956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 117661971955796) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 882796795825274892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269911) (lf 7822104113566684741648) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 1080959575597105192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 8265105231896812109908) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 936839987327270950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624369291) (lf 3195211) (lf 990899682107162674) (lf 13624369291)) (node (lf 15906201741) (lf 7084252369413516525592) (lf 15906201741) (lf 15906201741)) (node (lf 63228026200147) (lf 1008901980485681198) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507192107217) (lf 115461539381296) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161436819) (lf 3252619) (lf 8117504252211544850506) (lf 14161436819)) (node (lf 31339772698647) (lf 954846689524023320) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272537) (lf 12885524544) (lf 6510272537) (lf 6510272537)) (node (lf 66528306077753) (lf 666607514862911496) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111123) (lf 1080969471201902627) (lf 14698111123) (lf 14698111123)) (node (lf 1548475) (lf 9298023790048298139676) (lf 1548475) (lf 1548475)) (node (lf 1008927827197329564) (lf 136354475212896) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007727) (lf 7674692288364302270476) (lf 1007727) (lf 1007727))) (node (node (lf 4362346521) (lf 927820693310341136) (lf 4362346521) (lf 4362346521)) (node (lf 129206509461643) (lf 1008908577555300392) (lf 129206509461643) (lf 129206509461643)) (node (lf 13282196226605860044840) (lf 9150593984532266614870) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178773) (lf 1044942876830400550) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 106662426919046) (lf 3162411) (lf 846777889042399280) (lf 106662426919046)) (node (lf 30239321546759) (lf 864770298393133072) (lf 30239321546759) (lf 30239321546759)) (node (lf 61028197556295) (lf 123151745384488) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 122608700948488) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 3227993) (lf 8707773031077955321912) (lf 11745239183)) (node (lf 62125695688745) (lf 6715398552731947221016) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929206032956583854226) (lf 9298023804341949300790) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 108864805265478) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 9150548914451132366872) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 7896161332227578953792) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 882803392626704392) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 136352529055820) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 8043708243428550230044) (lf 1564855) (lf 1564855)) (node (lf 123709890896033) (lf 1135024762163740748) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105473) (lf 846758097833033748) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 1098981670956531760) (lf 13356032135)) (node (lf 26940786663433) (lf 138548129792016) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125265038) (lf 1135030259721961512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 936830092729516052) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907429028706310520840) (lf 3514795) (lf 1098986073835339836) (lf 82209907429028706310520840)) (node (lf 12550856883) (lf 9150404799263056248856) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 9298276005921082507318) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320661) (lf 129755526979692) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31337759301641) (lf 963877533110681628) (lf 31337759301641) (lf 31337759301641)) (node (lf 136901614297241) (lf 1080949679992406044) (lf 136901614297241) (lf 136901614297241)) (node (lf 51133398294557) (lf 14630469708) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 945863683014803464) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 1135026965952036954) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 9150593952646429409308) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 8265105228598277226574) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 936856484565352468) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10201727113) (lf 3440961) (lf 1062977062656868400) (lf 10201727113)) (node (lf 11745452171) (lf 8855401004873196158992) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353743) (lf 9150449847353957941294) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 1062972119015325738) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936836693155217544) (lf 3342701) (lf 1062963874422947920) (lf 936836693155217544)) (node (lf 1548473) (lf 9150449835259330035736) (lf 1548473) (lf 1548473)) (node (lf 118211661586583) (lf 138550948364346) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 1099000918718709842) (lf 16712130775) (lf 16712130775))) (node (node (lf 828746454143238280) (lf 878307492667850806) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150620029082) (lf 7822257242551085383708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983196) (lf 136353669906516) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139104664527037) (lf 936825693676109836) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1237135) (lf 702640709391581200) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 864791188308672552) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 9150566961834990714964) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 882803394639970342) (lf 3293449) (lf 3293449)))) (node (node (node (lf 15944059559947) (lf 3342667) (lf 8707809056576439468082) (lf 15944059559947)) (node (lf 15906349197) (lf 8264843990133075312664) (lf 15906349197) (lf 15906349197)) (node (lf 102157552558725185994768402) (lf 8265105211006091182126) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419347153) (lf 134155384815664) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 1116976278525280280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120868889) (lf 119859653066816) (lf 8120868889) (lf 8120868889)) (node (lf 136905775554793) (lf 8117233999950018412552) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043618171440365453450) (lf 1597516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 117658213859356) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232471708) (lf 138555109113976) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 115457138689183988937637950) (lf 945863683283238924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6510092321) (lf 1116971880478474256) (lf 6510092321) (lf 6510092321)) (node (lf 1053955576127045770) (lf 105558217064488) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355549880550) (lf 9298276023513268551766) (lf 136355549880550) (lf 136355549880550)) (node (lf 3293461) (lf 828755793683021866) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 882808892466626602) (lf 286725)) (node (lf 10805780625) (lf 7822203192758487072784) (lf 10805780625) (lf 10805780625)) (node (lf 44535388921869) (lf 1135012667535654952) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742763) (lf 9298240000213807661152) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 3178833) (lf 8560136028093227171896) (lf 86321394720907)) (node (lf 91277957943850287122169894) (lf 819738698689347608) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 133605092925651) (lf 9298167915131978907694) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837136) (lf 107764958822456) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981046451145187332) (lf 3539325) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 101717107957911) (lf 8265069170114444247064) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956272664) (lf 927847081589702720) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 136905641238713) (lf 765686706665242632) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569869) (lf 15033983072) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 138548935098396) (lf 139101174472861) (lf 139101174472861)) (node (lf 778319) (lf 1135020364117164108) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 7453376395475658784780) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 990893079265738800) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 8855301925681393827856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858300615) (lf 1117005965339246632) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314408036) (lf 1004393986301149204) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3490139) (lf 8707854095871248138296) (lf 13892706439)) (node (lf 62126769446953) (lf 8264925054926368129048) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933397) (lf 131953610063926) (lf 5704933397) (lf 5704933397)) (node (lf 9224480056519836713138) (lf 114362364190800) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893319) (lf 13087473688) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 9150666008041444212760) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 8265105220901695832128) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 7674674271766769500168) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682637) (lf 963886881576763476) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 8043735265026314502172) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005126304) (lf 1117015860944044108) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658034801) (lf 1044916484390125588) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 79790579942186610048679940) (lf 3326265) (lf 120959433146416) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 1134986279256686608) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523155985) (lf 7084369475098456277038) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194343) (lf 1062930883168428052) (lf 16175194343) (lf 16175194343))) (node (node (lf 114908697059469) (lf 3309923) (lf 936857587298205766) (lf 114908697059469)) (node (lf 102816619585683) (lf 7822257240352062128152) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 8043645209526441345082) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 134155385471092) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3825410057) (lf 107214061027368) (lf 3825410057) (lf 3825410057)) (node (lf 1116998273120780440) (lf 95667980976156) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 68725987057749) (lf 116562057658446) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792886373586534460) (lf 9002947931467330224136) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 188431) (lf 5756068777307456864272) (lf 188431) (lf 188431)) (node (lf 1614018) (lf 837765192095219752) (lf 1614018) (lf 1614018)) (node (lf 7852597349) (lf 9150566958536455831630) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 1098986071150985236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3162439) (lf 7748479285549995622450) (lf 9597722763)) (node (lf 129204361715851) (lf 9298167898639304491024) (lf 129204361715851) (lf 129204361715851)) (node (lf 123159329751184) (lf 117659421818926) (lf 123159329751184) (lf 123159329751184)) (node (lf 111225898279995991999184976) (lf 13153853488) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10134659219) (lf 3506545) (lf 1044956072983199836) (lf 10134659219)) (node (lf 1548437) (lf 117657945423896) (lf 1548437) (lf 1548437)) (node (lf 1108007568553951382) (lf 9298113878533520130106) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 1099008066416705644) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 13087752250) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 105563585773596) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 136353804124246) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345000124) (lf 882806691430072332) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627507527822) (lf 7822122127965194256400) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 1080963973643681832) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 9298239993616737894484) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 8560118003799113007142) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 1062957275608350762) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 9297942718657935556624) (lf 15100813457) (lf 15100813457)) (node (lf 59929625501773) (lf 14362001448) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726091) (lf 105015977697340) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771571798154) (lf 3162451) (lf 936856486981271608) (lf 85771571798154)) (node (lf 96218744414351) (lf 83567984312344) (lf 96218744414351) (lf 96218744414351)) (node (lf 133604958691475) (lf 9150422830154240180278) (lf 133604958691475) (lf 133604958691475)) (node (lf 7852679251) (lf 107764958855228) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312403) (lf 3506559) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 8265096191712208519192) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 1080969471202000960) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284664) (lf 846751500763267080) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663781805736280076) (lf 16644595832) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 981870486714155036) (lf 16980091037) (lf 16980091037)) (node (lf 1827023) (lf 1080980466318344268) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 747678905225494548) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 107764756480048) (lf 10134560903)) (node (lf 127005875298439) (lf 113259361976336) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912858267791) (lf 1135023662652096552) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314358860) (lf 1004403881905946644) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 44531361898509) (lf 3293533) (lf 891820490975920188) (lf 44531361898509)) (node (lf 11216124835161333678120) (lf 6863008534118911098904) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241820693) (lf 7896134305132256542774) (lf 6241820693) (lf 6241820693)) (node (lf 68727329300565) (lf 115461875032146) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 819740897712603164) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 9298167925027583557696) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 882808890184925192) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 981902379597906006) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151800) (lf 8043744272225569259548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1135043453861691468) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 6936804515414115024916) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740061028098951421958) (lf 3522875) (lf 990902974870536240) (lf 9740061028098951421958)) (node (lf 89464347826477860678582280) (lf 9150512881256066826256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 62128917192781) (lf 105564793733166) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 107763280371750) (lf 16040943791) (lf 16040943791))) (node (node (lf 114909770817677) (lf 3228009) (lf 945866985576218698) (lf 114909770817677)) (node (lf 12416606357) (lf 9297996766251510611992) (lf 12416606357) (lf 12416606357)) (node (lf 9003002017000365523092) (lf 9298023806540972556346) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982863572) (lf 1062960575552520266) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 101715094462601) (lf 116553870237736) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624059232299) (lf 9297942725255005323292) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057693) (lf 131955220676686) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 882786900220477452) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319055) (lf 7084234350616960499728) (lf 1319055) (lf 1319055)) (node (lf 12027664488512300269574) (lf 954858784151683112) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 9150666037728258162766) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 828753594659766310) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476787339) (lf 3293511) (lf 909834888814346290) (lf 11476787339)) (node (lf 1941675) (lf 6420169582758764707864) (lf 1941675) (lf 1941675)) (node (lf 131956429430928) (lf 136351119769646) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225898279995991730552880) (lf 108864469516336) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161207443) (lf 3228021) (lf 1099005865581510760) (lf 14161207443)) (node (lf 1098981675520901268) (lf 136349643374616) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8120885333) (lf 9298167921729048674362) (lf 8120885333) (lf 8120885333)) (node (lf 66528440295481) (lf 6936606350433440595976) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550643867) (lf 1116999922454822970) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656064114716) (lf 8265006121918684200988) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103322218653) (lf 136354072559706) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 8560117989505461846028) (lf 1056891) (lf 1056891))) (node (node (lf 4362346525) (lf 864770297587630096) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 12482723880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820840) (lf 9150566962934502342742) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457297) (lf 909834888009039910) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 846774590507466800) (lf 1204363)) (node (lf 417827) (lf 102264245534736) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 16643981352) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 120959097626716) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3342675) (lf 1062957276547874872) (lf 5301985295)) (node (lf 1071961176664227982) (lf 1080947480969150488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056162730178) (lf 8265006136212335362102) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846332147) (lf 990895278490615868) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295441557) (lf 13087408144) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 8043744270026546003992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 8043708263219759530048) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 1062924286098276360) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 123158389325900) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 1134992876326453276) (lf 516143) (lf 516143)) (node (lf 6510321697) (lf 1008923970718318668) (lf 6510321697) (lf 6510321697)) (node (lf 1958111) (lf 882798995385434132) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 990895278289027120) (lf 13355835527)) (node (lf 126456052375686) (lf 123154966773776) (lf 126456052375686) (lf 126456052375686)) (node (lf 8781650092566125297862) (lf 1135026961187029032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517101) (lf 122608701046804) (lf 16980517101) (lf 16980517101))) (node (node (lf 44533509398541) (lf 3440993) (lf 990899682778251324) (lf 44533509398541)) (node (lf 11289920815357227327522) (lf 7822239225953552613400) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134705007206611) (lf 8265105215404137693238) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936101522781798484) (lf 127556503724136) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7896026202252887867526) (lf 878304192388087836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 85767007567900) (lf 12953526455) (lf 12953526455)) (node (lf 53332555816989) (lf 13825065036) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 9002857859474782650376) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939724) (lf 1008926169741606947) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 8265123215508996046876) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 8855392031758801862734) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 7674692292762348781588) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 83572548509830) (lf 3350935) (lf 1044956066809086000) (lf 83572548509830)) (node (lf 10994736874783047434250) (lf 8855391997673941401616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473473078771788) (lf 8043645202929371578414) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8855513644349823500462) (lf 107764958707754) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 936828446616682632) (lf 3244397) (lf 1098989372907094090) (lf 936828446616682632)) (node (lf 1466517) (lf 7896071238244798824472) (lf 1466517) (lf 1466517)) (node (lf 7986667591) (lf 119859250413626) (lf 7986667591) (lf 7986667591)) (node (lf 7986667575) (lf 990907373118521426) (lf 7986667575) (lf 7986667575))) (node (node (lf 6789122479188201341064) (lf 963877534318641198) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109995) (lf 8264961085922410414108) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718491165) (lf 119860995244116) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653533) (lf 828739301008605196) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269903) (lf 7895891089861657165840) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 1116988373152940072) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 8855401042256591503444) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 990883183661023270) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13624500363) (lf 3244363) (lf 1044942877635706930) (lf 13624500363)) (node (lf 1548429) (lf 85772107743256) (lf 1548429) (lf 1548429)) (node (lf 63228026216531) (lf 1080959575597350958) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192074449) (lf 120959097602096) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 8707809069770579001418) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 963853888912982040) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120885273) (lf 113262583201856) (lf 8120885273) (lf 8120885273)) (node (lf 8121131065) (lf 6936642379230459625480) (lf 8121131065) (lf 8121131065))) (node (node (lf 12550627467) (lf 1080969471201927232) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 10469605404) (lf 12685107357) (lf 12685107357)) (node (lf 9298167940976811344028) (lf 138553498501216) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1007711) (lf 891820487754694668) (lf 1007711) (lf 1007711))) (node (node (lf 6509830169) (lf 954842291477217296) (lf 6509830169) (lf 6509830169)) (node (lf 129207314768011) (lf 1080966172666970152) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282196226605860028456) (lf 9298167937122211463254) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195157) (lf 1062957275339915302) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 872488965) (lf 3195179) (lf 107764488011824) (lf 872488965)) (node (lf 30239724199943) (lf 7822284257551779889168) (lf 30239724199943) (lf 30239724199943)) (node (lf 43435743043599) (lf 131948912148520) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 1004423672310235144) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3277145) (lf 8560226100085774745656) (lf 13892722831)) (node (lf 35737416622097) (lf 7084333434206809341976) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206034056095482002) (lf 12214435894) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 122608835657798) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 878287699444989976) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 9298122867041077215256) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733373595) (lf 8265096213702441074752) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 8707664918298619166728) (lf 16980599027) (lf 16980599027))) (node (node (lf 88521223348365) (lf 138551552344140) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 8265069172313467502620) (lf 1564847) (lf 1564847)) (node (lf 141302345474209) (lf 1008926169741606988) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067577) (lf 107762072027156) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 108864805060656) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 954842291477512208) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092016033906830) (lf 1117024657037197352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 945837291984273428) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907429036952849072140) (lf 3539297) (lf 8117504244514963456060) (lf 82209907429036952849072140)) (node (lf 12282388627) (lf 9297978751853001097240) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319253) (lf 105565599039546) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114419) (lf 129755526299743) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910025) (lf 981891931620196380) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 1116978477548240924) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605901) (lf 15033172044) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658419772) (lf 990899679288590344) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270351) (lf 1117015865977405536) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 9298167905236374257692) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 8855401038958056620110) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 945863683820109844) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1138699) (lf 3473729) (lf 1099005860212703280) (lf 1138699)) (node (lf 15772016811) (lf 9150548910053085855760) (lf 15772016811) (lf 15772016811)) (node (lf 123709085573265) (lf 9298023799943902789678) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695761) (lf 105015306240048) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 3285391) (lf 990907379896516690) (lf 1204243)) (node (lf 16443220153) (lf 9298023787849274884120) (lf 16443220153) (lf 16443220153)) (node (lf 135804116164759) (lf 1080966172667117626) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130743) (lf 1062970465587028060) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302635278472) (lf 13087719478) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150619963546) (lf 8264979100320919928860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890978005) (lf 138552693194836) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664395965) (lf 990868890009862156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564823) (lf 6862891436130552741904) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 12214255656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 9298140914424935563348) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 6936804525309719674918) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42333143965709) (lf 3359055) (lf 8707908135768241799218) (lf 42333143965709)) (node (lf 129754989936780) (lf 8855139800492854706200) (lf 129754989936780) (lf 129754989936780)) (node (lf 102158438002440724053245970) (lf 8855401021365870575662) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419314385) (lf 107764958773298) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182728842672787832836) (lf 3375485) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 1134990677303197720) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967193) (lf 123158187999296) (lf 8120967193) (lf 8120967193)) (node (lf 136905775554745) (lf 747672308155727880) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 13826023502) (lf 1286173) (lf 1286173)) (node (lf 1581245) (lf 119857237147676) (lf 1581245) (lf 1581245)) (node (lf 1826911) (lf 954876376337989708) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 990899679557025804) (lf 2105595) (lf 2105595))) (node (node (lf 10805813401) (lf 1134986279256391696) (lf 10805813401) (lf 10805813401)) (node (lf 1053962173196812426) (lf 954868679756480552) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16108036326) (lf 8855446081551400173658) (lf 16108036326) (lf 16108036326)) (node (lf 3424537) (lf 846770192460939306) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p37812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d7a922c4a509623efa900d24524022a3418f8bdea4030ca4900524595a232441918bfa89370f0c24d4ff39fe612ac7c85243873e027489e524183de0d9491fc165031948f60bc809903cd48ee0f888bf031a20164328804a473081c0ab52378e4a0d6a91ac5d90c013cce27e84f909de2c625eec6470c8a170a558c39d02520c42543cab117ba2a2c1908a8697bb0cb41938bdc95630cbc192832b15613bf604681b89de73ccc7798185030e3ba2779cefd03023bca919c5d90bf93cce77b8eef03063cca918cfc7094e43925f4c7810f121d8a24dc6a509352af65f48abca45f0f0c1de84cca45b05b404581b0a4571ed431b8764a453082c0ad449b81ea126a913caef008a28ea4b7c97b06ca25ba912c3c10c36170a911c58904161edc2d2435d87360d72910c1cb03aa055a90fc03100a9487610585a49937181c03085b504ae2324413c857104d2fa664d8329063e2fa264dcc050646326a90dca81167e0c8c5ac4abd957a2a6418e8adca43303ac24e5217a42248560188236a427162c2c68496a42317842ee879aa41f096c1ad42b9842e0ae2906c1ff02ad33965d58ce506ca348a905c3c301d6126a904c72506b9481e6888b9506ca33828b9c7b522e548163dc83b0a4070f0c24d520195660c7456851ff8c6a170a8fec5cd005217cc02691fb91a61f7645887dca3f30c5c094813100b547de2ec823290e70e641048383076120a64398828a3eb024c145435f87360d7a8f9c39b0e4a0d7a8f8c201011a036214bc39f052d47be1cc82030759094e10a806104a547b614991eb8ca6193c2e151e9842a018412c51e789ee13d46ba51e5828e050c7a643b58f8a0ed28f1cf7f1f0610247bc51e18822101c86851dfa3be3c3405a8f56a3bf02dc05c8eec9f373e6c0a18f0ca3bb1e243bf8712a3b71e843a051d98256139a893c3b90c12449c8ea50e9881643a28ebc1cb03aa05628eac21500ca09628e9c1cb03aa057a3fec8b10ff9474619786b4a39f16dc2dc8730a22f178c88b443b8b12117c04f843aa39b0e643e282110761472e3e2821107650a2631f83970546024c14451c9813a03628e3c387238b1ee41d951c38f4a0e9a8e0c5810f5a11542cc51bf841a0eca3b6c08d01161db401a801ca37b172439b862ca3771a4425880e102060ae48dcc0dd0fe946de8cc87b30f3546d61df858f0b1a0f8a8cbc20f232d16a63e285a8a3671c04384879aa363050c25881029067019412b40dd91f620ca06bc0dd039e035a500c29d054e28022d4c589042216a28d7c09f01a905862e186bb0c7105760ae81cd02c146b608b84d0a35703d424f42ff872a0bfa8d4c01f1ef545de1c89176a34f007488f82c90629469603683faa34705c40b683faa343242c414519f8b0216640c5919d916a20064818800a33704ac0af51998e421c7c2e15197813a036a8cac06d07f9461e86e91872199464e30b83f90e4e170a8c8c3990769463e38385fca31b070c05f518b8e4615a43b4518982ce144a8c3c40d1ef5461631f829d0cdd460e31f821b051544ce2c780a92265460603683fea2ff1c9c2458528a2fb0e3c3b5517b8b0207f48bb859922f3218445dc8bd117545de0fe83aaa2eb0e6c39691738c8a1e6a8b8c5890ada16928b7c58b07361cbc3cd516d8d8e1d9a0ddc09d041a034a0dcc1b9039606ea8abc5b522ae18b28b5c3290646324a8b4c5d100560f4a8b3c20702bd459603985bb0b6e09a48b1c17300391f6647e87d8a2c3033402c515f8c961a1a8aec0cd011d1c56392879a8e231c543c08710a2b71cd420a862ca2b3007c20980b50105455e46a88fb1181455639a84b30d6d454e0ff815a91af23d446b51518e6e1ada8a7c6e9026a0c528a6c65908d10f1e00c83c6a29705440a581e6a29319e4339879aa28f12ac0718104a28b1ba409a84e68ff7237c3fd5143839222944818806a2831bf4381879aa27f1924343513d8c960a5a89dc7230a511a2e2c485a88c5f0f0489d43098bb20c24315c039046d16b631785ad0c551a1634287830d1544ee30d807707f944e6396835aa26f03a407381e6a26b20cc47d88eaa267195421d5131873e195414b512f873e0a5287fc58f0caa10fa3b6c195033e022c0f380e721fd1dae3b5877f0ed943fe047801d032a067c87f487b82520ce40ab48198b1e10ea3eac7d5103121be458886e903b21ec40e48e18efa19bc484887392162382433c8fb10e51f263e4886687930ef41e4512d91f62072894c607225144ae2049046a01304ac0f348478faa211a44ac6070c0a40223e7c7cf112923362e683d08f971f2c46648378f9e20da434c7cb10d144a646a862ca24f0fac3e98824a24b21cc43dc8fb11a9204e47e88128793131c1e44291873e0a42421c3bd078d1f4e3e9887a9023204447d8842904320d447a8820a24722e43f7c8e50fdd448609781330039447e098812d00394476093812500390ece1cc83b2a2371c8c0b88528a233024c14f80c0a22f00f411b48ff9092242c47f43a987220ea258ec4fb09f213b458e511589464242889d09308164232888cafd1b4e13d46cd510f82da05c41ff510da11a103484b510b839e075c0db50c1a182198c32f9038a18340ec33290c0a20f441c88191099a7e115451651079a8244166b984511471440e22784451a99440601a90ff8072079a87ec1fd074d) (ReplayFast.packedGroup 6 0xc5a96cc09708494b5e22085a0918b1cbc29646d581120072320c52d0a5612142be43938e3605941c9854f0f4607c42c088b3116a212440088f106aa0d4c0c6818f0e861d048c980610c0e1a44070807f0c52235489680dd1182095c15c86d50c82231296ac20701a54b4e22a82ab25314b460948314a59f0a7c04992cd87524a7c05f52c78c7e0a8496352cb813a4b2612d912ea58f4a8c962d2930cd9201e4008806a5871d0c402c805120d4b0604e91f0a57f073c0ee8158a57b04a418b52bb806208d293ad2750b3146368c6818ea573176411a52b7840a1a2a95ac649013e1a2493e843ca567178c1f052b183ae0352957c1670a864ab638c8512a557215c48252a983fe04540d952a781fa0632952c79109d119c61aa8251225d19ae33887710cd54a8e0f792a18f5e0ea294fc7f110c14a7604e912e8adf15bc946529b813a4a1294cc7b1075245e68bc8598a52f04a40ad529591c619ba949c86311d14a4610785a4a51f083c345528d840a1692945d20f00b14a262cc88e79176239a943c09d04b64a16325912ea507195489752818c860a2a93fc5d9242949f62eb8600a4f7491482652798e32144293bc1dd02bd49d63a1926191e222d2923d1c1224603021dac399076948f6413880ea463080c8c8520f805a00bc0f351f9841246428fac1c9118d1fce05f866d0fe623a28f6c6490879470e0088054a377192434048e58e3223928d8c0950181469e3258292909f213c45f519f80f6035a8c9c7410b921d0a64dc215193546261ce91a6a3070e748fc517b873e47b28b9c217237545b60f8919ea2b749149185155804246c2893c5c922a944662e4915aa1fb0a748c150e9872245ea55ec39b24c128062c492469223162c91e490f881a43a2486c72122e5242e032912692130e5c8fa4903873e483a480ca87157923f61548a0091f70e448e148338c1220ca47ac7c30d0d23962c19188919b0edc46648bd8782464a458c7b322d90ad610b82b487570e441d54255842a095212cc21504b1095e10a825687df0ee41f748a783f244622ccc5810b310f361db83cc87a70edc1e94301872a0c02113c213044d088e1098222844b084c112428b872e0a2a1f5c3b907d50c0e1ca830285fb0e5417e42fb872a0bea146c39705190a1e1cb82868577085c15d42b7842e0ada432c39121f90e9e1c883a6874b0e441d2447f877611fa1e7c3b7079d0f461db83d087ab0edc1ea447b877611ea241c3bb090511f61dd847c8a27160c28944238b0e108a404c8651011218e4328862909f2194427482d90ca20b23f9c8650fe5072645e81c8900722f44014885917a221242bc8bd114d1fc645e87f090ab215c42a47e990ae1fa23efc8570fbd20ee42b883a801f22c400748af916222ba450c8b111411f9e45887e691c72394471488391ca220a478c9031201229648188a49097240c42548c592162312451c90b114521fe485887e9093242c424483d921620f246fc8df11e122b646f88ac913f237c44f485391be214a422c8df108922ae47a88aa911723d4445487791ea21da418c8f510611f9647a87e4913723f444d488991fa2222417c8fd105d230647d88c08f8f23ec3e3488f91f6223a3bec9110ef92326486877c918f243c3be48c592121df22dac8c50b69230e46185b4918323042da480f919216d2406c8c70b69072640681c89017202c0e44809901e07223e8c8090391003e3e8800e8f9b1f3400747c78f8e003a939c4c307890d461c9835086a70e4c1a9435587260d5228ac5830a2914462c185108843161c21044258b0e10921f6c3b907d90fa61dc83e889030eec2405237873648da89dc58b227548161cc9204876b08441da521d8b1248728ecc58d23b148261cd9208a4330f0c90c4873867e21ca8e0c1fb238145de3d89176a3ab18248ea51a38782468a8d2c3c1234946ae35291aaa3030f048c05171840a45c28cac3c1232945a61db9168a2ff162c8bf513d873e44f289cc39b2271446e2b4911a85270e7c149443f8b1e10fa292c58b0a490f161de83c488030f0420043fb87820fea1fcc3c107f110e62c78438886f163c21b443d8b1e10f2189c39d06250c5e1ce831686330e7418c44978786125a1b0c39b06c10d6e1cd835a86b30e6c1ac449f8786127a24cc3c309310f861df83e089d7163427544e98b1a13a2273c58d09cd0c461ce8310862b0e7418a43e3877e0f8a1efc3bf07bd0f6e1df83da87bb0efc1ee43fd87820ff21ffc3c107fd12761e1849c89c7163427144e58b1a13921d7c399075d0ec61cc83b0875b0e641d645a58b121692296c58b0a5914a62c585288a4f162c293452b8b1614aa887c3c1221d168e2c485a28b4316242d045a78b12169a927c3bf249d49c619e9248a4270f0c90951c78406471a8a2c58d2289453e1ce914ea4df192c344526d81c20ae48dc810491ef23ac35a47ff91ee1ffa14ac231046e177414a526b8522029404e8054900f201c0e4481b91ee206a41fc8f7107d49a601a81e6a4cf44d415c5265a0561cdc81652638c961a0a930c25b06b1497e0228f0ca4bb081c06d525b82de06c292cc0451e1d3fce7f98ff8a4af08241d952558ffa23ca929c035249608d2928c6310b85493e01e85e307c54936392871f0595492e05280a1003949261ce86df02520c52923c56b0b493d7e7d290370302)) (q (ReplayFast.packedGroup 6 0x60472b834b14e51f4641f87d0a8bb16dc31c545b8d9e51662de8638a8af0a8c9bc8829121132d618e8cb4a8ab183c8ca54538eb61b3aa28c517092d513e014804ca89b1a6407584bf24050f4643783d107f9511e1cd839d073e08c41198013288d0f4620b83d0a8970e6c1cf8ecf8c3601dc13448cd8b9a0edc3e488c1119a1824303841707fa3b3a9d7d44b1b2e4ebc57b544b89a6444427984f715f151262db83fca88f16e4165542781c211fc92a915488ff171ca1343d387a611fca22c7cf10d9510e27a8e00a8831ec429990e8a87f050c026543d882e02b48a654278d22509a9c4d3891a9a111c51b543b873a0e7ca1cc5e3007a08e2a1bc3f907f616dc0088238a86b183c8c0543380ae50c6008808ea85f109c31743cd8b9a0f32a16c517230150ae01983e0a853019430483eca84f1bcc25886b4a84b1a64367542389820f12a10c0f50d4a0b2aa0fc60f0c71507646b8626a837118406d54198d220384a0c82b9107203743fe88eb02060cb435a541986420c7ca0b51d18d220384a0c82b9107203743fe88eb23a2040aa0cc323064a505e08192550d6950563fd80fea8271d9439b8c06a8231714a07c6610c5139364218e4ca81b0184042540b869647a630391e8a8131e1c3ca8712a80f175c1f054058d26039423f54038f0e1e5438754018d221ad29ffc69924314ff63c387950e154fee1a193f9822e056a9fbc39d073e4fd60188230a6f318fc9bc533188ba4cc28f6c46123d920f641e8858a7e71ebc0fc82ab25991a8e2dc83df092a13aa34fc6a30d3d4fc638d8742a6b70074925935aa7df01fc0f6818e8d831b048f553ed8f061a2a9f5c20f08c64cc29f4c1cf10314f9e3e387f502054f960ea852ca633025c98c53e3825605629f0c7810f221a0a9efc20907594f760bd872f0a514f6e3d986c70e1d4f663de870ea7af026404d801ca7ab15b49e9c7bd251905b60b6816b27a3014c00e53cfa53e0eaa9e6c1650e360d4a9e5c37d23e54d961089364a72f1b9c18c50f58a660f9422190f48daf1b5c09183008377083404e81bb272e44ba9e4c54f031d06ee13681baa77708349dd5261a4c21d1a9e3c3410f7e4642961c36925854f161bf932aa6eb0da49ba53c3a23e007415f8314a72f1e0c9cb53c1a24213a29dfc5430a7a37929dec327023e1b4c18053bb86fe0eb29dcc4b70a594ede27b84fd1ba9479e57591e71ac54e769ce8aeea76b04d427553b3a732359c27f8ae6a73313cc27a8aee837706ec9cc809d0f060a5c018820d06fe0eb419f805aa76305ac0d850d1a3c6243c86853af89fe44429d6c0f301de079a9d5c48d0af14ea62a5854d0a662ee29d3c48509c54e969d2854b0a9e29e29d2caff0a9a2a0a9d1c43f08c94e8608c81b0a73f13ec6ae539d89f22b92169d2d102520b4c0ad539b8a9615342a28baca73308349cbc37f07654e56008805aa38b0e0c8e2539382de0ddc0d85391840a15b42d1538f8ac6169a9c6c7290e5a170a532ca651c0a29a42258dce94cb299422a844d1b9529965328449149d4e2e32a80a908790d561aa884b9096216a9c4c44308a228ba9c3d3871c0a440c6d35387a70e36ac2218dcea70f113c6a15385a70a2994534844f14894e169c2845108aa36aa9c2ce0508a6369a999c1ed0f4201fc999518d83da1fc4401918ca247448c05f5383814a08a414b410d821a0072405c80b017d4e0624284e6844f009c113536b8caa4daa9bfc7c50b494df60f8844f25f94dee38c8742a6f30a8c3365377909a06329bac62525854dce9b98bbd0aae369a9b9c54f0a962e52441c88311714dc609a84e8a4eb1e8c93a536fa4960a5a9b6c3c30782149a9b5c0a9052d4da60b781b4a6cf05d40f353658f8a169a9b1c77f0f0614ac9b0c1d710314d7e402818e909b200c42652c382ca1c6c961818ea6bb20143a0535b84ba44ba97ac48522890dce1b992f4a6b3096c941c0a925054d5e0078824a6ab192c897827522bd4bbe10292eea6a71cb4131835ea6a3483c00e534fa41e01529a6c1d701b54d2e2ef83e0a69318dc343534782e2158c0db529983fa4a629a2c09901b14d0e0bd835ca683083c3db868aa67f12fc89d533d914a22d299dc3a92673063c99bc80310c14cd604a80bea66718943f953318f821a2a97ad2fb04b60ecc0e581cf25e94cbe3c592c8a65b080400e816b021206c2995c7c3237d15be3db856ea5e30594978532982d605b400e5327825613a2978c36925e1471610691c4a64b05c40db480b8fde202a440c8a511014c8e3c087890ed14c863f488dca63f1edc3928768a63b1b843cd531b87ca4c6632184228d3f1a7c3cd531784064c563e183b2a627443c21f52f782de4bda988d04708164102987c61904d14c36396835ea61707fc0af5309890a14a43c484e6a60f1c8c2b087688fe7024c31f87f2a60b096c96481d723e54c0e0b28365031d4c061b587a507510e4e0f692fd06d20e4a97fc093053e02fa97ec54f0f46166297dc25b0efe1e0c1af81d725914be645c88e30fde22cc8d082a9012618fc8c28909048a030297bc25b25eb4b24979c78b06bd4bc638d8354a5df1f042d350098b1a4022976c7a525d14bae3e18688a5d30ea4973c74325cb23c442d467182120072048c091038619c2971c1c325994b860ee8156a5bf15842d252dd8e3a0f9428952dba23e) (q (ReplayFast.packedGroup 6 0x16542e683c51d49173675d85c50b12162c302840d0b9a1fa446e862d237a503c39994ab1cc9173620680630b12162c2cbc08502fe15d22cac04d083a130c2ca86051d491656026841d09863a943c986a90f0a013420e870b09861e5c30f86831d7613641dc840d0b8a3ac41f38e6d0d1e1bcca07866111aa270c460450f94ae298c2398a5c8a1b06b42c4858b098a5312285c2f31ca1136625c94b0883b210c71b404d80f6074c0ed8e2f009a391471d81b3083911e62c6858f0b9e1734713924f1c7110762058e4b1d761e142c487930e161bcc26c8b950a6e369a1e9cb850a6e35d2026ce2f07a6013420e8479081653243c287930b161c2c286850f0a16128c6ee450f9dba12b46c8450d8b12163426c91111b4e045429b8b9489b3162c6d0447987a638bc026841d0816532475d86f30b12162c76e850b1b3e16342c584f31b29107675d8ed108f21bcc20e44798f0a1e4c385441d9da2532476584a90b1216342c58d6f1aea359c6ae93990a6e04545c243e78b1a163c2e785cd1ca2493c74f404d87a638bc75d87850f261c2c7528ec7095a1bcc026841d1ca20f9c72881e10b1216343c9858b1bba37bc70089bb099213d48d58b231d060c640a98cb905e63a2a1f3c5cf04261bcc25685c70772142c75894b111960f9c346841e883b3b1c3798e110b1a163c927841d1d3d107e46088f6883b16242c6857f0b16163c20e404d9d763b1c37984ad1c221e4c3c2870b0b1216342bf858b0b1e387400f804d1ca2493c74f841d9aa235d46b78d67083e10742cb85950a1e143426c84d723e9013676386f30b8e173c12280270be6234c46887dd11be0134a6b84790991372e0a98b078062016a1f3c5890b1a163c1f38dcb1b8214dc27a8ba3022a2c1a465c58d0b1652ca23cc58d0b1603ac24f868d0d690f4e7178ebb1d9a3b8c031948907a63ad475d8ee30b8e1e143c994c91db21c2c379921b077216242c6858b0b1e536426a8ec9249e53447298e1f0426009c12285f31196234c3e387dd08f2510c02654d98b1a162c2c78def1b820f946cd43d38942486c0008005003e3ad470f94c929a23b64764868f09aa0f4aa44c3c51d69486e2c6858f0b9e1734729924f1d9138be717921b07923ad4a448ea49c6316242c5853d1c615226205921300f61e342c481d303b6162c758850b2912367c2a385491b462e3c1c781b6a437484c03d81d303b6162c7228e3b03663904285921b09462e9a90dce3b1c8a484c720850b08161e34a4485890b1638c62a48d9e9c5f01ec75d81d303b60bb472281b30d9607840e9879305d20b641718e311c5e0c540c3815b0df2486aa6bd4d70b1216346ec84f51bc5535e2c4858d276f13fc9db54d59aaa13d46ac54d389fe3702a68c58d0b1e4ceaa67c75b0b12162c2628572a99b044c2bb54cb90861332a64c4bd2961531e2de849e8803162c2c780770c361002a62c75f0aed2c1e2c4858f160e13cc58454bd855652f239fd2e50e7d530e2c6858b2959530608192550d6d52fe08c81b4a97752ec2cc4ebb90863aeaa5ec7af0c7a07e42269295a52a0eaaa5dc8e70cdd52e63d783a4a52b4a5442f54b7a5ca1d02a5ac283044952ce075849ea96316342c594aea4271a6490954af81d61262a56c3c3235552ae0d68576a953162c2c794a78c1e0fe299dc03307b94b8e2ab845300fe07b43d0836b05564b8c99d54a5975a14d45d354a38e5e05ec1af54a186d60da456052e98f4a1c649745311a6223d6aa4fc209068a4642959c03d256552761bc9208a9371eec38947158f6a1c52a4cc0e10d22040c8dcd1b905754ac60e592b0a92f00ac11254958bfe180432491b2a9270aec41091e8a923175c1ef548fa88a11eaa44c4710a5e5222a46c6f30a01522e3918524a9131494285840b1b15521e30783fca90b16dc11a54838c360ffaa1ec605081a0fac8a3943d0c515206059914780c6103404143eb80c618141f5480fa8ca060447987fd228d089e2e782268fab1f5440743eb881a0faaa3fc6251ab54ed637493b4a8fb09840bb8358a8f7145c90c54798f621662a3bc1ef267551d60728693090133ae00682ba91f3218c47c4b6599d633bc29b8b64a8e70aec41d880ea8e30374428546f90c60eaaa36c7ab075551ae2de86cea8c30b3474382d11c423a3c1368e571cd20e8c1e8823b073e0e64a305469802e023aa33c52d0af1519625591518d1e4542157c283055d518e37a86b4a8c30a0c5e4545f884e11a288cc6072231511e70c801f1c4117c62e685f0a81b20943f3940c9c9b1a6490143d19c9a0e741cf91f707a150ee0d5808e919b01840318e5728963a821e8c8431c9a0e6c1cf839d046616dc118801104d2172c0129447119a517ca1d8e9b1d0e39fc72b83b705c20b8c16e82171c663b0c74780e10d220d2c8fe82bb1d420f4441c523d85c205628fec609247a4752466ceb727ee3864126943b1d3600a42e6945f07360e741cf82310466511c00885b71cfe09a410b8e5728c2518c2f991fd1196008400f8e331c420bb413d8ec30d222332a31c31b03be07441ce83990dea2a1c76182ed02ad518618d8787073a1e541cc81390282240471982ed0e19517e75b93f703be0e6c0e881d9073a0e7c2e285c71d7a3b0c70c823104660bb4a23827b002216dc17182e91c66055c73f8e21036209a47438e8f0282) (ReplayFast.packedGroup 6 0x13d46195519806610e240bc817292d545e0e58528aa2b13f46ad55138402392aa88c5710ecd543e2b584d0aa1b04bc24e550b823e0bfaa84c4ff151545e6295852502ea480a432c7b122f22192a83cd0319fe13fc56845f1826608e2025c04b0be1541622f928eaa0703c40f3510da21a3d9a854c73b0e6e42a2a80c5d107a953fe0bd8173093953ae09a8316a92f1744a4b53ed83de0dac47d535f81a653ac06b50a1914a216a796c16726be4dea0ded0a1019a3cb20c9c20f27d906460c881bd032547ee220868a9fcf53dc01e86551d953cae8e491fa9e033f9c795823f1e013f9e125823d1fcd47ee8fd80d8a9fb157c70054f3a9e62bb2a7dcd651ae613d457654f989ea3592a7bc03d046953d65768d7929e713fc6b9483d8f5607d441e54d98f161e0ca6c539da6fa4e72a78c485099153be33090dca9db195423254eb841e1192a74c7830f221c4aa73c05b29cb00c40178318a9c7117c2d44817902e21bc8b44c9b8506326aa70c40d0845537e0a784e8a9bb217441f86d6a77b082c345483da77a20f41d354db83ba034a8fdc09f0cad012e8fd804aa9b315ac3b154d7841a4642a67d3ad093d53263c187910e155316725809d0cad52ce0199490a9630d0430154ab82de0d72a52c42d08c9527e04e8290a91322e44718666a8c7072c0eb80d2a8af08040d8544388524652a07c03307bd4ffe34880e105750036082800d01094f3610080d291a7038446953c982d603da004c3bb001147f61dc91fc8fe70a8c3f952cd83f24b328c4c5c123114efe2e39462901f1724407539f8c7e515a9ccc1f127910b4e19c82d2a667114c99952c78f5e4b1a967c1f9259d485e9fb9216a71f174c7664b1d9e662c72713c1fb1c4d1c561cd8714a6ff14dc9df537d89fe4e7a98dc09726354bde1bd92f6a5bb05a496e52ff83f24bfa969c1fb25a543f61cb90fc9c63154c7184227848a089a9b8c36927994d9e102938ea60307bc9805347840a4d1a97ec1f125f94c0e105919aa4d31edc5004833842a20ca432c7b110c912fe25f93fea3db027c8f648738f7221ca88dc58b2235499e0e581d701b1306e60d844b18394986030921b8c0e095a909c51707fd46d637493708da7174c2ea879a85ff1b4c17f51ab84b6528a8aec56325dd220e0358067225d10962cc8883084944463d6862524c24df2874c017019e069c0474ee782e214a2771c2050b453b863c8878b0d4e2f7276ec5bb0bf53b6601d83dc9da307540e681b28d47004c09786a29d9b182c2e14ecb8bb60f7a764c7990f22163409984e91d3300dc0f34e8588a211546a04e7d9a8e13ec5714e6d9aee39766af84fb15e1396e19d8232844b173c1124e53a42208dc09392689c97163c04f81e69c930efc2f19198925f24bc2e14e4583de07e40fa89c69c8342dc20490b09c7716042c28df4963b2c745928b1d09e237d271cc61b00ee15a41ff4e2f8c9a170a714c78b1031389e151809308aa448c8e04e1f8f6243a2700c21126fd37be34d86ce9bbb01d428f83fe9b431ecc3854cb9840e24449e88b658b164d9a591c7bf293d271639282bd06f20d740ea831093871b2c38848f783de4c0a469c6910571232e34c849e8fbb04e490f45cd85c61c4a2cbd4a517511656070869124ce11fa287c25b2795130626084b11d8d130625384790942484c758447989420f1223bc06b22b9107e0d58574883b0854141883288031f7c43843e78eca15e2026c4a51bb10026072869328e5000e00194a9001201340018ebb0f1a1e143c9841d1c961c2c37983e71c8a1d8c20a87351b5d0f9e72586f3080238a4303821508f217141f384a11c6e12d472083bb0d1e107a20ec009083a0f9c2608e3688eb12dc909441d801210747209213097638da20ec00908e2107442184ca883b00241f3c3c51c6d002675d804d0b8a000c200858b0b1e210c20e84d90012396c1f38eb1042a181c1dd88c3193621a414083fb07f200442db91b51d3e13548b482351ca1002626c80091d61107642184011cb6210c75d84750d1a232c23b841c88eb11d44218ebb0f1a1e143c982ed0ec61c2c30382150b8a0f9c75a8ec7082a1cd44e2915688ef181c10a85c51d620f9c23b8eb488eb210c23a44778776105439a868f22ad11d675d86f3083b0bb4763404d8006392403d8ec1080249cc7708e5d0f1a1e142c481d303b6162c1768ee70ec60b9c16b835f1d3206dc742834b0e722d92004c6930d1e3a0c16d8ec6800f11947554003809a107426c807b1d7616540038009000649cc7528eb107ce173423a84a1098a3b1c2e3868f0de609bc72d8609083d11d626c92731d623aec2c4858f08ca39b403d81e503a63aac06c8665016e143a001cebb0f2e1e1434184d90fba000c9398eb0800749cc2e280090006001c2c68ea51cda0f9c302840d0cc2503c46a886711820fb4347847708ea3b1c2628dd68a1f16342c5850e8b2b013420e85950b2e1f769398ec08b2f013420e92731d76165c2e384d91d4a3ac41f383b90d1e0b9c749826f1cb608548fe834b05ae3a0a2f9c0e5057517362c481d303b6162c17386370ae64e842bc4597809a10742ca859724e6533c763459785da3b9a2cac41d009a3aec2ca85970986131476345978b9a165c1768e7c8b2f103430280630b8a16242c5940f11b61f9c2cb45cd85da3b422cac04d083a)))) (q (q (ReplayFast.packedGroup 6 0xd94b195103a20634faa5dc7ad297559566808e1f1ae5594e60b8c1309e6303ab28ccf506522b82b27c98d23d559362218d4eac97305c60984ff151959262b585a6ac8f1b246d05645924e261c27d8980ac87305c60684f918253b261ed8ecb2c5658f428d8ec89fe7327c69c8ff318c159063c187912abd58fe87884a521c558f6765962b00261272af6c6a52bd958ee69c8ae109fa350aa8ad5151af158662029040ab4f5864ad356398f161e0c3b296378d8638bab1ac5371b1558ce0b29476ac631e64804851b100958be366857499af059c0b28cd6ab4f5704ad3562d8f321e5caded3ad093156eeadd95bd1aba13c46b3562b8f22176caa295aea73b07f40fa8aeaa207440c6b9496583ea07bc53b4925924a25924aec78b0f2225729bed39d26fa2baab14c7af075525ee2248d36924b25ec1968924aa2b545457656278f5e19b2b12c98f09fe261aa88c38d0f161e0ca885623a73a34fab10d2a523cd239e473866aac3f1d9c17281b88cd31ebc334561d82863ebaac4c7830f221b2438653b79bb213d45894f33a76e3cccac48b0e81ab07340ee80d4ac3742dc20190b0ac3357040fa81ef14f92d7eb0c836706d62d7ab0cccef06ca2efab0bc25b06f705bc1bd835ea55714fc95556158716096c1629236ac270e2c3c587830eca584636191ea909f4bf442792f0ac1f4e042bc55c582ea57124b2c96512692d8eb07836706d62d8ab07cbc306ca33cab06c57909a1582e3ad85a4ac13122c2be518b871e462aaa7d5352a9d581e2a58598ac0b07540ee80792239478e309842907f143462b28762921f478c868890f082a4352b01c56325194aae3d2836725ba4aac9f84f6b9ed602cc79352a7823206e250ac555254d27864ef89e106d2285247fc8ff25e158060e685a4abff15ac3b34d2f9a1a155c69752c38c3e4b0a4efc36706d6277aafec56b0ed157ee3c587830ad65742afcc1f503d62782851d09f0de6428aafbc60b0c7157d61ba835eabe71e2c3c1827b04ee1d92af8c8f10e7903b6076801cab531e2cad48bdcabdf44740af55ed81ea1272af5c5610ec557a69c48a2cabcf1e2c3c883752b0b0af4ac2835caa0300aca8044258f461092af0d43107bd31feaf395e098ab286caf48a38944319ccaa94a0998aa28845044c5598aa0a8c14f8d2898ab31541558c7e944328841508a5cabd30a84501537d82724e749be84fd1ab1579e15582a3189d320627a8c8098fb13fc63e55e581d61322af1c2c10d4d5786636829f1a0117ce34885f2abbf0e2408781b0900b1e2c3c888049e5b0dac796497b924a0c84490496592f60c7c4b24c4b86ca312aaeec375057a51f2a81c75b28b503b63cc879701da540aaedc26100f15766107809f08be0362aebc7af074d57563d583a6ab970efcae54cc996de33241b48d2eaba703ac08d55d18d9a1d9aae7c11f05f52d6e1b38b5aab8b571429655cd8c4a49d2ae5c3c12aba572604f8438ab8f1ea43d58d2aab8b14ac246857cab73026c01f42718f1609c41ae95b8ab8734046bc832d15d957060fe81f103ee29d2adfc4e923cd56f627e84f71aa956ee5728ae709de2bbaadcc61504d156de7258464ab6b46d48f355b38402023406955b1a5221192ad7c5db07b5536e0e694daab5b026c098803eab5734cc5b8836919954ece9e091e7a766479a090c121023e328aad4c38b0d8648aa9e0d543278155a60e69568ab4f2b640f58b6eab071a6cac155a5931e261c2798982ab471eac3d78d78ab4333ec68184ef19f1567e2798c66ab3b13cc69d84431a91566e13f835d04d156662798cfaab2f155c2a18d9eaabb16ecaae558d8f321e2c3cb87832b19565630983fcab27027c2324c1b80d2019c0f349f5983627d422189f2ab2300dc1ef54dfa81e537aac7c4ef1ab556369088238ab174c9c6bc84f31ac955ce88e9573003956262798b0ca69b072c9a65587857a5274ac2c1d50629560ea9f84cca6fb4df46ba552f99fe54bc67a5581802e046aab3c1cd2acd23fe47f93f0aaff059c0e44c7d89ee31f2abec383239555ee19b83b4aaf3192ca76516d8a9a45b2a55c377058a52aa4aec6c30d4d2496492832712b955de1a083b4aaeb174c2ff55738216055aa9bc3392a6d55c62dc85bd0cad55be1c091caaadb073427355118d9a5442a38d47106dd4d0e1629342aad70c541898131046955a60ee80daaacf077406c5565890e139aab1c11302b955860ea913aaabf1b24387555d8b7e195a004c2170011556e2af85a4a9b30af41ae48c98d9a5362452c8a5119155661688764aaaf1e643cb819927ae079aaaac55526ef4dc41b4816526ed554e2e985faaaa31b2c3874e2f8ca238baaa7d5430b8555361718764aa97045c0ae554985820c4aaa3c4872a8b139c271813307bd550e1e183bf09c5550609a8319228a54fe1e186a50b8554f619c92d0aa770b0418a553986861c3aa9bc2c125a1144638e81690a2154d624391d8aa6705c40d94ff384363fcaa86c4e92a1a138aa98cc3d09fe310a440d2dd11024c6a402c52d03aa13aa0c6c71902ce1d04402818caa5f110c67b552d88861092a95c4ff184154a627f8c78aa4f13fc62e552581fa0642a91ca4109fe274aa90c017002602aaa8fc2bd229d547609a8318a62f0e0498b4c1b8b22114460d551b867e47e29b2c76126c948ee91d85989867) (q (ReplayFast.packedGroup 6 0x4aeab4bd56727f15a562168ecaad2719ccaba56679ae635b429b8b82acc70ca41958b12acab0a9c1508bccac6f176c2e15187ab1e36aa62cd18718b2104c2028f78aa9b599cb1b954d1a2158de195832f15a5587e84b908f08263d9aae4c3c12c263b3aacec4052119563e6d284ff15f5417e37b86f920bd55361948afc836f06dcaa6558b819a1a129dbc01300b506de31b81b69bc74edc6f1555d880641020dbc1b72a995506a8884f92cc554466ac8d5d09e635529d8c51b02f94e1e8e283469037206c42e5217a42e2cda66fcd0f19be0d945c9521797e20d945fe4ec98c260fe262ccf83080e43520dbcc59011a587c2b4875b0a5e54441008783036e541404f86550326210c1c591c50f2255d4b23860b0c3e5984764815300a64ec491691f1294a4c9c996849924f62602764c6552cc25a343c195050ca20c6c31d8791272a0d1c76483ff2a821104ae44c59836e1e4430595752c8e471432887832a0a064c32a968d242e053c421838b0c3e0c6c3c59661270e1104a5293272b4a594cb1b87670a5e5954ac58c5920914e1e1038799270e392aa73cc151826113c604538784f6499a90bc3472a82479a0dbc19307161e44aba9647242e54442b7808d08ca4b04aae937d02da053c0db521783265a3c421838b238a1e44aba96470c3e0c6c3c587970f0618ec9c3820f2bf64a3c948844101921d6c2b094e702a60ce499392172c5a456c137949f16f65984ac753878f2255d4b2381932d1e4714b4993270f161e0c3cb8339242e1194421938704de527cb309042a70f4e1cace9102ad2756d41a354e78f22539c1a3569181e205f2a73c2cd29cd5856b0a91eaad1f00cc7655057987630c427b8a948b2b415c82d901b0b2a3e92b30d6612d1e31b414c8d00ad1f0a741538c4eab931944a1595c898ef0a6463b568d80625992b45c1d50a512d562a0854d1bb52d265aa821b16912f265e38b2d06ca2f22b44c1772be95a1620890429ca73e7c259904c98f70a641538c7a83271e2c0c98e530c8a192cb109463071656a4aac80192b3559068148f0d1f9e0914b25563d8cee035ab10c67501ad56e61c5922a8fc722243f14ecd86562c92729c1930f060e2cb10820f2bf6555cb4295712aba394c76692910ac258f4adc87910326588410795572d0a55c41c595fb0f064a442b0963d2a1a394cb2095baa73b0c845f14ecd8bba3b349ce4e538326588410795572d0a5574ab8838b2bf61e0cb4483391ca64a442b0963d2b71563eac796832b41563e6bc958f1ac95a0e0f7946eab73536c06981592b720264b415689aa9a58840c996850f06083caab95712aea1e44b2391c5068e55743cc878b0f2e3b3490894db2d0f0b3418c5685841e117c8d7558b8c761e4470f958b251256640f88b72ad07042c00e5557813a034a729c2070f321e2c3cb878328c6394a9cec78b0f060e2c3b296132cca589c01c95569d933b24b2a968319fe4e74a37568383ee4a22b13c5dd0465555e3c882d90629325e64b832315b1320e64c832315b5254e4a98299054e320a0dbc2012aae06da944c7ad251219b2b10c1930f32589caba96212aea064c3cc87912a9a09bc06b94632b6e529423281cf085201e4b2393b2aaaf515caef9556896b12d41e2568197f6305c1908bdeacdf2fec60b832d1519589e10395b781ae518ca6d95b6ac4356240c980d729b65294b10495192a2300a619ca9715160a845424a9398662a642798a92986713fc619546facde58a2474d6270f5e07d4a3788e8acff0af491b54898f5a52242cc567d9e1a40a41228fceacf72fec70f8c1297c32a3c5fe831f17c159e66108bfd06422f82aacc78b0f060b64aac554d8f161e0c16e954cacef536c8b3561f871a1e2c3c1961e8caf176c2168656aceb081cb39d4db02b14a86b3792a0ace3300c5f28321187525ee4bd8d40acdf4a4cb13566d841a0e0c902566ba23a48e2b34cbcf17fe0a846155667951e30841968bfcabc71e2c3c885dd046e5994af191eaaccb177411a565f9df23d142558f3cacaf41342588f9eac9f12e4ae9564582863e92828c68f0d6d064e0c990510ba61e2c1c5922b2c631b243005051aaea064a764caeb1c3e2b420c9c27b0f161e0c0c986450d0a118c06380cf28860e2c046922b0ed2597c36685750d9a1b249be96312b4a595a0c9c27b20a247143c5878307161d9436181931193193c329964f0b86252c1538972832709ec8288193019e23248e280890f061e2c1c587690eca1b2436686c30f2225244bc84650ac25434764561185ca0562828c27b03260e2c82884650f161e0c3b286cd05c60bb4b1c815d2c8941463c5878304f60e2c3b286c90d861da4044819308be1584aca96652c22593c4c2897f12fa252c4c783e50bd64142b32c79104f6064c06788c90f161e0c1c587650d9a1da42b086c32a1a022422f86c92aba3b2617195ef2b7534ae8da95ba98b317ac6ba41938f161e0c13d838b0eca1b24366956903260b8c176923926f925e61c5963891931e2c3c183bf0bb610b423288c90716584c3b495711d91256e14e8a9e92a734ac14e8c5892a330e41508bd2929325244a88979053a254a4a8c2a70532256a4a4c951128e0a844a4566389de358ab30cbcb17f60a8460a565f877e5962b2ecd6309e22baab2dc32b19e959663c587830eca595e3618bdcac67) (ReplayFast.packedGroup 6 0x94e348970706960adc727825305e20a04a1c57319d020b3c74457198f6e16821f4c3e92e321562444c5870b0210141f48457111221d2b5ec7bb2d795cbe019805aae5b004c08d548d8b0a1604a46570f8b0e1604b87572b8ac63b8ab94c5850b021bcc28084a10962129471a947b1d5d486625c9218ae4f12e4a3d45598b0616042ac57258b061614347847aae4701b400e45598e6a156244cc88f11315c8644f886cae3f019c036881887d3161c2c1860507d10f362c3858507995c7644f8502ae37160c2c280e308f95c6643388a8ae2f03ac00e5715839a1392b89c7c10b415c4636e91d8ae1f350469b8d3f0f8246eab86c029079d3b164218ec4ae171a4c15c57098f720ebab83c34b0506094ab82c51b093a12643709326ae07014c8b343ed8c0a0fb2969c54f06d64b4ab80c7bd243957a63d685988c4f1cdc2e48626a633025c98c486583fa21929c4c03100b1112eaf493891a7e112c69b56ff873a1b7c3cd56fd8da21e441808219052d5bee31985c2a90701dca4156f988c2027489e96f3807a5bca9f4d3e90b455bde10585a2adeb17e42e145a78f8219242d381cf087944068808238ade7178c1ef56f1947a011457856ef8dca13a2b76c5b70c014bc69cb8600909b0594978884d27dd5bae59a804514ed5ba65f7804515855b9e00880a1046e44f2b72c62f2dba0ff2b71c6a10d3a1e6ab70c6e10f361a8427556dfa90e18bcb6ec0a1225d5b6ea4885d72b2200f489e56d98bb208dab6bc1eb03da274ab6acae1145a011460456d38d2e1a543cd56d1821e492ab67c7bb22bd5b366fb836719d14a0604b9280ad97082c3db914f228a16942b095ecad931b6c36c85c2ad8f1efc1a092308cdb18f4226866cad6f07e4b5b56c58252082c36f9271067a056c16d93d8ad870d0c30156c1867a4af2b5fc56b0b415af636e870aad77077421e56b983f2011415296b7a79e0302b5ac2ab2c515ace22e86492d631f0434456af8f7e535ab56c6c71b4143f61f9843e905317ac3d38093230a20a487e56ab80b605b48a556a98d763682b53c4dd00a300ec1f0404f8dba13a2000c0510002013aad7c3db2b5e5a962ef879a98ff1b4c2fd4c5598fe3152b51d2b3052e1954ad756a18f7a1692b4fc01d249600c414b569d980a27f41558c3e9197134446584caa93b07e41d453198c864c64a4e828aad374f3c05f56998252055ab44c791062d59e62dc85faac6f16e4ac84e539ca6411ab16cd471aba28c46ad8cf9181a17aca5e561380b200b4019843ca7e711349f9403787c200dc40c55e380660162ae5c1cf03ae0234aef93d6ab93185c1fc55898ae21daaaacc78b0efe1a0aaa0c77f0f121c2aa76c38b0ed553163c5877f0d0d52962fc9198a93b221441552c584163e763de868a820f1ebc96283a482031eec3444005820e00140804dff8bae17fa025c0290cc21714125804a967b073c89e4b2d965a2cf41508b329a37038c070907296630d9c5984cc98306061c7ce4cc386fe472a5e0c3bf2c6d2eee5f78b3506ca2fea5b5c329063a2ae25afcb6b19860da468d495d9666301c1b48bec92a70d9c5e0495196be3322464c7ad0f4634ca0dbcdff1c0e150c5dd419392a62542076c1930f061e2c1c580ed0eca1b0c3668769294a081c0db827f05da556430a815b11920754092812b28ae527490195c90a5a2574231857492bb03b41c581b7294a081c3c1878b0eca59e436683c50ba65624b36895d2d113fb611d82491fd92576076838b036e529410387830f161d94b3c86cd078a1b0c2e995892cda5a044ae48c981b2499c04e80992b35064e3c1878b071603b43b286cd0ed2174ca5281930f320314ac5808d0112033494785751192572c4bcd11d197123260db80ed294a0e2c2e995890f06064c06688c9251e1e4499395a52c2523260768193077e25e4b4740ed836e0e2c2e99589294a064c02982072cda1e0c3c88637108653140649695264e53b42d28a010eb61584b16954101da5a3495e968081db210caa0838b0ba6562407691eb1192417c4c75541aa8203b44aec8c9203d03b62e0895d2bc603b412e8290a9db0e2c0c994c5294a210c31b81b70ba65624b36879108ca53b432a92bd2d135a04aa0564f840e044c0b681b0aa83598480f54c58c6a18dca528207036e09ecab394c50b7655027fdc23b04923feaa32c5c928c9203e011880ea6670a8c999564984c25a22b18c1ab2c9d57ee3db9648abf307ccafc55658dc25592ae3c7a72b8d54ee371953aaa170c9ca8553438e5e4d0a500c20b14014b6632192d88d471b8435155378dc654daa55c729295554d63709534a9d71ba4a7554f78bc653daa21c613288551ce10b9472a92b163ca4a532d80a64cb2a52c1b70716174cac481930f161e0c3c89395294a1d94366805b00665a62a52c38b0ba6064c9ca81b72b121e0c3c89631294a5414afd968f2d334f04add54a58c6e4e541c585d32b121e44a5293b2ac63064c1c585d3272a06dcac487830f224a3c02d80332765174e3c587830ba65a4cb188764aa83081cab380d902b6042c9eb5511aa2255046ba84ed1acd59e63c587830f224b4409482d302b60b6c3b24cadacf232b4b4c8d10995b0c741958cacad330c9464954c58f32499ca6280d8ad035a04b4c8325065632427f3c5dd1fcd5a66654831d1a0553b633a85dd29da))) (q (ReplayFast.packedGroup 6 0x3b7a528ca4f08b6114c52848ed8a2e23b4bae4a519ba21ab46e74a4f94a21ab452742538882115c9f2804d0f0227a412987b70f7a3b142c397391a8d27a62af9381039a168a129c843009a4f9422b82530abe53c2129c44108ae01343c0954311164f943e087bd0bf6094a445c5b907ae5d52129d3e50f82115c3db888b283e11047628253009a1e0c3de89e91dca375e6af947f1a71222e220825308ae01343c193e50f7a1f049f484370abe222a4f4c4a1149610dc445c3d7078a17ec75c404da7ca115c76285870b0a110444589e90f061ef43e087b71b8237f46fc8d9b08a6189452f820f0876168c28b941f0abe013476d49e98b0e16146a493e508ae11042d0855f0b0a35549f284410d16082c0e784570b42157c2b092b7251e16a4762858513d20f14bae91331032193432486391412375c76fd73b1d45375e0e281c10b0a34245c68af706d64c0499b8a1493d34f9422084570b4215842c28d6891174f9422b8ec50b0e16142208dd713d21ab444585a10d1615840e78dc314962062445cec513d21ab46eb93e508ae161c2c287c10f6e370c6ce888b0876292e23c975c93d311049f284570b0e16144f48db10abe16842d187c1041e36fc52584531b0127a69f284570b0a1104b87855f2d76168477185a326c61f04107941f1a7616144f484531ac927a62c28a6114ba27a431285571dbd5c3e2c28d549baf1bac9f284571d8a161422087830b424a3c2b0855f2e7a5c3c3248dd711171bac356888b08a637eabafc17500395d7625684a51d66145c757575b86860572bacc7b32a714f962c3858127ca3532babc4910dc255129f2c4571d8a15fc2c0844127ca0f0ca46848509223564717975509b60f5cb9b85c307e220640f1809f0f3628dcbab8d7308a634fababc57f0b0224343dd8d770d5a35d2baace2f086e10f41f881dd2dde170a9f2c5850b024f946b14e2983aa0774714852ca7cb115c2208d832eaa1e443c5843127ca139abaac4411b065d5422b81dd10320fcc09783d9077e0072baac4411b060f5c1df845709ce1e24370956d10325d2e1f885c2aadb075c219852c88af160c2c084571ad5360e27284e303ba1e4421e445788ae5afa443cf9d0dba55b222bc457088216a4ba58ec50eee161c2c181c10ee65d5427391d9039a168c7ce868b0a5e1f04443856d2eae345c5ce8b051b8e37246e28d83065a0dac31292e7a5ce0e9ababd75508825d2c27381cd0d161f043c181dd2a86160c40c97492eae0fd48905757a3025762443c583110d5d5622b84410b521e043c886dd0b424a3c95b868b0a5e073c105975710325d52babd74b08821e0434581cd09ca0efc94786e50dc21e442c185c30c1e1a1cba457558b0e160c0e281c10ee6345c5ce8a4d1b062c146e38dc9065a0dacba6d3ef24a34cdc1d3445788825d2c76285832d761edc947868b039a5afc22b84e7077e1e4437086e52e92494434356bf8b0616146b056bb8f6e5afa22bc5870b06115c0e681cf041613a40278791087a36cc6e384fd1609115e7ce868b0f021e0c3db84e92d76115aba5d74d2e8a5d2c1e182530b0e160c2c284412eaa1e0c3de87c10f6e5d246b08d4b1ada35c469e8487087610f431283d70bf6170c3078ee4aeab5d34ba2974b088216a42c185a1251e4adcb5f852f2e9f5d242c38583038a1dcc6a58cfd1ae234f45bf8a350c920dac03f881928ee520c14f928318d15d36ba28ec50b061104ba692b72e9e15ec2d0574f8b06110476297452e965d3cba4974d0d16082c0e883c30b0e15fc2c28d611a965d4436e96bd0c925d4ea52879aaea3160c6ab8d6f09fa2ba2ba4cd6d2e9234f2ba7c57f251e083c3c187870f7a1edc2d193ad08ae15ec24c849d087610f42de84dd221e079aba6c7bd0f6e221aba5c441039e1a2c3e0974688af161c2c184571b655d1e2c385832e8e352c69e809f2e93114c51a57478b0635b2ba2c5830b0235aaba1c3c5096238d2ba0c1dd09d55cfe0eb852ca6c31494293878b26c123160bd88c4ae1f161c2c2970e9baf294c2298dd6ae7b366c6ce86ad1b11115e2c3858308ad5cee2028ebeae7335443568d52900b201421b57378e4e1cac2e157358c922062b99c6251dbd5ca604f843cae1f36c46e086ad1b8552362c28d858b02358a445ca610d5a297a444c07507fd221e6ab8d710d5a35ba2f6c5d50dc2170a22dcd870d5a361222bcdc70d5a3722129cec504a6197c2c385850b02222444385ed08b6103c37984ad08ae222c28048878b0a160475786f3094a221c28045ed911217b271fc06d011d17b676285ed11db12c425292731c7d17b676286f304a6197c2e3948d113e226c46888ed0bda16c435a445b9dae129422d488984a6197c444861f0bce1104b87488984a6197c4448ec50de6171c207841310863a8c7598e230a2e50b42de97292432227c44d8e3511a223b425885ed08fe16c474093bf2e0f0b347444dbd895a3aca44ec5870b0a16046e08dbd11331ef42d0488b9116227222dc45b1dad221e44c97248fc7183c2e142539086094a22dd7251122226ca4642b78b0e160c032860907dd094e75f825304f6388a129c2531c6a008c2c3858104de09e47358e591d22199405b80610302116c3f1808084a73b142c3858105ce3a441378e6b1cb2199405b845b110e44b43e480dd079a3a7412982d71d01) (q (ReplayFast.packedGroup 6 0x16f42dc858126fa1eec0b08d731aee1d7469f42b9ae8210f2129c04d0882094c15c868d0d321a5421897451c52139a218c04d0d1a1a6415c857f088223b42188d828d1b110415c868d0fc615fc3a147e387860f041df88048e8738bc44597552e6e170c1f8881903c62e8c3cd468d84a65d12328c5831ad50e9eb9b85c307e214aa15cd48d04a74b5c15c82530abe5afa129c58504a6355415cc2b9015a4b5c297858308821a2c2d492b7039e0e9c2af96bb2e9d0e9e22092b70b520ae496b852f04a6160c5bd8d5719f2158469c8d5f08a61d0a15cd2d70b06110415c855f251e28d215cc2530b0615fc220868b251e07340e781d112322952129c3a70882094c32882b90b06161427e868b0b42082c2b08b168573161415c82531ad10ae632882530b0a11043f1936716fa013425083a70dd61b3c34a86990d2e1a346f785830afe16144eb879b07a2385470580e50906225c41d82b905760bcc1b48e0d05be383a4ebc651074e094c2c284410c921a2c947820b0d0213f458d845313ad1f8e25083c504a6013425083a70dd61b3c34a86970afe1f8c3248e130f351f8e2c185851b2a01346f6945b0eb91a0627e8af68ca30e9c3758253094201342c185850b0237ac34087e30ca22ec43678a518d2e1a6477346518b0a16046fb84a10afe155470b8a510c921942528c5850b0237dc6f98d9728b65cca3f1c2530d020e9c37584a1009a1f8ca29857d0b0216142bf94ab28b619241c496d31c1e0e64b668d268fc7094c2c285811b2e12841e285810b0a094c3408df7074e1bac2508e130fc619246f9875d8c4a3afa340c5830b0216141298deb074e1bac250804d0afe1104391875d186215a43ad8d970d02294440c843703c6027cab696d3240651a41e28c5894a316142c0804d0eb612843ae89b12c711a062c185810b0a094c6f583f1088201341d386eb09421d746188d970eb61c8c4d886c32c72170c1e285830b0216146f5857f0882384c52886d30bbe1a0421e8df3013e114c52d4c318b0616042c28deb0e4626c4250857f18620fc46cb8dcf1762154c74b8dd327ba33a41b28d2710e62c726e9ce970b0616042c28deb0e461284a26849b0a46390c1ae80fd19d22c641b288731a4d373e391817122361a64a2685c31c5e06d40e781d12d4a10f23aec5810b0a01343af875d1b2e0f145254c31a2f21a649b04a4f82f61cbc1ae4435868a374a1d3c4350b0a094c2c08dcf1762293c58c8e3b009a1b241a18df70aaa0e9c618836b1a4e374e10483b09863094c21a8e3b0b0216145278b191b9e2ec402686c91bee15541d384a10afa3a5a1d3c5850b0201343648df70d521ddc3b9836305aa1d049388907196e218c1d3837f1a4d0e9e0e087730b0a16041d3831d1861373e21a858104a616145278b191c7626c402686c90d7e044cb638e2f1a4e373c1c481ff0b0616042c28deb02e206d4a118e90949f094c21a8e3b009a16142c08a4f176226c4354877703821dcc36486bf2d8e37dc7178d271b9e3744483886311f60ca46184dd18e8215446cb4dcf8b0a16044d885831bd60d8c6e796cc949f16142c089b10b0637ac3548777038a07043b986c90d7e37dc7178a4f06c60da46748dcfa946098cb64916e886b094c21a844126ce01343548777038a07043b985850d1616a42d0820b0ac233ec5be8ae71ad234661b58a4e9617175ca154435ad7e094e21a85830b0235ac12981cf23f510d612981e30afe013421a96d308822c2c5d1843707825d5247cc3ab0df723e437d4cb19a7e28dc2298d7297471e2426d956c9617078c0ee857f08821e6c58583bf07ae5cda585c4eb0a4210da21ac25303ba1e4421a84e89497292c7594a518afe292c709879b0a3a3aca527c55526ba2852525c40f1d7d1f8e026857f0ca35b4c36744578ca20f5c21e4253809a160c2c0844104a61f8c3c884570d32139c0e6868b1ad51f8e129804d0afe110440c843d11da0f5c25083c50fc6187c2c184412e8a4a3c89f97488fc70f043f18ebe920b0f043f148edada61a64525425384a6110421e83d710320fc41e0804d0afe23b42e1890514971a540ef84e691db0f0434c85c288b7197c75c4253809a1104129869908af1e44aa18e2e84a71e446c184e7086238a2026c4411d8a115c9f2804d04a61a2c0e681cf08b623b4525881908721e44328864d077e139c24885c291db116c9f2844104a61a2c0e881cf039a115c2d0855f251e01342bf891911da264c52749199232293e44589050f2238bc24884e6920b5cdc3cd88190dc25d2a476c45b27ca110412984570b42157c2b0852f256e16a42298b7b19f2357c3a1c777038a1dcc1b593ef100624143a1861f227e356a22dd3e508ae110412985a10abe161c6a393e50882094c345820b039a115c2d085610a5e4adc947804d0b523b142c388ed236a013c527845b14a2374c27e8b0a94a3161c0e281c10ee61ab468c8ba3161232c41b5831f2e9923b65288ec508ae4f9422082530b4215840268587077e373cb9c93e50882094c34581d108ae16842af804d0afe1b7444396bd0a320f148a488ec9b9f1a2c0e885a10ac2161c2bf845b0dba221c28c849117ba1e6a528d3e50882094c34581d108ae16842af8561251e013476285870afe294436e88870a321e6cafb83c51a6e23b6762845727ca110412985a111da) (ReplayFast.packedGroup 6 0x1f9c0428e3305da504c761408580460604042422193ae3af41368e21073e0e6c7678ea10c0a10341358e8f03a207641cc91bd0b5a3b0c39982ed0362257210fc9d71d7a09b4710826b1d1e088410f8e7e84430e6c1ce942105b20b5c7568ec3101e38ca10fc9e904d63a3c1cf839b1d9e3a844eb8ebd04da3884206860507720f44109878f0f0e0e7410f82ed1d861d94348873722ae08845f5421f9d1e0e7c1cd8ecf1d42275c75e826d1c4210344668605077239a41e8821303a207641ce83991c6606c401180e10302451c3f087e90f8e237410f862905422d424f4c26b1d1e09b471089d71d7a39a40e881d90732172476182ed05c638cc0d88e8703020e8c59949d793ae0d8c73481d103b20e7c1cc826f04f6395c48c8e2113d239fc16b8e33036206045a283a3059a3a1a4f4ce2106c60f441cd81d103b20e741cf834b188a0bcc74382e11c6606c40c08b4293cb02b405b945f1d4d275e13c8e8e92330f441418e5691f3175c2ff86010f761a1a44ed17302720172445cfc5094e438a3f1c33925791dee8ff87648eef1b24bac4773863a086c7e7475d8c0e18b23a0ccc91e9606147ac473f9716364c2a78d8c8d7b210c75a404b8166012a34ac44f2bd1120607184ab0d1e12020bac17501ed19463e186828b3f53dc05496f2897705c410285630369116e36e84e288771af42e141c597ba1a220e0d5cb23e101462eb83da809b10ec026844100a207040e28253900a168c2d081cb0f7a1dec34c84bb0d9d0716028843b0382157c1e241c180a20134a1181c080a301442c38583038a352a0e0c58700a2160c220843b0b52345c02686a90eee07043b985a32dee3b8c2d0820f160a2e743de87c10f6e29346e38dc51b920aac196836b08b60eaa0e2c44108765cac028804d0eee161c0e281c10ee6161412985b90b3e1d741058b79088210ec40285a900a2013435487770b0e07140e087730ca212146a38d5319ee34645714651888210ec40285a900a2013435487770b0e07140e087730b0a34546e18b0306d634646d8855f0b4222743e0832d0d2a36fa22dc7410e7d094e220843b2e5620142d48051009a1ddc2c381c503821dcc2c282530d2e1a643f18d15173619442af845a8ca3370c6d886a90aaa34641b58b03258a3704a9b8651064232ba3f1c0512ead094e22085850ee607040e285870eee0134028843b0eba0f0c2cf81cb100a5cdc2e187e30abe12141298a4b1b0120163db85610b411f8e22085850ee607040e285870eee0134028843b0eba167c10581d10b521aa42bf86cf0f7a168428b87e3100a3b7c305879b0dba36c468a8dc31a322c0a402cd071b0e2bcc68c8d7e8fc710ec3de8205041e074402885870afe16145cd89e517121b74229879b0c8a2e823aec59f040a082c0e585a90d521d743bd855f0d9e221c6d88d151b862c0c68c8b9a8ef714a43bf85a08ebb158489d459f8d16168c7ce87550ef505e60bc975e887716042c380511a9910c60ff815885730b641ae4253ae6e2414295405184a61e0421d9543088210c415c80510f061604445859f0b860fc440c809f1961167e22082530f0210ecaa182b9111601443c1877f009a1a34242974b0b3d1a363dd87b50d9d10ee2c28d8508630ae412987c50f6e1f043de8051009a16143468431087636646848d9d0eba1dee2af86ce8ebb0134354877703821dcc2c284412dee3b8c57b8b8d065a0dac34ac7410e7e575221dc2b904a61edc3e0877f009a110421d855f26c6168c1f881cb0c7214a425d8a4a8877094c3db87bd0eb910c634682b904a61edc3e087bd00a21e0c0268585088237e46fe8d9b08a6189452f820f0876168c28b855f28a610c46ec468d8572094c3db87bd00a21e04026844113d21b3a15cc05104a6160c22082b90d2a5d1434696be8ebb0144367804c8d1b1f1418d87810d1a2ba41968cfc8e8708341d646958b0616046b582530f82160c34a8d6c8e830134354877b03821dcc32f866311f11a5602682530f6e160c2208d710f821e0c69e97470c4a2064a0f82e31d191a36095820b2dee056c90c91d885735d1412985830f7a35ba028c05105725afa328c74125ca575215cc2530ca21ef4028804d0d321e048ec82b92ea119462c0865100a3013434c82530efe1e042c2858100a214a477381d505721a3434a84e71baa2ec42a98ed7094e390c1e48eb28d2b1a34129877f009a1a64028852903aa1e042c2858109ce365a346c25308821dfc026869900a2116e29481cb0b450ae6362804c80a301343628253009a1d543bb81c10ee616142c082b900a215f422d8df71baa1aa43dd87c31bea349ca5596cd1ba2241c43195d5065a0c8458c9537196d167e21b956d1031116e2c285811be637dc6ea86990b7a365c31c86250861014615c8253009a1d5429786990b7a1e0c0e287730b0a11043e087c50ac618e4028938b087a027c504845b0b3e34a46cc8bb314ba0dac03f94768b3f0134354877703821dcc2c2859f171a34241b583a925ca476a2cfc04d0b0a114c312843114a5116e5308dfb08a63672028c253009a167c15c86990b721e1c3c1877f0afe1104ab688190a3e01440f344319d7e3b6c1e484a71c8d0ae6129804d0eaa1a642dc87830efe1e0422082b92ada20648ec84310f7a1f04a0f85fb078a3afc22d9514886301341e287550b82))))) (q (q (q (ReplayFast.packedGroup 6 0x21c403f95550fbe07ac0244401a0e63a0c10f88c3029b41b426a913703ce046c10f8e830272452c0a68f1d20c6007c12091690802513a461c6d32b5e5244ac8813303cd1f864218fdd08b6104c838821f1d06105483a840d20de1f8428485170a3a41cc64d88c3228246cc83d90630d1e1294674862f08ca119c802929b203208ec1418bce99d3105c213906d0ba200ac26a948f07a9230e421841520ea10348378fdd0fc2145c28e845b082641c410f8e8311861b4c3004c9b8cee10a423248c38f0219fc232842709c654423f0c21308b6104c4219071082a41d4206906f290615cc80286070fc2326c33f875508ca41ec20b84270b9241b42e8802b118641ccb3c947a918741b41db868f1185326e421840d20de520c8028607082a41d422d8575035a15cc209907123c6084c10f8e83119a41cc1dd8c9b0f361d2cae4907b082e109c2e4868f20da174401588c39186135443483d49937187c3c482ed0ec91f8620a884320ea116c2ba81ad0ae6187c3d987e10f121bf43b247e190861034837841520ea3a0c10f845b082641c48f185730f66233483983bb2906401430380610aea05fc10983c10f36185c3a595c907fe41ec213842b00221724347906d19d2174423788c1015a5aac3f08f1d003e0202466d6e328f511ee421847b20ed1c9e28e95c888f7210c206906f082a41d4741821f082641c42ec845b246a17fc33f867708f6185c30d96ff097308dc8fb8035225d11ee33b867f0bb20f04b6485c319d21e6c39388bd08ba15ca22dc413108641c420a9075081a41bc25084c5097241ec83985c90d1e116c78e88cd20da13546bf8843081a41bc2099071119a41b42e585d91fba40641dd840d108641bc23d84170c5e326c8024d7f9086105483a84b920e61034837841320e2116c78e88cd20da1354262907b0d1e12845e884171afe3f7423d90189aff00c46e5927f00b64924300447b881a210c83785d100560f54438886d104e1f3c664847b200a1424a414bd190861034837841320e2087c741862f117a401480c86010bfe19fc33b879b2dfe46cc36e927f20c63f74149823b05062f4222dc843082a41d425c9073098a41ec34784a1082641c4206906f08b641b4a1784270bae4014a4896f307b600447ee84d307f6142423d88970cdb40644138cc888b7105442190750972131483d907307961354170811720c6051c37b8ae708b62bba211c517093901f604a81ef0722161cb5a94bd10c255fc03e43ed8dbe5b0203ec85f11c6218444287f105561ebc0fc866d0c7a02542e28423017e181403e862d224a0fb2694d29f0179346615e92708fa3047c3e8950a9a2b07b403f87f29a130c7c150946e903b18b440e91d49a0f05941b4818e886b1efc21a4ce98f6619dcba94a2b945627fc1558c0694570a9c1548a2a99930a0c9304cb78cf618e2658c5bd093932be2c6931c992716e43004c7788c218ba622c69f059530c63e092b69793134490984cc81c71a3c0719416837f3ff480a834b2039030e1ba91aa817b02f40df80c2976707541ae4ba38f4a059c2a19476974302549f945138a660f942894b9d8dc60b0418c45138b324cf4289435586ca4a8c0b2835497370dfc1d74b8986fe2e2458987bf171b0d041d74b8986fe1bac8e5937c96a31f0c1d74385870a5c2217ec20d278d0bee3e194d6851b086c17d82fd038e1de41464b1b813a527c89781e70ca618aa473c45511ce470258bc1d503612bf6364871095ef1b7c3894af38a32125a530cff3181124a6494801c94bf0394b854a5d8c1e0ffa3b9c2990ee529567b3908f080e4232529ca5317fa314414e8d0e94a7595463b8c1e949b520c13f4681949a1a046cd84f115f91a062778680949b2bd46c484f71b21292e2df863894130e2413f49e98b6e17ea4f2cd3b1a8613bc69c49d7a36a53dca754919873e1f04325879a91f31b7c18a48dd857e0c42314d32903610ac65ee86828443084c013814127cd087e158822128c239fc7108e69043e246472b839b073e09dc747834b178d0ac611094611cfe3884734821f1232395c4eb8ebd07a21e3c1cd8787073e08ec74382771d1e0b8c1a58ec30eca1cdc6264221843e275c73483d100f609fc110823b05ba3a1a110c21f1cae275c75e8e691232498440f882f102601ec1e881e303a2525c74d82211d4218a42098ea7084e237470c80d30166453415848dd843e395c4eb8ebd1cd22464930881f10260f44a4b8e9b04423a8431484131d4e109c41787990f0e52cc75b86830cc22794158462984423a8410f8e5713ae3af4734891924c244b446a86070f32504475b862911f2233621394b28c53087c72b89d71d7a39a448c9261104a1f9c466807b1c32511c041c0b30105088610f8e5713ae3af4734891924c244b446a88250fa61f9c03d8607081a0faca0884171d6e52cc70c94472901087e4eb8ebd0f1e1e1c1cf826d043e08841358e8f0c520bb476187650e6e2f62314c363073607440ec839f073206c45e44221843e09b471089d71d7a39a41e8878f0f0e07440ec839f04763a1c13582e11d1e38cc0d882e303023b0c3b28737169d087e1cf839b1d9e3a844eb8ebd04da38842068e6907a20e741cc821f0532086c649421f873e0e6c7678ea113ae3af41368e21081a2334734878f0f0e0e6410f82a3053e09ac747822111b6) (ReplayFast.packedGroup 6 0x187235dc6bb0b8519966cd866529dd366e86d866321d93656085815a9a635a7469882a9054e28a2698ca69054a34c2690c1cf02b530ae52b8d21185536467da84b1217936269b5862e9a430a946904d8785520aac5ff4d8585ba09fa6c1cb3b167e13fc5364a939526415a6c0cbd7054627f26bfcc1d1a3754ac5474ceba4ce566a674d091094a426266acfc7095a3f021f1c5df0dba0f8a664c50928e931ee86d823f1fe12f4619f8bd098a731ec629829d1a41281e503829b0532287a503cc53054a281a64dc57d0af2316e28b84cc944f4eac2be4a0bab8a15e20bac5bd02e923f647e8a2714152f561548d0e940b0a9414c8a04944f0a6c14c8a269417282c1528c5a97a30dfc9ef4b89888e309256ac38123dd233604f809907f920be11f8fe2903f022cac0481397122b523e5c7810f221a22384c34b19d609622f7d4f7222e4a0c8a7924e85a70cdc10482d327bd171604e829688f7027c32484611031100636e84e686c307c429b859886434cc422e81cf1032183c89f42af825218aa112c6e92a39088ea0691e88427098c396836082eb097c8bd414d85c60b648a7402b90864064421861f081a41bc20a9075082641c401585e7029a00440ba821320da012c78e80d100b1084e2ce81cd084e5a541ee83df08ce11942db85df04021a0c1fc93810f6a15f20bac843081a41bc0a68077200a00ac1118f1d04263f7401381748427210c01582231e3a1034837841320e2116c1094223881a210c837814d00ea01c410f8e8303ce01dc00882250252088c14a8fdc844700ac421840d20de053403a8071043e3a0c0f38225029e418c03b900504464062112d3950299084e836804b203105d61099018829b210c0a68fdd0056104c838840d20de40640ba8f1d004e012c109906d285e4012111c23f0cc2173c2e28cc90506207c40987cb105e088c2f78321055d05d60158843029a3f7480c823f0cc2103483783c1082641c4112801d00b2016c0928174844b210c80c8fdd081a41bc20a90750fc200940168213200a186c384862e842708fc6648283103e204c1124175a0320f0410f80c91972520c1fd88c3200a109c8f6828317a90536015840d108641bc1e0841320e2087c22d906d2032012c78e8031029a4e245838175019232e20bad11d160d05361ff88c32909012e00f804a8057210c206906f082641c40158fdd082a41d483b814d042617640ba801100ee08d489786772ae905d64219077029a00ac7ee840d20de104c838841520ea084c10f8e8300f605d401880390802034c2ce820d040e326c23d87e12366418c47c92008fc3185c28e83fe88f75bb4301846107f905d64219077029a00ac7ee840d20de104c838845b082a41d410985d9078201ec11a82371186145c28f847b276a1f84184817500391f861e0821f1d061f84068911f03cd1f8606994db2472167447c91e688b7109cb7944018fc2210c0158fdd081a41bc20a9075082641c483b814d042617641e0821f1d0608cc461851d0a3e100421483f108b611bc33f879b2d921802461d48325060fea3f0c84300563f7401c840d20de41dc2ec821f08f60fec1ff86172dda525447c447b90861034837841520ea104c8389077029a00ac7ee82130bb2087c741851d0a3e1004214845b08de19fcb7f860088b7176410f8e830b3616743cd81e7061e18aa200c51f0a3a1764317959508d2119c897867f0b3a44043cd830f03cd084e1e081d703ba00d4038866d0a2e03dc00e402b908605347d48023082641c420a9075081a41bc109845b00e210ac33683fd0c5e145c2db90051a3641ccac88061077641b4015800f104a100222dc843043211ec22d9005081a41bc20a90750c36520c28e87099bba44c4767826b06b9116e209884320e21034837847b0852105c22d906d005617441db8213029a3ea40119077043e3a0c20a907500c21c2433f901919922094437800f07aa037c68d84d30a2e1f82384c0610826210c838840d20de11ec214841708b641b401585d1076e084c0a68fa9004641dc10f8e83082a41d480c8cc90506209440f886f001e204c1ea80df1a36525c26985170476127c30190630e125b8a3f0d6e3093d11f6b8e886c88f7104c421907108b641b423d840d20de18bc802806100560edc109814d1f52008c83b821f1d06105483a901919920a0c412881f0c06003c4098d1b292e145c11d91e32b9246cc831447b90861034837862f200a018401583b7042605347d4802320ee104c838821f1d06105483a8677203233241418825103e003c4098d1b292e145c11d83f92b92418c8d996ec88b7084c421814d1f52008c83b841320e2087c741841520ea1034837942f084e175c1ed9491200a22f42698025002201841fd95950a12145c68d90730776003c3e68601104a1f3c8a08cc92cae11f20a6c84320ee104c838840d20de11ec7ee87e1029a116c8368427292200441fd466d80e210ac1fd445b90861f847ee8415108641d42099071043e3a0c206906f08b6166c0a691e3119a41cc26a9483200a45a433688708803332480c414d9086104c838841520ea16742cd845b043e3a0c206906f0a2e147428f85610ac641cc200842708560532200c8431d06087c369907308b603e4206906f0c5e0d84461906d0056135420081dd09ca2f4478e801f22d2355466a8b7d1ad2)) (q (ReplayFast.packedGroup 6 0x456a239c7d112be258c1e083c308e6247c2bd8435118a25cc1b3893688e71f441de83c107863ad41028dc1130a25b49f5894512d211cc87f90ce92d324b421a897306ce25a4089939292db2604445ca4b077a0f0c493898d0c4a044c4454959877e0f041e1895892c713c44c0495f8ada24e24acd0f709aa43ca4abc3bd07861b2c8b1491b9d9654144a2895712364ccc4d94929a24a25c2490d073208924761de83bf094a1354865487f9efa12947c24817a19e135486247d1877a0efc1e190b509aa42ba368c4531a29025e297817f012d134e00d8015003224a2210c3e511c90c0e1df83c3276a257a17fc31b228d025e17f83bf078613940ee83c12a861e4421f81d50f1214b49da84ff1282258c4cb89b9134607ac0b383952a16160c3e88841012a025c42b891d12b24b74965896c85ff0efc1e184e503ba0f04aa18791087e07543c4852d023a1b4475e8ec3276a134c00d8015003224c449089351256247c4998929088607c40b387a907ca166428988b711661dd441f887f05fe0c0c98d8421064a205a8e0c4fd131d241e483886327d9212e4259370a323076c3cd51798dbe0c4a8b7c0e510430d2c15d882123a9458e08b84cca29b05bc1ac44838b0a160c24151478762249289dc3c3077a44c608b84caa24b23142bd511b8f7e46fa87fc97f08ce0f9475a8984a11b03b494e507386c60e8c4b990718f7e0eba5d9c2bd06260c443c48bb2a0df1e243bf870ea0db1eccaaf506386fe2d4282bc7890ec93fce2998880937b1b343b541ad835a13324a2c3bf0782192422e8436927f24fc4de89449dbf158476f438187020cfc8f74fe38f220a4a7cec3c10786259c46289849dcf0ef41e1811909950e1e101838724092e363df8b8c937b26f44e04ee5877a0f0c36584c89dc71dfc1d948ff86d223fa4dec53713793b7e1e083c3291506364dc896d06d2063249fc93f0a86153c4dc493f928214d449f4eb58ac63ad276bc36927e13b2e32a83bf078202a421f49478dbe526a48ac1d5039a06d2489c913054a0a6448a491392260a7c4a34ec38dba550a75ec3bf07863ade09584e49d6b05c49b64ead89fe13d475689ad0dba269a756c4f52a86269a753c0a921fd3a860ff811303693a6e15e88f89d2f16e42fc82b09d1f1a8424b4e8d889e18949444e7f86fe0cdc5a84e69a22e4daa72bc45119e9391e0ff95329c430cbc1958ade9bdb198c42743e39c420f8a60fcded183d390e1558c029c43534401983bf2bc6016c04e96a3025638ec71096f29c774dac76582969c434a0c32a91171c42318c27345218f36148470a4e338eae1d3c3cd4e29ac1e15f2710c39f040e079c9d680732d3d386627c8d72943b0a745014a05940a314414d8a1c87c700cc1f180589c2f1f0ca8d4e15adc61272709cbfb053e2f2a5e6cbcd13e5382e93e86889bfb30541518bca87c700cc1f1805a98f70af418c4c6988c21a12631c5df0dd250aa61bc1772bb50f8e5e883e32cc1118e0f8853724750f8e70994d100660efc6fe8c370192118499d83df0bbe0f8c2dc83990f86495c3cd8c630ea20ac21f1c033186e11841ef85df0b724cec4218463019211046fe83e3040e384ca6883cb077e33fc67b8c4f25b221fc4598c7b18d20ac263dc7870f6a4024682932925fa2d9a634c637043e318e09582070f36402465c91cf1c16458a61bc2071c261a1461b809f04f6036261bcdfd1c261a243e092eb07c653dc5fd952f108631ea1f1ce1307c638546fe84632d610f8e1f1864398120a6463043e39c4200cc70a8dfd07c6384c344846107be177c99d812b10860324220820729a20efc0fe87b10c860a6410f900919721e6c0b1871718c6144c6344643806637f4709868908c20f7c2ef933b0d060f2c70b812b181a2f2c60586430c6e4e04299854b186d385e2a28bcb0c86302a5d3c5330a9a15145d343e387c638561d0966097fb027c23080d887c7384c70a87b50f0e1e0410394d100660efc1f186850192118499d83df108604ac80485b919724ca48b2857909ce4eb424e8e1702a62ff42684e1782564fe21f1c20707c6384c70a867d01b2027c99d83bf27ae559c3c084e70912385c70c8e2198d60a646094e1989f2305c14c8c6e9c2f303414c8c649c2b562c06287870f02081ca688033077e385423d933b0256306c00e93ad23b138560628787077e01b44bc94349c2749f41f1c03307c6016a707c54f03e249d21f1c3e316465982706c5df0dba50aa6fcc5190e610f8e0198df908c252cc1f1972f0686526a705d0090f3605dc8e74df99bf20bf4b304df980660efc3dd8dfd0d121a1c2eb94b32856027c6fc4dfd8c925a3a6fcc47b0c1e016c103971101b250d4a1684910a460e9a6fac20f1f392ff6174827e971b0dfc5c6460b8c1618343cd4643812e190ca964bcd97fa0a7c5e64def950a0a8c4e44ded8cb22f5415589f29bb329ac1528d3285a70ce416982090f0246426e9c2a7143d37468f585c30c2244ba6e7c38903711a3634c868c9b97586c8594dc98e921d3c2684dc78ea61d5c2684cf18f661c4a5b0c60b0c224a7247fc7a30a9e23fa4a9d5ab12a62d841b58cf092a70d944a94dc3a6d656546e14a43854e0a945214bd5943a2f545fe426784ce193c94e4dc5839e1e0c8974dc38c5e0a4a6e0c7bd256d36fe2448db1825e10026cdc06f00e2) (q (ReplayFast.packedGroup 6 0x290c60f491b8f5e4a5248bc6c90ae5244e2a28e1e920f579c96547bf8f7e2e6a47bc78b0ecd222e2f389c290830a7c94048178dbe0c5a3e8c7890ecd1e7e8f78743011d1cf607686868b8343c486b840d1f0916fe72090ba8b770cb40fa96b48a4b110c7f9451381da1a0a269c1dd087d0f0e324868287831edc50043bf911e23ac82843bd84020234aab43038f8648c217fc37726d106361b4923e803357c445a4015877a0f0c00a80191d7a063417f84d312250bfe0c680191d7a3b0c48b418d877e0f0c00c84e5039a0054aa187810b4a3af476183bd126626fc27e896d0992063436689c0831b00541e183bd00323af41df84e5039a550c3c085a512663b0c4df84fd12da132426582db01f21aa41e087890a4a0754399879f1dce24fc4a082eb03d60d740c6401985fe005400c83032e02261a181c98300320c0c00a913a85ff260c00c8015077a0f0c27684f305fe44c44d642ff930613b417f8018812f3f0425390de80370a9c70f4019802a17042df85bb0032025c49789b100364f4c77389b509fa269a00dc015077a0f0c00d84d389920bb4265401b812e24f42df85bb0b8224bc00a801b077a0f0c4d3811b01fa3f0408ec4a31f7d025e00a80971dca267204bc92709ee263a00cc0150fa2260c7728096802b00544c180190e7a047200cc015003256944c1811d09da0bfe4ab8980823b00644c3409789e613d449a4019812e0bfc9f58945002a260c00c808f1d6a26144be811d12fd0bfe4be801513060bfc181856b1496128400c8097102e023c269807b0a5e26344c8893b0c4a256428983e512e6538c4bf481785fe025c2e083bd078606ac2b6856f0d9e456c4c044d385fe00544c189850abe0c0e269898e85ff25f400a8983012e00643de82ff0ad6157c2b6808f2a0a25fc4c28a4b06062632289c1ef0f5e3cb2181c3e512b218944c842ff802a260c17f8939133a025c00c897d011e2c8c4b981ef0f7a541403d852f12fe26343d78303130a3e7476f937513210c0e00a811d13050bfe00a898312c625f40bf8eb5130a222c08ec3e5102d005600a817f12be144a00ac513012e241caa187810032023c8df8973077e0f0c27281cd1d7a4ed476182ff03ba04743c8830300f61a2c9f580cd126e005496496fd1082200c297893b11ee259a00ac3bf07864ed400a85bb04723b0c76e8ebd068e25248148f0d1f9e09144a5490784ee025a289cebd1d86589449344738d2645ba04bc09708e6164428995a491cb07fc0d888c583aa056a289c8c508e6255c289873d89ea249a289c983012f550c3c483c107860efc27281d50a5a3b0c239809709fe26ec3c881dd087e25fc75e873d276a1e040e682ff118a16441de93a1128625f41f285790d9a133417082d70762420c1ae896e812f0efcaa1879107820f0c27281dd087e3b0c75e873d039a1e240ea852d118a11cc2c88935126224ac3d493a1123e25f40f8809702ce110c159851306ba1c7449148c588e6231448388e51d7a244c48bc4fb12d1244e756892c920f13b427989ac91cb269c27c89b4918b11cc761898309da26023e8c5910b8216fc2dd88c5134e13ec497473d88e60ef41e182e905ce48bc8ad8ead125a3af448e89a689df1194237809f087d11ce277898708e626e43e884730abe15ac2b685c10b7e0ef42dd83c107861cf426682e1239a25cc4c888e51d861ef4387892f127a26544d7891b0dbe0dac4d0896107ca0c7c84148e58ad611cc1e183bd0e7a133417087d1239a26444b9856d0b7e0efc1e088e5276a13944be892503ba443431c826f27d6257c942836b1226407239ec56b0d521b2c16c82e313221f448e6897308e6157c2b6852f077a0efc1e083c30f4a23949da954309ca24943c481d506ba25f4886861f0e7a241c4af48e58b8216fc2dd892f127a23944da47d1877a0f0c17482e7099911ce4aa8473077a0f0c174916288e7157c2b587d108e625541058917133e0dac4b987c5067e0ec248bc47312aa082c2df89970c72251448b931512e225cc1b589a489df261c2778980923b264c13c899689df26cc58b8473136613bc4c789b312aa2c5c21a897302fe0ef41e187d113560d9449486c922b624741708921212124a61e083c312512c5e1de83c305ce0ba48ad49b3936626e675e8982936726cc7618982936726044d98937136926ce27e892692d71e94b5b473d8e7a1c6c38c896a93570d8c1b5843512e5268e3d782a10cdd265e1de83bf0786265c40b840d1efa13547bb4817877a0efc1e083c3102d265e1de83bf0786438c26a90c8922f4fac48b488b927624e44bf856f128a222c4c8497180fe265c1f2898492ab25544ce897d0abe12849f58945130a24ec4bf891707ca01fc4cb495592e2263c3de899d094215ac2af8a4b12fa26144c8898d127618944ac83e512fe3b2ca8289552666245a4cec963124d265e1df83c107863e1c26a8f8892e313dc493496d9d5a26aa4b4c4f91269257e49b893b92be260249bcec323823af449348e586d607bc3d5852f09fe0cb44d893ed0abe218442d8995135e200c42b88f102ce063c472840d26f5231646289ab09ea24b2462c4ed09e224ca239c4730ade24e2239c99112be11cc269c4ef130111ce4af896308e6134c4ce893b04160d0c0898b17245111ce4af89630b820ef41e18473128626b436789350226) (ReplayFast.packedGroup 6 0x76c0d885890f0a1e341f349df9436277c51e45158f1a1e1413d87650f2e0794136912f04f6001c35e87850b12162c2c785792b66119c28a4e1d9c3a38dc7128143030229da718c00728461af228ac6870a29142e74581e10f260c54741927f0a16297a6b4c4d516b65114a0245158b12163c28a4cb59aee135c5784b8b8b6e4aea5adc4d522d125ce2798d68914b2d6c5c3451598aa441c73944d789ea35a220dc32b1969106626a841909ae106c4528514800f001c1c583891c61001e003852f03a6076c4b994bf1c6125ce3c687852ba1001e29781db1716001c4b98ea4a51f07840e9870702b5493e0088058800f001c2c4858b1d57362c6cf8da90a763632752c0070a5e1e343c285890b1a0e343b386c9275d362e6c585470a62368a6c5cd930a6a362a718c0070b12162c5c78da91b3e150c5c84b8f9c622e5c29a8b8e9c6314dc2a78da29717001c2c58e31078f0f1c2a49634878f2e3c2988b8a800f0f1c75585890b1e3a942018843000d0f1ea5483c69d573aac2c7858b249e0fe4752c8431d493aae2018409251e3aac33d88431d814a3e20587970f0a1a0c421827b1c493aae4218eaaa49f493c2db85bd1ef94976347869124a73ac4a618e82a49f0f1c4218ec108123a921e3c58b0b1e46941fd83c71d8210547124e318b12162c7188ba9172214e45db4e318b12162c71889971b19492e24e86990e3e1d9a924c54b1c3d491e3da9348a28748bc387496d865617ac4b6442182ce160c04a914308412d6e5ad8b6694e75284539836714e90ae617482b8a47f045cbad523b8a962192917c6bf0b8547fe18d82fb12012c26a7b91b4960747fc58484f3160547fe27a94d2a3fb352427a8ae2a3f71a442e487370c0e1adc475912d01ba1c228f8c415209547ae2a59298a3831b7438751b783f602fa8ccc04102b94646312946ea25312142724f33a852219c8944de39a2a056258ecf33163a378a74cc03b1d31463603f918c82f705ec397837529b146262a58694a2f750d41ff86170ed145be0ff92210361458e053801ca28f0ce494b513b83fe044c0ac513184c6170a892c08b18c5448e24293810aca5582890c16724f242849f6511fa9ee44ccb79511d88aa07ec92351118bb2175c01f801ca1ff24a4841817ca1ef1c8c3b250f38f221e0c38650e58abe16940e693809d1b152c7464703871e06e22fbc5d90e064504b6986190b8517d62ec85fe8b5717dc2d585f4a1c70084a1f50df8bb65a924bcc48f0d3603da00ac01512f1374600a8dd08d77005435d4e97802a3a5a868c01526dd05d600a8174a1970054b8b443b802a10ea848c0152e451dee00a877a874f00541d35083802a5cda2f6c0150bd90ac600a82b082f300540bc4629802a18a20e2c015038941ce00a969ea0a300549944ff3802a572a7e7c01529493ede00a96c89f3b0054b684f89802a4b6a7c3c0152de93df600a96fa9eef0054af74f5f802a593a796c0152cd53bf600a96589dcf0054b024ee5802a56a2771c0152ae538be00a8e2e9973005465c4ee1802a3b8276fc015271d1b0600a86c09dbb00549e8416d802a05b276ac01526b53b4e00a93d69d9700549e14671802a19c2086c01502193b0e00a91ea9d7b00549c64eb5802a4d4236ac0150da93ab600a932c9d5300549294bdd802a2f7274dc01522f5390600a91fe8edb00543b64e3d802a46da0b0c01502c1374e00a91989b0f005488f4d15802a4472631c0152241007600a801c8b8700542e1474586d64fb49728744985718bc4618ec92db9307e3508519093d2f562068fee97470384348947297370774089815a96ab1e2c3444b1783b246424c8c1f9132124de1958936924f12b449344218a7e10824d1c63f13450df61be930495e70dac5d14a4b8b725d5a476c58d11d9290e39190d0942b0f04b65427180d609c24d2c6d91349280637089a493870cec74d49c18d422bca4dfc1272e0526ee0fc96b49233162448c48dd825a23722d3c45d0b4d26e636c96a891931ec4464437986f259fa4dac04d1c7926ce0268ea89363013476949af809a3b524d6c015249526ae2dc9582934f07ac50a49a58b72551a4d0c54b2221267e10a91fc933b1b8c8c449978aa62d524cac16b2bbd20f618f883c805700ac7b147eb813e20623b8c1f90fd61fbc8d0885f12121dc44c84993808a02ea4c8c29f0755263e3db9306931b1f049de49878f8245c24c2c1710ace4aa24c1d1230b312606101932492ff1b24480497d8256013a4b9c38d1d4125c604a96b692df153c94c496d8cd24a4ca5c496983ea0ca448d4967812a25124b1c32b0bd6246a4b0c3292d71257e391876692b3113c4abc54d253125560f980450291252e1ac81cb1dc60d6a4a4d091094e3ec24a2c7ab2d6d250e00a82071282014c9e886d52689250600a80d724ba026c36a4937854e17ac49b4747871e3bf23a2c7470ede1d1249fc1eb0a9e05149bb493d802a585249dcd89293d070600a81c092731954aca493783fa112431e891a926b027ca0d4933835638fa498cd772b2e2e02497d2b318c64af2496c6db0bc90e963d294b7074924ae821955d208d24a600a87290e5a5bd2493c4a521bd128e25684a321c9249629e85550a92380a3a0c7411ebd248e22e92c492433dd485f81831f6d14b629685270e4615f248fcc2b1b0e374c4fb491d97aa)))) (q (q (ReplayFast.packedGroup 6 0x4d2e0e881e301b54cce8b281e6a1874ccc37c86f721854d260ff81b0a68b1e1c3cc8682a67b3edc3865333a1161bcc8434f75a8c6515a798cf311ee94cb6983878919e14ca636f870c9e6302dc0598f30a64b075c0e78f9d03614c763da8efd0d053bde0a28ef6a6375874790430d84320f4434f830d0c16170a983c6c9260b1ecc3b252eb846e41446c381e6a5cb004c83941b583ae073c0da52e18f121dfc38652df834e06740f352dda50611aa72bce5719fd4b6e3e19256826f04dc0f352d983fe402296bc0b913e14aa67db8588a5471d4c3cb529f973a0d1a94bca3b09fe274294ac155029e20e2947c20d01b14a2e10380d89d7b3af41af525d8f7653a434452538b1e08e2928cfb72935484682881e6a41f1cd439d903ca36700b4a8c51539a2a454a8d1c1d103c603628bad6af05f6180a8b4c7810f221a1a006c0230ffa1f9c006514b94660a7c67d4501ae4214028a4c43b08e94506153829d18bd44fe3018b2318a944de5018a1b053227c289ad2bd07da44862ea8600a1ff004c00885f921fd44061f686010baa1f8a40ec6071039093e18e821b049d437e841852a9d8f1c8c0be4ec1873624a426c4ebb87321f0c3694eb599721302758c0d924ce03dc7694ea5859a0b74acd4e9f8a9e14d45bf417782ee359e0b9801c89c313849a541958296054441c8d67011e065435a4e999eb6410c20390409d27410c745d61920953a0e230913e9ca304b407b4e3d863a086c3b84e37839e4b82719c39d0252079a718c10b1359206e103809d03cd093e127881b22ed3896b9496129c2b17b49e0472b87e21cacb9f843e9c230ce49854d67907219c40474cb38f6e4b7a652d61102bd328e26d85190a361364001969498ff082c095815a988b00e401a81e69837075c8d1910f0c9a10f25c7c19503cd074e1cf839d03a60f423f5c7eb07bd000e0018e98963f000c9a745f7800617da58dc00321bd182e001860a8a43000c2904b0d8006385256bc0031c652b260018c44922f000c58d490d800656f2460c0032dc121be0018c7e9073000c60d479b80065b8a3cbc0032da51e4e00191008f1b000c945478580065bfa3b6c00322951b4e00186d28e2b000c38a469f80061a7a38ec00327591af60018eb48d6b000c90745cd800624322c7c00324211636001876c8b17000c8d94589800638f22bfc0032281145600191488a1b000c8ba450b800644da26cc0030f35079e00181e689ab07bc1b29251248113160ff8ed102b5130600196e3299d11d67db870e88334ea45c743e78582170a1d8c6370d050aee08b951083cb00c495c41db84364c62003c36b10c9000e421800307ce1e142c4858d0f26162c2c7933b1d3e001c8f3870f0e1601749db833b24fe394415d81db15ce2acc54684d504363ac40f28aa085771e1400187930b1a162400391e70e160f9c387833b24fe39449db805d0b1e4cec74f858b1ac6329460984d504363ac463581e5893e490c0f0c5b90bfd076e19d879703ca163427a8c0f1946086c14b8c66800f000c76380070dee3a2c19c80031d8e001c37b8e8b07ce1bcc75d83b102a613342c5858d0dd6324c24f801300b21624b29860324fe3944921816903a7329410d8c6a82d313ccacf821b1945001e1d881e103a64fe41d8800307ce054c266847124a638dc18d84750272163c2c6933b1d3e1364763925d1c22001c0f081d303b6162c9fd833f1aa235bc6b38d0302d21ad435985c922423b045c282dd04f64e820b4c7b101c2001c2bf88eb11e603743fe82bb000a05a41b2871d0832219223ac7850b121e4ca9c8d748763000c26c87850b1216343c985150761107e2e888c087631c3ca884003800e1af40f0858903a6162c71880031c4a0ec4171815b098a107a1d8c5890b1a479c00386bd0b12162c36589168007000c365858d0b12479c00386bd000613140f081d31d05000e00386bd08ea38c475883e703c216242c687930b1e130471b800329663a7c1d88b1d05b6054c2858315107249fc4378b5b1ca10ec671880070d7a11d4758858f07ce52cc74f84d50a1a3a4c3838e8b0762001c35e85890b161b24a6643b18f0a074c00386bd0a1a1c1c1d8878d0b1a076c2e68b0d15ae0b6c364835d163e0d9c5644b0d8b12163427d8d628b9b1e140e980070d7a14341d881e10b1a1e4c68e8b0d05b60c7c18a8cb2898338c400386bd08ea3ac41f3858d0b1e03e426085cd29663a7c26a8ea50e0e4a3c7458145161917362c4858d2a221e143c985cc9d4b03e40f085890b1a074c58e8e8385c6056a739c813162a0d9c563446382ce118a26ccec70982001c35e84a51c6e13647584e65acba13b427d8ae69c3b0d0c1a08d5599f613d456845158b121634a888d591aaa0d0c27a8ae487cf0f9c3c98e651c3a1e14387851485e71a4417988d3226a4efa732c3e703c2074c0af4e1d9c3a001c35e83e703c216242c681d30b16057c48b8b1c9c3b0f9c0e981e1000e1af4262815b0b12163436591e687cf0f9c3c2879305c61c2c0f081d305c2056428ac5890b1a479a1f3c2dd03a60b841f382cd0f0a0ecc0f081d30f2605641a3923506310f9e16e81db05c60b840f281d306860d0442185150362034c1f38e731c3a3992739c0070d7a1e5c3c681e50b12162c137912f18aa56e42bc43e785c60b741a082e10a2a001c35e858b03a6) (q (ReplayFast.packedGroup 6 0x19143c5863b0e024d34ab48e1d1c2a26942738e290c820f2c72e86a51cfa1064212827118a2404c142905294971eec221847b09ae587438085f926961a1c2c58f7d0d42551470e44d7a72a57c423d94b309ae191470a84431c39135eaf8847b29664e5422187bb0d0e18cc70a8e1c888747f406b934b269a11ec18d8ebd27ba1c1c06b864b0c8e19143c88843011a55a42c88f8709ae55144d28a4b1c52574c20c8e7d0886190c57a44438886436275ec08d08f61eec18d86890d0e17e4380827504fa4a6c75e96151efa1e6caa251fd88f60c6c9ca81c12be2210ca59927f248658643228bdd1c2a135e8fe96152aba0dd49a1844309ae572486c56198e0217e423d87bb06361a1c7608f7d2c2a551402781df0f3558568fe96152abb557457056158886135c2c88c4b2a35135e9d2854b09ad312e1d088651c3e229414c8c4aabe31eecb0a447b8f7611ec8f686491d065864307868903a217e438085152be24e5484183fe926b1ba499340158d0a081c04f847b0c9224d45fe860f0d125c7c8c08787002959ce8418bdd09b159ae1608bdcacbb034406481e6acb74dd426c56599f9e162ab2ac7bb1d2d593e7db96ac855f0abc1038c45103608d2b22c2e12ce558e632596269b433edc6d054479f6e513c3a484d8a56b027c23d91ed08c22ff458592b50f021e1ca23563580ea0feab12cc4504695876342827b01ad586e33b96f9292213a2b0cd1ed2e5e24d2b0ad3dd0d11584639184d8ac1f1e2c3b4560d821e0072a39c78928e55826085801cac0b1c7424e55f1a106185c2e183ff23021a8400880d508020f829eec6450c8e4f72af7c69b17b9577e9db811aabb70864119858f87a2163aab6ced929ee4e5c1ed4b09961208928f0d56d15a20cac5774f7fa1b247847bf4245848a3c8aae8cc7b068d572e60c8c130a9e2cd2adec1d500f2361aad5c54b2b55126e24d915a8dff1bfcade55c9a7d615e2a09c17911113276603832319394ac69589412a47734e46ac8d5f247633e2adec60b245d3de654a8c03063e2f925f1cbff063e2f8a201c41108063de209bc6b5026d2e9e15e953c8a7b0f1c6cf8d8d0a7a2e421e3cba7078d56de3d59632ab5f150429b8d3e92cb33d46a2896525d956ae2ab8b3aaabf3024aaf8c60ab3734ecacd8d42ab532304b7785c2ab4b1b942f241ad8af206b42b9559f8c965a32acdc4f31a7d1656b2b8a0b1256134439f8594ab2f3edc7604bb998c230243b98c9e8a6314c45dc5591ad0e0c5a285c50b0e3a1332ac1c35b02f952de9ca93b29bd337a427f8de495eb1344b2b873f296e2bd2abfc32f06522dcaab9c7ab28ed55b619783291a05558635a81e7029e016aaafc21b193d557627a8d3aaaab3edc7c387970e1d551e68a801d0a16056aaa1cc092a7333d4b28831d07da327a7f5c029004e3faaa99d1e726ee1802a98c3fd18b13b366a1965b18112b667668ad8aa5b0ceca6141db87ca076aa8cd5191ee5547674b93e10d061c34322922e89db303c60684ed1825546e6098a8d09ea303a09ac6e9026a0c5c1668224aa331034858550b899a145c8d6531987ca4c62a78c2252de646d2a77d1e72b6a5bcc11254e3822e0f12a6ccd3f1a8a2ddc2a78d3f253233d2a6bd6f32b69534e16882dd06295346b408bfb1812306491d8c12983f307c26654cf840e3b8a541ca73150553363da8764a9874f84a4d54bf8d765322498c41912611cf63da873ca9732b8469f84ff1a8534be08c937c96df34bc5b7488199b631bc6b788811aa152deb228f12a95305140a38ef493d70cbc19389eaa94b1a7c7c354a1aa8a077440c5497a6b60c528f2d35b25a134860ee8d209ddb479477653638d3e4d8aa48c1dd06120a5aa47d35b0631505630e85c28fb750543ed548daad20562600ca8b09ea3002a45d6090af1463e369918e954f2a9c63e8c84a1eb48d49cb4c5797ea1c6c61e44eb89d62c72628cc5721ea3142a42c20d073256daa40c06d087d331e0b38cc6a8ff1e5c3cd84cca8f71e443c1870ea6ef175cb77450d873613642869376a8eb1e540ef84e8a8e718742f65461ac1a4df2a26c7892899517e06280cb02da021c327545b951a304c27d8c0ca89f3edc385544d8c3a4d6aa23c06d2122318c38e84e6a88b53ac8f345138f6a144aa1fc1d103c6034a5aac77f16a906de20c81b6a853000c1f0541b89a25442a0bcc450461504e10081b2a823033c06381e6a81b4d6c26c5405a9924fce1cf8293225e00d49d453f1806a08da972c01125c94fa605293e7821a05629f2c5b924054f7691794c8a7af282c00e53d18dbe0cec67853c3873e136414b935b0bc208da9dfc64b073e1eec7db84d897e32cdc4278bf0a75b0c7c5f553abaa622a6a9d4c58f046d4e8627c8cf8a71f27fc35689fca5574aac51a538d8ce205629bdc60d26ef1ca42e15375995e1b942e14d1d9026347427a8d1ea6df13442668579090a479a9b6d29d0f06535a9b4c0b3000147968f281451dd14d9e38e92029ddb479477653638f3603da9b0cfb1212612cc84c535d896212bc875535b8dce1b8c2e1464f9a2a079a21dc6530c9e10eca644f718c2e13627b7c6ff0e0a13626aacf6f0de63dc2267c71d099d1d666aa8cfe8ea31d443ac84d8a6a30e7c68a881a82af073c0ee8e3102ad4d3e6e993069def051c77b44e195920bba01dc03b09c1) (ReplayFast.packedGroup 6 0x49fc029814f01920b8c92186012b7245943c781e6899f0e2c00a44258a2600562128207002a12364bc8e1c88f7307461e8b3b099e300a221c10b128500562218425040e4fac00a927f00a6054c92182dd265611ec246808d0112033436a8843298a09b417182cd06b60d0c4a896ed256a36441fe8a0b235a4d0a246c153029e014c9f5827f0a1a210c17183432dda324c3008bdd22ca123433f80c903a61a8a246d4c51286005c752447b84f61094221867b1286005c42186790ce618cc16e932b02a6053c10393eb002a2ff428691a324ce31441fe8f7d0da609bc17182cd06b23ac44a891cf144e36446e5848d1b19110e21282070886022423d958b0d89133e1b585be88f709ec221c425040e4fac00a8bfd05ba14342218685268a09fc421862f2c8a081c029814f02a6032417181e7197201cc2bc8edd099e11ea221c425040e5914212801505ba14340a784430cea109400a82dd0a1a4fac0a7884303a6054c22180c90cfa0b8c351ccb90af246b4351901288874fac42181d30c664cac933928b16aa250c40d88cd1416110a286c2070a1a3ab40a9922c88f7243c38e90d8888734fc67f8c6b18260a6498841d383a6304a212d3eb002a110c3dd8425011a022423d87010e0e210c6758e831d2e4cac13682e1059a3a543c586772b2a2f74770835b291625442688dcb1b22363274ac5f90f763b044a88d911d2a4ccc91e53438b7e3632999c57d0af21334142948b0c3a3e1a74acd91117a326c26c84d11d2a37945d485571b19414e87f94109d2f09dc2124ceb84f610923a2d0830d4d11ee22187bb08f6109404684430f764fac00a831b0c3e18cc13e932b289e1aa46bb87451701109622187bb27d600542128e831d2e414c380870705ba4cac13f82e119d650fc26b963d108618bc2c58ec1210625442bc8d91247b16fc2688d8c99d7109416e82cd20a609fc221870124fe210c9ca9243247a1e2c322867719d548f63dd8ec104d218648fec21f09b143668ad8d8ca0a7110c5cb842588861eec9f580150c6610942fc87010e0e19ec33980d72346210c26c8f870382420c3cd85790992577c809d15b1ab1109631984430f7610923a2cd3f19fe155c3a24ff3a742340a75ed5a923cd39762c8950710ca22941b58e5386ca3372267c179003a15e4267459597ba505200ac0151ca6397404481691a2a165275ad235248539f67e787072455397672980151c3a05a2289c6370a25394e00a86371ca6033439e4e53802a18dc0b4820700a6053c729827f05c653343c79559298a1c7c390927f0192170c92193329ca70e2c00a42718f6a3a5c3418645297d05a631b91c5068e0e2c36485131f9e533200ac16904e2022468a80150b2b081c91e41698b2a005672e80152dda09c4103859100a6210c95a94b302d203340468089232a1b54171827b1c2a53145058e5282d3005493f924304e2053c0298e5d05ba081c2c88e7d0cf6032413f860126ee45940f383d12ca605a46394e7d802a397413882dd1ebe081c02992b52966210c0a9814f2dda250c00b82e3059a38547588591144e394e8d68e7c98e731bc10d8ca8989701cc1344b75989622946828369197d2c5e10392d529b6026404d93e68d1b16449cd8b74802b09c400a82070d1a25e604486c585c2378a346c0150b2b387413844cb981a13e460b4015802a0324230827102a6053c72e82070b22132c9f093451972079c0b685790b2a210c3464595829e39f427394df0e3a16e424e44cb802a0324066846104e2053c2c886330cfa19d44218595099654d47be86e52702139c1fc84891dba30dc8e78b1704de01e2265c153029e4cec4bc84cb0f2a4fdc2f286c51ef9132e1038cb903ce3ad40b68579099525e60a9814f040e13442668eb50f2a4fdc2f28f7d291624ae1c48f5e8b2b005413888430cea19f4064814f1cba165473e84e7043e1a8e1038cb91a39165600a86750cfa18cc72e87890f2a4dd473e40158d0a09ec342863304e2250c00b801507fa210c5aa8153029e39742c8926726a21a8c0e08a0b0b2a1a3617184d08b2b2d542c895c50832282c9fa88430f9639f499384e707c657b47eb868d141624ac7298595181a086c63946a3838a1a8c73e848f12f2133273ec5912a2139761a18270983f307c2684e1d840e5912628d1a324ce4d8a286c207011a56cca6d809901364e32138c27108874f141a342858afa14642664271a78a0a145cb850d04e219dc38087bb050a3a5c22184d708c20e7c94d92432c3652442c5862f2db2557484190ff2b92210ca08890e8a1b09c41428b970cee1eec3808e970a1a1c1c22184d708c20c6c170884305ba387406780c71cba1e3c84195c909a234742c895452c2a314272ec21f0b15387638087bb1d2e50fc13f858b0c5e18648418f872b921e6c48795452ab9347638e8b0c98a355148ad8d1c972f1eec23d4b7596ea1cfa541c36515050a163198fb704e219ec3dd828496eb151c2a48b9695eb152c2a78b769497152c2a68b7489af3fccad9444384e211843dd831b019a4e5422185f90e0219dc33d94b324fe143492184d72782585470e44d7871209fc170826928ae186458b44438f76110c23dd3dd0d05110e3dd8633084b3edc142c2e30e1500663d180190b3109c69e284d708f6292c22181c12c3a035c2c8952f2b820224aca8bdd0c96))) (q (ReplayFast.packedGroup 6 0x9dc9a7473d88861cf457f873d088658f4a1f81691f9e15fcadc473d888649fc92181690c6e1ed47418843002a0bec28996ed0d7619dc890821f09b21c8c1fc910d18991aee0b486370e79144e22181690f6a210c00a85f91f9e144c33b91fd02d2110c7e786fd2b71144e31b87b5248e45a432286bb0e1d110e2898168883309b494d4169888605a432384190c01110e0b484190886022400a8a0b019e033430085d70baa32ea505ca0b0d0e1e1c2218089002a2a0c10389bf1a2a459c0629546950705a42218a0b22d2106404486010bae4eca539d41303cd282e13d84428833110c04681690f7617e420c839f2536192c921895d04ea1a1cb6c862b20a64efa292c32914e62a0a20cc4430a4a033c20c8be3002a022417d8f77240114965f18419002a0becab49167240110663dd85251d0605a4221808d002a0bec5f1827704da2dbc33b844123ee17e4130841917e21354494835f294658d430e441998a22dd430e872d210625442bc841914152dd662891a529462dd2643ca7315e1314680e8f21047a3f7a5b7c1690f76149400a8b6e97e31104ae58c1310ca2fea5f1c7bb0a4a05a42218015019a2dbe343864504c114960b48633002a0982221c1690886149457fc01529b659dca994af997e2308a562caf9158a2bfc4278a7894173ca4813823d1fc91496221801505f659dc900801502d2110c06b963d0cfe50fcaaa852512bb097c94d4525802a05a422180d70cf60bec8fb8b6f12b9110e505801505f65a0400a82fb02d249fc92185250886257613f884312ba31325a1cbe31521282e0b4801524fe490c17d8c4d0a4a110c13f801502d2098430c826516861eec741862f10860bec48792011dba24ac5054b43802a210c4ae927f18a109862fc87bb04c1110e0b4867b234619e43398633002a55542214525802a0bec5a185252d012ad6569831d1569149600a82fb02d249fc9218c4d02d20b9c174837504d60e2413c87bb1d062d0c421927f2486005417d870f20de500c3c886dd0db23edc8b4861d01a2032464d84d12402327400b83f72406456c6698d5718ca351c2928d58956f0ca418e8ab6968705a413c884324fe490c00a82fb05d20b9c5a1846129662dbcb7686010baa313488683fd07f24e54886950b18ef4c9ca884b6f82d22d0c33b867f04f2210c17382e904d60e2400a8b6f0e1e41bc7db861d193613449b08d3896df09e400a8843221a2d0c22082e705d20e241b182fb193613449b0923a8887559c2214b43968605a4ab380150887110ca994b4384f200548b482e912f31eec387495dac3e31dc88644cb89d24eba23dc51d294d0d762fc86790c660982127c299049d09867db914282d3005417d84cb250e0984046808912f2321c5a1835d0d0a31a4aac844104da210ca51835b234a05a448082d71e5905a62bc816908f61064849435d84f6098600a8b6f190e2574a31955909960d7413f94c304c24f84a6d82d7247247fcb258bf9222e4eca5b7c95d29b6518c265801504f209bc42194a306be0d6426b82d905ae4b8491c946082d315e46528dcb083205a45b74dcb9e52409c12590a499d72cd460c836b17f52576265839b002a257434293e1190e09fc13094c30192034464e8b3092bb0e6c00a863304f209bca518ceb08c2034406486750cfa529c61b8bfd193a2572675cb5524ce57d264ec0532a8d321e1ba84ca97fb18cc92844cb990e132c0448b43002a0bec64e8685019e2ff47bb890097fb132c64e8685019e11049f08c87011202345a1801505f62ff488b8cbb9eee4eca652d087203a092c7904c9d84f6132a643c4cb12f309ecac544cb9686005417d8979099659dc48046438c8633d2265c4cb12f2536c9f08b43002a459cb258bf9222e56fa4bcc01505f62d0cb4084cb0d0a0324068934518d200544bc827f108618bc8868c8727ea00c4583825d2a8d321e00a8c5185f6490c626cbb919e925e65a184cb12f21a1406893e1002a0ba413582e710862cc40ad812b1dce326ca0d4979a7c20e247af8b30899718cc13c826f2536132cb1080d7287e536c220867d09ae25e25fecbf909aa53425fccf012cf925e65a1801505f6459c8ff964b12f2445c75e4979ac822d5c4bc89511cba2e7e57a8d04969f3fb47e882432071110e10395670885132e00a82fb16865a0413c826f16864a6c5a7801505f62e7c22080d117f2132cb254bf9a7ea2d5c5bac951114a2dd42a6854f1a891e3e095878f264d2e7e3e595671662081c221c44302b52cc602d8033296d25e6598897896af3f7c80e823f210d20be84f882f20452d3e31981c11ebe19d433e939512bb016c019802f23ce4ecc3c7c7952b5113564ae878e8997594c095815b01f2045c2658c3d17ea30746018b3b2ce21e94ad584d4968700545a194c295bf327456f4a8386522a0c5674b4ba75a2a6a5a1c633002a4942598c29906d60d94626497985322d0c1b38b4e92bb25741b5836517f11e3e5a08b3116651a8e2a985571bc9076e161835882d305a41b58cbb187a37346438da91c06086c14c931882d32e445ab8b3b173e2d2c0b481db176d0b16162835a899f07bc212c7a525cd05a65a58299167500569f580150f6a18dc2678169040e1cf4212808d011203346f18d15194a045c286c76b21ee15d2212c0150c6e10942678e7d0e7a05a41038e1d04fe) (q (ReplayFast.packedGroup 6 0xb8413c833b205e3cb4b2b8c6520923034650821b08fd3cb625082cd05c209e419d9049205e557c23f4f2b86d632fa75ec5c514a53ac635f90f297c3407c7e982432091026e04d8be09b1f363451f84551b1d29e653c904c9b4b36941538d0c9b0309bc75e4c8b854e2892644c0ed2bed2d763d9944696932d2459c4a79895a411a382cb5d175a0d9c5b6447f9ea63e3c23f8181001a23ca37fc1d103611a0638286fe88ff3e3c7ed847f1f990706340805d27761a0413c805d237e1e0c5b791c519860704064805b0066132ea0f93a283831a0413c805d237e1e048e282cd19860b841069567038203647588a7907c6132a53cced3144e1d045ca8a7909fe2e42506ca0d1b0129a682f90290de640b2507ca69053a0aa45074a6994d60a6c6454a0d94d20a741548a0c94d3322414d8a689b03360461f4f299c5e10f2780cec3052d3b867ad80231f3d3b066048d430bd6350275eca5316c32d8494e8eb581da18e2756d3b71b0e2c1cb4490729d2f4784b374e95a7063b525a6cb2d05322d32741cb2d053a2d126e5c54f16511a065b78603108601746e58b6f04de1a044808cdf293e294c80f4cdfa7ee00c49fa809d05291a06aa6827904de01746e58b6f160e53aca4f8bb3275e1a045299029203a460c66f878122e139f611585c29cbb4d6c7c44e3d9b0e0c426e5cdcb068e01741708e5d05c6210c71e4e5d841e0e743db926901da4a4434086e915ad38f65b782cd0c7216f45b08b09276e38763408e1189a213342af849e99bf481c66f85eb242d373630586389b970d1c9d7972f2369126e250849a9a5b1e944b84b1d8d3e2c72684c5cf1fa533567be93e095f341247cf903f208240048179019209a0edc3048af899a70dfc1a34cbb839a06c25f8c7bb1d8125b6153896c935707d45f842af88820aba426c29f1c791dc614f877086431914190472b8aae2132394c5bd13550b1639482c48c9b1934395481b873e206a64ec1291c2131a631885c28b1f08642c74bff8bc2136203ec44d00f9088601082208957183c5e440e38956038a48bc39f122d2fc631f8d0897c700547954bcf802a4d7a190c7c106412f360799704909b0da44264ba393ea3072203cff11fde101c7aa4b6f802a017258ecf7d17ba179257cc5c715b30d2c5d146a38d1a1a8c5d44a05940a2f32525d3a5149615342a58329168128a61978a28956b453c115953e952304640474a07a6ba33524aec1ff245a454a207c40f2125106e20d8c95064a348a460d153011d1dce3e191f88e7b38c46904697940e1a5a35dc4cd09a2159c24f469797fe27dc14f8bce8a27319467c87731941125689b829b054a313a247c2a5226d118657c8c1c82630a9467a40c780b64edc0be86b4802b4fac00a409ba2d62ad200ac01508c204c409686d5002a11840638131013649c402d94da88c3031c00a809b08230cec47c40c7818e00541ce841102522f8c00a84110136123c3198460891f104400a809b22d254f2208c0150136104420ccb0923cd104620c80c6860f361c18a40f18e7a1aea063c09b002a0c1ca6d80f1018e18cc19c9496818f031c078c0f1060f0c1c2088633002a026c230d35b2a79104618380c7802a031c04d93e12a790c1e0638306880742cc2088f72860f026c00a939500b62c1c6c394e5272e4f843718f7c855f100c7bf40c78136005406394db02db43d430040f181ae118400a809b29dd031e00a80c71d6a079488040c7818e00542308a90818f026c00a839d24ce559c063805310364ae497840c781e2031c319956701360054960816c81e3031c319956701360054078816d83ca523a078c0c70cf219cc70586330c6e559c4218015073a4e0c921809d04564f0c2e186970d42420c460857909922c72063d56724ce026c00a839d298a45a418c94e5062a1764157959f2576257417185c31daa1a9c24a848f1639026e0b683070a26026c00a839d0dbe023406380891b0e033c0f380f10daa54b443dc7bb0cee43fc26c4307802a026c289952d02da005404d86df0f76144c1ce867709b21a7c7c3861905a209fa0b6c09b0f76144c00a966b0d0d026e2898015060e2b645b793e1057a081c04d80cd05ae21ea04dc20702da4b5404d8099059a3b8a0b6c129073a05b4a69827e97c75044066833923a52dbe1838015246a44020b6c0c92cba32e4039816d2d212b6600a8307057e250a183cad923da00542898c6908c245a41838b6f29ee4a0c12e803d1d952dd67ad90430826412a5b7c5d7062e53ac09883e0860f0c141839590881f423c207909696670cb45994aff802208d256cc01529ae00541669444952352ccada4a83985a2ffc1968a9092231eec33994a48a2709ec00a8513040e04a4319935b0c6e0e74a9b8339057e0af47be8bdd257a250c117867d09b21cc44888edd299d144e00a86330a262b649288a8295b318cc9ad839d0ce619e433d869f2ace3df42ec83169507144c00a863326b60b047be8a8329b60c5c2f195b495070054583918294170cac1948aaa8e7b2b64194832f1a591aee6018c3b065a2a52289c015060a0c1c319935b2b210bee84984111ecd05a63cd84e6802b005417d81690a265a02221cc2d273a2ffa0b4c73d0112005435d8169040e3dda0b4c44302d21cf404486010bae17549d946bb8e7a033435d416982d218dc39e84430bf2) (ReplayFast.packedGroup 6 0xd9c5f74ce79a0a33fc29a8cfc889335646ad8cf90892351a267c36b099d32ee67c8d5f06d62dea5b9c4d512a617ac5b14b078e0a0dac1b28ce6855f0abc7568f7e8893112470f4997932e2ea256cc4a52169197e3d687a11bc9032e5b18b72818f061c0c08fc080b7075465d400d80ba005400680c707320e7cb30400d818e0e741cc800d24023982006c0c7001a09ec73c826d1caa181c1e8805b006639bc2e883b705c20b8c16e8e2b1cf6398c16685c915b2397a063c00d00ba032c00a8b07018e0b9c17083ad0cbe09b493596608cbf003402d802f00ba031c1708b0705ae0c4406582e7075a0bb413d80cd002a197c42190d88cbf180c4809023205a40a4815865f0de635e2063c843018e003402e80cd1bea360228dc4d10a3613326c0c0c7210e003402e805b006600bc02780cb278e017400a8d80a10f031c02e800d00b600bc583827722364364006827b00b600cc017804f00ba03349db939505c6595c6458e9322ca4332063c0c7001a017406685a9018e01749dd805d00b600cc01795b52b7e1e0484340c7818e47b4006805b00ba005406680cb23c147b602e801500b600cc9ca966125ca1e449d951e1acc21a2c3c192e4818f210c74b901f001a016c019939500ba03340658b07005e478434587812782168c046834718f6031c2af95baa3c33a5cada8347203d30ce36584d0955306940cd81e686f70dec16548318f22513214ccc3310622aa414c8adaa37f0c8c65e4af78c8e17920b0c7490b1e05824adc7bd15ed20c6153895a855b20c415651839e9e3f142068fbaa2d73dc41fc51678b7a0fe266fccdf293d459626684d11792145ca63451b8a36127a8a1d04d0de64122465c579119544de7b883fea24313442b594591c213f6e7ad91f1208d2d767ed90408bbb17745ae46138c26185c2c589e8a2271ecc3865101a8f6554a6f7cdef152d43de2288de0a1eb1ee4b084c5b98b613427b8c6131ee14336a6a8ae485930b2418c44998a2e1262756cf7b08164332752c25b293d38763c293a8937326e47618b5c9b03546c3ac82a729f5322eaae8d3e8997522c26640d1a54a56a2006c84316de132c02e800d01a24e549db8b071da6322cb579660996f444c7b34c8ba0e655d4645400d801a2dbc02e84cb01a24eecb30493b8ada4a9a006cb0709964e5402e800d03763ab449d949f120209bc8864c4b97da0a845e344cb81a20f8c9db939500ba00345b784cb05c60b7417082cd00b62c1c769802f196e0d046c28dc318b2243c70e8c4b0f7a013c87a85b90b7a17fca274c4b9b0a0b3416e8d8108ca1e443c580ed0c2a38bc625948b0d4d38768399575299132de02d802f276e01747698b07059a0b7417184cb01a20f8c9ca800d16de36146e18c591d4a32dc1a390871986387265bcc59059a0b8416e9591026a2e743c88cb71b013a960dd929f1e0132262a68b86899703441f193b700ba2dbc16e8ed319123a948e2928f2396132a752cb6f00ba322475280d0a1eb3844901915b18a53ad66078c1709ee2a3265bce112b752be63ba92ec81a3017475a80d1196e4f1c57c805b160e00bc86cc817214b480480f509f8f664cf265bcaf900ba4eec5a6ce97203d2be657c800d1fb641049ca82dd059a2c1c6e18d8495f33ad49ca8b6f15f2183ca438a5d08522d34a0f8fb70f661c8c8fe4b4d80ba3ad49ca8af9290e117c5b78b4d270e507a57cd72f00ba3ad40649395001a2dbc988909f05c60b7417082cd160e322421f8af90e023f3465b821f1fc9427eb97805d1d6a03249ca8b6f0c06322421f82e305ba0b841668b0715f123a66bc8aef11d2340a843c34719a646fa82fc4272892503a75ad39500ba00345b78b751d32521c307972f1d6a5ca2829d4752cb53f2e1ce940c9f1742fc7c581811f9540fe194831d157d404e3d9847499e33edc6784dc39b863132134c61b04d2293ca414fdb9fb6412a7f7c9b91c813fb60bc852b00f24f5a741ce6927152cb631a935b1fc925ee4bd8e83054e2cb27f2c0ed15ad3426901915a95f3412413794871a122be27efc57b295a13327edc40d1eb515a62b481b896972d2c56f4e7d84be39f27aec38b26593ac636f8eca991741cc7588f00801b210c0068c8b1eb93f362db85fe9ebb3d745b78f549f4718bc94e4f8f902e48027aec00d203e3d4eb288c089d7b13dc5704c8ba7760172006c2e300192cc61548c8a801b2dbc5988341001a01745838f532aea3af2629cc532cd13a969ca93b720e659820e0cd5b181a0a9c67c400d83820b7417082e316621bac4219657205e413482585c90e6e003447986b898970b7413f8ea502de312a70ec7831b03119421f8c4da906293c7674b3190860b7402d802f276e2c1c17082e31662330c1a38135173a3872598c05d169a0d1c8df878116612d3602d80332b6925ee5a68b708f7f31e463a84ff154500367ad8f9f0302003223fc97b1a7d07065b781c100ba11fc62687bf1b01325664a8c069eab302467a82a71a813d4e52994c90b8932561508bd8989b07041a0847f00ba2dbc6c04b43a8ba17fa55bcb43156e325419188128a27144c606447f88fe2c1c0e0805b005e205c137926b0f7e3132796cf5d1f460604819447f85c62c1c9db81c116de09bc02d926b005e210c170847f0bfe16dc2dc93772cae34e426684d1093e159431c447f859a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c30c4a838db6485a4fad03d20761cd481b49c780ce52024c8c0771b8519064f789dd06d627fa2f6ca77170213fc5c2459f83ba56f2289cb3f064e2cba22dc07103cd115e34f879705dd10060fd81f1138d0fe64fa8ba287cf05341f383f786ba2ff21f3c9911a46053433d86790ce6479c9be96ed0c02382ca9985ed03ba52e413d93a708ae0fe452a42bb9a22343427f8ad28563418c74b414d85621dcc0ae82bb029a4f84a4d82d725a25a02158c2bb029a4f84a4d955905620fdc3e083b512321a0c2c789010c8a0f9cab542bb829a55649f082b104320f4420091d305761f041058919251d0aee200877323fa05748e9814d27c2526caac868505622a0c93192850f6a097415d821907a2178499392d9007a445c22d810d25a21904af64401829a4f84aac801507ee0ed448c851287ef05349f0949b0562479c9be8e5f0bc2192c243848907ee13a401c8ed487ef167c2009116856305349f0949b05621dcc95e9681056247f489e877315050ac60a693e12936384c3e083b507ee240418982c105610fde0a693e12ab2384c48c83b529362fe43e0814d253645c41fb4e13829a4f84a4d8e13132326448f34e13829a4f84a4d8d2397f2592a4c8d4eb20c624021fbc0151812305c5fd89f117962cd403f87ab132221843f892ff0882111c8dd8c0a864320e40474213a12e424c20a8f66829b210c10985f9254a348c109814d0f820ed419085a52e0207347c74321864205341098e1323a605748fe820b258a057c33b812705da4f648378fb702263b8cadc857b04ca4b041fb80789c27348c109814d0f824bb41da92008643053410985f90f8245242de832123da014470985a5039607340e7803f0d9630cc26480eb003a127c1fb90de9c2705343e082130bf200548a4817523da191434383210b7a16742af8e1328064a7c08b814d0f82084c69183b51cc9384e36582129a47210c10985f9029a1f04709821925e20f4433b92b50bee1e5c25c8d230802077416c88f89c27084c691817504c1348e0a683b515070054289d01f092b125470942139086084c0a683b50a26474c8fe820b1c665a02289c14d076a3a5c109c14d1506324cb768677076a1f0430092350426348cadd815d23fa44d4905913d05da33a42894d238bae17549bb950d09c6414c0e685190b49084eaa5923504263f8475a4213829a1f048b88a830c02175c2ea92352dda11741da90e5236a4ddc1fc81cd03ba49a489e82131fc2443413b8ceb21012a0e0a687c10d160744a6286d30c0105a69bb85c30bda05a2514c07f2b6d20f6541966310260cbc691448f891e0ca4514448f939e0cac4ed421395c2557c64f8d4319ea2c1c41e414d829a05748fe919b0426176424791f925e208cc33b9285247a4ad263bc64b1d29100673e92848427210c109848f2caa0534200815d022e3c0c2764c5184c657d2109c48f2caa0534200877302ba474c0858261022e044c2de920309da0bb416b82e719d2084c9a7870518a1123e0a6815d022e18042ea85d718ed05362479655029a4a9610c92f107a219dc95a923d0dfa12e416c92a52ad505360a69319091d3c0e995823b048e3c0a995cf1104823f4a98cc7bb171a4bb490052f1acaa1eecb6791690d0e47dcab595ef0e1d0536978848f2caa4c6433b814d256b1eec837870f0f0a3edc95a8232829b08641e885f70d9612e40a68b88a63359543dd96cf0d0e397c5c486452291384e70989f0a5e3123c3dd92f12a361b7438786cb28b54bc64218fe0a5db1b7c8bc82d90e1d123e831848f1202479c91a94ea891f418cb259507246a54cc0ee8843227a418c00a848f203d4b9e087858ca58301b4132861ca54b192c9c192a4a56b097c25c52a59d96005c76a50cd8c96434281fc48709993f8680f8f23047a3f82732d2010dbe55425c4ce65219900de01b805093eb27d45c489f896c7425cace908e92a3254464384ff01972d8c0654b4b8f5e1b4226dc48509b645aa56fcadf207e2d2a94fc4cd1c22548426046198c321cc294dcc0d151a13f460b528f8b1e5892943c4f7174949de00a8602862f5bcc18b526b807610fa923c12b236a5bbc11b52438ebe15f291ec615245d48ee00a844aa3f31eec8fc519b83a2077c0af44018f760574095919b0dba10048e081d10d3259cc25f5239802a119a90bc7890db216528ffd3272ca532b65ae8caca3fb073c93b51f9a4e21b7c16d870e88c71eb423151f1887a477e05392b89ed7477c7b59022a3db1b74aa84ed98da6170a18bd4eb07b63b642ef8316a3c330244f884511825436686c8a8c99530c8c1978ca8a23727244fe832d13dd43665ef8327182d38a626684d109b638a27cdd4a91f3512e62ec84b8a16b4e9494c508795660c945774f7f8022004c9d880029d5b4d6c1894e79a09a3e7ca4c90189cc755ac8fb46158c2a18642bf46b9a60e1e2483646b38db617fa2d7c6b90b5e1aca730cc45257117868a2911709c613942f0862a9cbf275c11894f7046604ccb7742fb85f6423a5b9c4d512a62dcc2f580ca9cab2ea468f836519c53816b1483ab2b8e3812298c9250a8e14c2065c0cb199a0da469a411dabba359c1ac4097812e12bc08e4df58c4a3b5a662cd4315c213dc69d4b079a8a33d41b58b768e0b2c1c3828d2506d233124b6cd471aba30346ad8cf90c7a25b26c0cc1917f6) (ReplayFast.packedGroup 6 0x1cfe4f88bfb055630522eec1ff0ce2378a29ec21907a218d42ee8fee878f0f1c39f853c887310e421b80a72cc9289e15482a51a0127864a984d514560aa44f042cfa5065bcc74d963705210a1682396851eb5028616780a104f20a14513946318020b847ba82e3059a0d646d08c9b2cad36863828c53205d300617180a1144e09e41708f7501ae1104a318285059e0c6c26884cd0a5e18e42bc930d090a22948178f2f2172064c12588651801289e14282cf283e315423790431d32442221dc8a5205d0a1616782852bee4a72142c27901420b3c170828508760b24afb912e88770b8c13c82e1059a4df4aa0835b1b410a16167827905c20b8c142945d28b23744164c1d7039e06c2142c2cf05c213442668285144e10ea142c2cf01420b8426884cd068e0b24114828485933f8c1644c9b832613ec14c42858af2289c64d8285135a3fb2050c2cf05c2475c95f92d504f24d2405091d705c60b341ac8da1914a36445bd8a311abe35646ad92d319f1028617091d704f24d2495f92d5059e0b341ac941f114a11bc6d0911f014231548174da18872441c859443b887620a64d6912e88333b4c96a40a18522073c0ee80a127d10b3e31a82e31b4209e4167841905c60b8418d834723ae4d2441496750c3e2d8662a9657169520a65b092832c5a590cb2b8d3109f22cc46b9441985c20b3c13c86351b8e3724b27834723ae0b8c8d693490aca1064b3a8c5508de20a48a1938490533cb4414441996c24a0c79593f318561e44329844b2a9e566c74c90db1a623d1cb2942c99d360a440ee82c913590b3e19d833926fa0ce416682e305c218d49ad8dc71b9210641ce84d906723b0c16791e69e8f092c3798f469e574a0c795820708d53caeaab92dc9ca7528ca3e83fe914b22947298f2b06920da44524e079a0235ec1b58b8294cf53dc1189627006a10fa414cb53168e2e144f18b3510522e0a500c35903aa2802463cb2b0a9e2a02353c63f118d167e53384531c0d0c662cf83188caf028c8b144878c16195c26c42cf859e121c3535109a212350247bc78311ed04462b587b724d2543c26495ff2162073408887230e3e127cb7783d719790b3e1678728a1bf1bcc2d747d18f021f42771d5111dc64df27accf5913b937e69cb8346997b56c42344c8f8b1e3902083c63f020d068e76384e68333068c0cc81e696b31d3c3508df89683175456b4a1f96b232f41b48c8e94332d0463249e7943e279c1b28a1896972dec67c8d5b1a7231945a58a3098df528c3824b2d873a2cb203cc07918c50e961b383a491d331bc6bc863f11d142de56e8b2b06d62a02858cdd30ecd3a3e3918e8ea15b28f46bd844d1aa542a651e84531af52d066ad8cf916f618fcb414927924e15542a98c22924f2d042a88b368947128c4934fe1a1523f845b984ad21dd42a685b8b7321cd394e7298d049e53077479450a7990e13544cbc04513bd14f61e389970a7942665728c0d212f01145184fe1895a42f27b3c12b09ce1e047b34d1f9a3e2ea41b58de49f1f086488b83d109d21e040684f8da94657b47c64927924e43aa7c6c35b06b21a84a7f4f6983ea18fca374bbf8bd619aa5dbc5eb23091cfe29e85390aa62eda293c1710a4d14ee5df853b176d1a8e351873e9ecf1e243c8965a9eb327fc1b489ec9e6301fc05e4f0386b60d64a3e81731e06307a790d2930cd52eae9438baa9e0713a489487892b053bbe1a1800c9dc74764763c7890f221e54b2d48898c1e2222743c339001939967608cf518c234fc604824f193d29ce307842b14e530a658d85c297e72c1ca6c4b3986562a024fbc2bd174e1e241ad44db8c2e465223dc2330b1e1c9410c83d1046608c4a0b858f0022004c763435d89b645ba0a6c35d08f62ff40a6494f802a0f0e1e1868486bb11ec3dd835d0bf2053433986331efa3edc387919b0f2d253600a86591672253c4fb894d185230bc1c98bf288f70d74ab1847a88871014858441b8836110a3b9cddd2e690f0e1e1846688f711ec31b814c88f70d743b9847b1cca053223dc14d08f60d743b9815d23a609bc13c82d721020d6426a447b88f63c0c5fc4e658c662954b404e138dee1be47c64dc384161f042d24d23822e5682686d01d1e4202cc7b2447b88f619ec0a6422181c20882646c3f10ae92e8e105969881733cc405b80b91ddd2cbe3da8efd0d0d2c767ac9033016a3c3a23dc35d0ee611ec58e968088f72cbc0a6826f234e09e431b8f6b06ba1dcc00a847b022e0bb480f8fe10d2e4e3c84c447b802a3a1c33c86730ee638dc22b8f7d0bae1b4c80f8f2908f6281258ed2bd0dc617547be916894ab4d6c95e447b85f611ec52a4a01a8fa0d640eb911089b7022c1f3cd1524190d761ae814d0c6649440a6835d0c66136c1f387c11402117433a83b512020e749ad8313062e2c72500c35d09b60f9c3e083b50f960714aa4890089b70f9c5d1835d002a05345fc89f1165e19d422e8633191a1f049288eb5253628046868f7d0b4a32dcad285df039a074426d84e69a1b302c8b8855f166a529c608807f07ca3da2646c35d17f230221aec14d06ba0f9c1da8e971919206602883e10022029c52e8818991b053433d8ba3802a2cbc7b58fe113e12cbe13d814c891f123c88d4ad397ba1a1a557d0a9215a1ce485346198c320ca41918c8c8c332b0418e8aae86af)) (q (ReplayFast.packedGroup 6 0x5a521cdc4ab014238c41cd80330f310e6e1718e31014200cc255945d07be117c3f580cd1ce6053c0a9839b125638a21cdce31014239cc19c91170b8a2f4401984ab0fd60324066815528ba0f7c213839b07c6054cb2b82791ebe36823f5d45d28551e66a2e941f0fd50e6e1cd8c371ace4022329cd5b0bd63572255c4ab068639ca255c27b143203b46e68a190956194c2b7957d0f06028430f8e5b02a605541e0960b16c1194e3cc87830c6a19540768469277a1a2cb5d81cd01a256ea255ca190f2202846e68653001a21cc31a8153264e5984076846f249e12acacd46538c6a028432a865308ca00340a9815510e62f8c39f8937249e12aa50cca732afa1edc6e686350142187c18d856f1cca083c9a0929124d21104064875b0e9e414c79095bb02a6014cb2b93c314313c86add805327865982732c7b701423994771d3bd001939962b7957d0f6e028430f84691ce6054c0aa83c11966169429e8fe294e7373431a80a11cca47147718e73029e05540298a732e5224dc7909455119a4a2a790c27b1d3124de69f8d411a8633d460489371a6d29ce23280c9087e087c5394ee3a38a0284739814f2cc20e7c04e929d103632e413a853d08ca499a739c00d0141399631a80a108de2a94732905500ba054c9278ec104f612ae1428e990eb61d5c90984ab1dc5399672d88730e7d396e02e80a09ba303448f34dcd81423bbc05080330c6a37446e687b71c62083c0068153078232cc9a085a52a0a5a54066875b294e595c72d8d389b9b38c407680a11c6247146e88635063639cc13d800d029e01048d192671b9a206c1428e871cc939ce30f844108ca03342138e5b1a7e350467a8ec11e4245da72dd311043e3732718d5e3014137461f180a09b9b1d3c3ab965b163650aa20cc09d25062f3a0acc20729b6056408584189b930b3ca1c4d89a596096c9794bd984de0b3a507ca0f17b2310415189fe844b0894ab64cbb899232ec24f43ddad46029405483dc990309bc9414aa7a782127a050caa7168602825a5cfb502863cba553caa70ade2a9c3db80a10bfe5a4c2ea8b4b25222b5c13d943e9697028455385f50c0655f439f87072d26187c64082e104de543c1498b4a99030b84b2b4c7d839e1692553c0a11b122d0a4ecc3450c05272e4ec829d139523a65538c7d11d22aaa63ecaa718fa320258ec0b9163924ee49d82969b8f06140c38f509b130284a5880a1178236241c7808d2b6650fc885874f0eae371a6c4c27b1b11371e36985fe9b132f0406b8441287e028430f831b0c065a4c2fa87070e02171456b966114f20b8450c84d11b8e37248c74cc58e921d4c4374cbbabca13425e0c46f154a1cfc8214ad983ae10fa11fcd891d9d02860508cc3047d12267a280b31f0908fe050837f047d0ece4d682908407080c314423f814208fc13d9484847f028419f82e301420d0417083b328ba2a9423780a1066e09ec137941f2bee4df426691e72972592c244823f04663aa48974aa5a2124414229844f146d101e16794f687670b8c31a80a10f72513c1d981cd0732101c1708dc923ce55940688bc12cb5101e05086350f72513c9be423f880e3a6411f90da92db125c8ad46bb8a161aea474c4f309fe2a92050c2e304f209ec050411195b242f2050c8e901420444105964491d309ec474811101423154170896c9373557c7608fd892db082c30f815927c6595c092805b22422d2a49dce31257d23a649d88e9022124ee088833912765174a2c8237006a374249dc0a102221cfc1a1831b078209bc17092832cae58b2474c26f05c24afc148411184f20442157c2af1a7109a658889d50556204a088c2e304f6044405082691a56518cb30826f05c218e47ba930d087509a61348c5502225164050861f063626e413782e1059a18e489c902f114a08149a3893b132a3c4424e927b146201145724269822209a40bac1750c7109a617188e909ae23a44b6966104d2044413d82cd28c640bc1ac88a491d325b4b3080a104d20444474820504f60b8449d93932cae40bc7888c0d212e39ca474d66129ee0b841669657205e32ec452835903aa3c0a134c96d04ea044413443058f7a513a134c31b2cc253dc30f945d0466396c11a8305236a3314008826920923a6482686f3088223a24b6c2e312d934ae107955692db0444050861f04de09ec17082cd250637341a38d2b045204742688dcf1fc21c144b64dcd8f7a0cecaa094049a570444a0f928304320f44050834706162cb48cb873f29e23a646624b2d8b363732254d045209a12a48234b09903e023a513d36b0b8a11a24dccc15181226e422989f0927b24f41be473f8e7e289c51c82a7143526e6b308a8d17f630547b48bca8a7b4a0ca418ea682230e2c05087b70c6a04444dc83470a7a4d6c34581cd2b2126e67db96468a7b02844dc856f0f6e187c1a3853d2a0a0b84171950f16c126e63db8635073e4dac4dc834726b614f42d0868b15ae07345ce8ec28a7b11a45968cbc8223028429e8111068e0c146958b092b7534ae088853d0f6e18d41158dd31f963f9c6954fe38eb62d82088d6bb191e04427a3cfe50eae3b1a796c6f30d61028613780a09e570664b96447fa20611fc227964c920b5164a2e89051da757dc21f40a184f6028264dc08b0039177604585dc991f1d243a986c3191d300610c83d125cd) (q (ReplayFast.packedGroup 6 0xf1e1328e732676109c0648207091a26fca159547019a30dc06c85b926ce0f142ef845f07ba4acc49783df07c600547a6892b09360bb40ad81d50a5a0f1c2ba90491fae409c12184ec89371c44534853b16b6481c0658d6916b9099673980c904ca04ac9938eb70dc2232a132ce730192081c24689bf2a8e005c06c83c5277609940a5876d05da0b5c65c8073121a126ca9b89ad1715126e388801519be2d6cb408ce884cb123473980cd019203641e28f4d2776081c4df9547002e00540ad914719be4fd424d8e4d129253a435f892d0b860994773860f04fd252600a89488a7714ecb21494996b65a044a4449b8e220bbc24d8b5a99bf097466f4f4da776081c06c801505ce0ba413591470e22337c5ad96612cad3c663928edd8f6e1d92739c48d137e081c0af81250daa59da246c0d9078a1232725d0492cae194a1f0cb1b07c130f667c8e1f1ab1123600a96c3091a03241038015014203340a781e71b0a01cc76e871d067e0d0c0a980d905c6456c32981c12091307e5ae8d38891b081c2464b69854e2da2417c82f1ff641541218fd496eb093480f4b5b8c06194c20d8c5320512c5e3ad8e7294332cd45c285eb1705118e6ac8d5b16f6118c6ab46538ca63032465c0d9040e32e4b024729807a007206cc20701b20454394805314311ca610380d9022a2c5c0438de281b303643948053040e232c0448f689197210c06c8729018a014c10386d505c6142e10f850a90373c6478b472981b2022410381171bc503ce89c8f4c81b303cc103881b01e603644218207002a045c0ad81250256345439486cd119609bc5ad48cb81e603649ef8843022e081c0ad81250256345439486cb0d9a0b64a3e827f04ba5a0400a9661114a4072394cc1f05de592439482ca903704a49fc40d9962e03640648b7481b303cc46580d9022e31fa06cc20701b2232caec881b1c6603cc4218015022e056c0ef812504d60ba448b8e11235a55c42cd947e919703cc58b88cb00a6081c0ee80991ec9232e07982071196077c9fc48cb962e005410380d900a6206c07988432cba1db48049547024a0e2c465826b1dcd2dd607982072d2d294e6098c3d1ae9206e0ea80f3040e4fe2079c843040e005458b8153029e0b8c26880f310363f2c2af8343067e5b0c0ba821f002a079cb2e8e4b01320fec62c8a5316e93f2e58b814f01e6206c4218207067e087c00a965d1c96598423f904281e72c5c0a9884305c613340798edd00e6005442196c302ea36125bacb5d1d8241224dccb7513713ebea8c90ba9f17005422091af08fd232e23283f311953d7e00a8f5f01ad3da668a8f65821a056a418c8312a792e2e5588b8b292d3d7eac980d29e9b0b142e14c3d8bd635ca61cc6d529b52fde60a862518310f4e1e984f317ed0f4e1e98d6e97ef2df429b8d6093ff30e460e8625187927ee4f989fb0c4a27fa5e3d04d200240648fd904a8caf077407b8656972340dc82d9059203647ec80149ed97ee2f1c15189ec83ef5b5c0fb8b909e43148c1fd4f199e0e3c3c78c91fb1e153c0e85c90ef20ee40348fd90ec98533d0c79c840d1de114ce2998de50a7e376a305c60b18513b4e94293f105253b1e0a9800c9d87045c089857c9d630edc8624e459c8a29d274dc1dd2a752f0e9b98bc31b5d39ee0fc93cf0175132e265857c9acf0d64a3e8d669ceb163c7be4bff8466589c8e78bfe9c132a4c4a88ca49c070d1c0a64bc3a6e62f0c2a68e088bcb13642f290828e8b15e4a4587449b170c348f24c9782121632299c5331b152dae40f943a932f265c643454596d6325a299c5330a96377a29cc5450a7215447014e738c6a1d5c99e4e6f86763ac2628c7b72bfd2d663068b588e5b1cb46284e65873243d25abc79128e521ee0ec887a969f1eecacb442183da10822cbc06d22f514ee5a78b568a63165c298853a9b8b0ebc6e283ac8a27144c536407983aa077403c46a581ea1a944d641879cb6061c0c28f4c924324847c54e5b9f5e42140c18f6492bf0814314440198762f941938a9483ef07dc20048898f6e15844af445b9112116c52e4e318b721b8cab549ad935a38a6761912e9bb34e0c11487911f113736812901d1ffa408423990148b1b08641e8858c9b8f1e047634927924e1a8a620cc412145368691996791d35282e5058c5c9ad3128c56b8e75094a39ea620c6f70df243ea5f1d37b06bd2d863c0960096b7507c7734ab598aa29a2539c135156a4512535cb2914fe0dac56d4a6797022df427a8a769457445c7538a66823b0b1408e822f0b8510e689994f7087124866e38920932b28ac6ec8c4084733b5411c44aba0623f4481a8d69202d10ee42180a087370f447378b5b1ce9028605081752d8600320d0c7b7277905d6050800d17a20b8c13c80a1001a05d4029833902aa054c255945d242a09ec13782cd0c72527c89c86292cc210ea0bac2790142003419c8eef02aa12aca2e921502ea068439f827b04de2654a0f83b31d3226e20d0c17501420034255924f02a60e6c234846f0976297413d82c91da505d6050800d067212aca2e921502ea028400684ab029e054c1cd861f18aa2d84817826f059a3c0c45241978342065c35a4a19811a24de1c4862892572f44006459f85260a5c13a82c8889f167c227845114d51fae32b843c87370e6c25595f68f3309741d943df8066) (ReplayFast.packedGroup 6 0x1642ff86030db641b2327c387071e15bc8be910b11ee09bc897800d279a11bc62a8aa52085119e3aa874b0f2e3b6205dc1f90175016600a856f00b2119c31b838f165d06d6a86896c80b3193c31b8015071e06d42b883c5187a075c0e781dd03c602a40538e6100b2053458f82e3059a1804a66865726ee270261ec38f0c9e19240da8b1f0c6e1ed48c586012dda175c21f8e39186f460413f4b1f8c6e165e2fc934e836b192431b87b523160e3c3b487031ba6165c2eb81b5087d193e1768637071e1daca6692731f9e0b840898bcc815700540d3819d011658940a68b1f0156193a5e6c015246a2e2e02e814c96b73f3caac40e781ce5042057c1c3015e063a5acc1dd24d52cf600a8078965b167426846318f6a1d24318867325463b62086c9432bc501be39f936b2db644f405291a700de077457386010baa4ddcadf9511021a4afa573c0150f8216a43458b3d09292b669b596da8b47168c2d287c108d1261e232898708d1119691c84649597179c3884ab380f21a0a4dfc2a706520eaa4dcc45d2375221631e8445232102fea3788610fe22214a7080be9293003406b40db80a6003406d42598c0e0962425c84b2601250e029800c9283445484949378f06583a2f4c5e90d6124be1c5931c925b0044465c00d00a6016240ad2a90bf51dc62af848521ca16943c49516844b3504516844d1a6d01e613d88430a3601e417082dd04de07440ec81b1073e0e64112412f873e0e6424a407980f219ec21d4079825e1dc403c846f08ce19f433a8633102a05540a780592bc61e34190802d262520567778057005e00cc6e8407985c601e23c3c01300b1146e31b80a080f304bc3c3815302aa0cfc42180a11dde18cc33a867d0ee23a1c220831b04de146caf184d100f254423c3c05d025d02ae01680aa8ee30b8c09788430142330c33a867d1d0e110418d800d0416054c2d2851b8c6601049c4826f00b2578c3c691a700261e3c28d8bcd22b630346328a31194233e410d8771114d146ea3f851a8edb394c56c835889d30f5c27446bba296319a097c2e3025d14866048bef166a27c43958c18872b2e1c3298b76853f2a844e8829f15a104be13d812e852b2d9c67e8cf708423412103c39507223242097c12f0672148417091d7257e0cfc220831b087618dc33e86751086081c9a4826f250a0892103d1170c661e3c31b91d7257e09cc1c48375250a0a543b68233282e004c2dc820b2406456c34b86a3040d148616e812f067e10ec17092bf227a18dc8eb934904de0896166884306b21aea097c2dd044901e66e380d109c601e409785208edb51fc73a85e589a22d642664319945e285c50d8a3d255628b2112c43b0cfa18cca2786750c6e0b84421826f044a101c2f295b506311796137843b05c218dc33e86750c66210c11282cd289e330c22e834729e204742f286bb22e256ea35dc8a5092a40ba2f2cc7704564a147be81d70d750896166944f044a0c6409a91e686330d1c98b84ec844b0a4c661845d068e08949ad85e522d60c62185c30b0465062e0f6807f03151aee3cd8e50844b53dc112469f890a24c2338c20f2bf5194e2ab853f16fd14ee53b836b15a10ab6a5a8283055a2052296c20f013e117c06d44eda6de4df222cc41708b1126e5c28d031ade2bcc6be448d9a022e0c6b68af31af5118e5c28b7d09ee29da1efd37115950e7626892df18c61aea1abc739241e4182132d0590e6e416a127c69f06ae1362090c12115ce048c5594207acae30f20e9c05326f903667b888cc80a701cc089805303b201cc06c808d26910566338815a81b30e2403940c98c063f34b498b431f6e2b5a029c0730192517c03981130192014c0398207126d03260ac808d00e503163c1878b0ec901ce1038015018a077c039860301b20324a0140d9802a5b0c039c073040e03143c3868b01b200541328041049e50240e9424f818a0f7c17193fc83a7590c1e8839d073e0e640e98c7309f2093a1efc26502a603141cf839901b200541e28462818b01cc10380c5128604946ca40c5818a0054b6143c7a66e062a062c0c5078e042c0398942878f01cc103815b024a250a062c0d9078a09940a7815300a601cc06c8207002a0f1c062956106860ce419f86d502f21c742318e8307be3adca8893410af65bda231d66105c6392a1efd33b281e16dc2dc88cb1ecd093e6068cf918ca194c6ac824f19410f1e132820700e6472400a833f2cc20ce49fa8343014226e2132c07304ca042c4a0426580e6081ca4640c985da056a039c07301b20f1410f40739ce60324103848d137e0054039954722ea3f3430180d9078a0334aba85f51bfe17fc7db906d04ca0ba416c857f28fa473c87e83c708ca5c04596872716ba550c80f43c79ce6005403981e1019217d4780848d22ea5982132c0d9040e39cc00a807303c203243018dff12fa4d9c2468fcd1f6e41b44df954722ea0f1422093d920de592413280f9029632e42bb84a30e0a118a132c0151ce601cc2fa848d1f9a29540648207137e551c00b81e10c0641bcb2482cb1f6e4f6406c8dff12fa4d9c8368f0122ea0f14066844122b60bbc62982790afa3f6c5f9407381b20f1473983c7091a081c095815b0192402407489bf04ca0f7c76a89d701b24eec1f180cd002a0b9c176954719721c440398b5b04fe29e42bd86351e8d)))) (q (q (ReplayFast.packedGroup 6 0x3aa49429431257110de1ee811705c20f141cc814c87bb0f74170800d023230041e2814c87bb0b84136827b05da0f7471f87bb15061c3a1eec00d04ee0b8416b826d04f6023c71f943128fa019c48a9285001a2d4410c85ef04624ae4b32914f0d0a4c74341843f08821e743e095a707ba03c4aa68a4b0b3222cc8d0895111d22a4c581816925010f760068e088733065418cc843043d0c2e557908b210a1cd484443058c623312157c005053f4954a004295871248b2142c6bd1eed077e1ee938a81c7050c07141a38346077cb2d417782ee47ca13ec32f06362a4c27f89d7080107a60f48329065e33320f4cacd06562b020e8c7890f02163c18541ada65e240a0b4cca50492091c79a41218c6e10ea058cb7719ea0d9466840718d921ecc286406f8f661b2431b8ee52b723f3c341404d809a1f0434581d1006e18cc18286331f6e00dc928806f09b2191c340406f806e2d52026c7c10d1607440e692b7131a16a400a804d0c6e18cc0d18dc701a212d4037857b2aca3df430585e300ba1cc463d8e0280df124428c860a809b164c2af852f0f8200dc3448647009a1a2c0e5837504de2f8a026c0370f82164cb5d868b039a07a495b898d0b52005493784951d2e017430f8689038a191c3248ec9009a0c645ce82352862210c7b582dd0171013645282070242118c18c8cd700de0a7c50286bb009a13dc440406f80de351469e92e919e901be03f82952ae6126a026c04d140a02c440393ee806f0e6433d86790ce6005442186370c6614543c4806f0bae382c7be937b210627043cd8797103253dc01b914520de221c0b4943514ba073413c82e1068248b42f284cb14c21254142406f80de0dfc33d85a90c660e6433c8673262a495c0e68169171a479a037c27b10860e64319851500de06b413c86370cf619e4339801500e2112c13e9033145a351467a8d371a7e30243d18367012a33444b08b4f15c21e3cacd4071873219ec33c8673087a10dc0e781dd00e2116c0b487e121060a142fc959a84fb3a643938284835b01bc1cc86330a2a1c5c3c48637108619ec33c86730c3e5c4c4c692b70d1614bc0e681cf087a1c9c0d6836304fa3a644b241ad801a18cc31b867b0cf219cc00a80b926aa50c495c814d205e22945a795d081733a645168b07163901be1cc86330a2a18dc33d86790ce6005430f88ed122212549c5806f256e1a2c57381cf0bb24a149aa92c9210609cc45280b9063101be33d8015122212549c586330ce65b9447683990a2a18dc421867900de17e47c390830f361e5c2b481ad04fa128c26482ae8ad319ec31b88ed1222005424a938b089601bc1cc86330a2a19cc33c8f870f2e41bc3a2859f0ad209bc942456983ae073c19d85688b3f19cc89e8f9d0b3d01be00a8495246a01ba488c911073218cc28a87890cf616a41bf9315039a2e34adf49119c2e26b433d898d11da005424a938b0896044c00a84950cf626341cc86330a2a18dc33989290bf224443a2927104e63b4a494c495246a24ea3a2c7890cf619e433985f912523e1c4889083114a1e5c3a28931217d26b600a88ed02ba4afc70b8495227a0d0c91a48ed802a017470b8673002a493c3c3907309291b1651d8a3309e628da2c9d511131a56ea28ac6790a2a1b4c7db86008733210c00a867b0cf2074434581e3073e0e643398593087a112c24a8e708b27164c1e882190cf619e40e8868b0ce6175c7058b0b280e3df40a6801105c21c1c36289ad1711164e31b80150cf619e40e8868b03be1e54339937709ce3df447695650922210c2b9812f1ce239dc53c85931ab12b6621e844a806f175c01b94a102d127061cf8ad907ba1e6c2f049ad8bae133481f848b103106162578185000926763019235029925fe743921492db00c4465491590860532417c25d133a39f23a3c73d052d1c0e28b94828e0308f41418bca8dff3a840064657a52a470a327ce87046118a6421907a8ae3005421d4569988a5b62275c71b06d2383a224d40b06960dbe411885306dd103e1558d2913750c4689688508407080c2b884488407080c1c78059263a0c443a3856f08de0c44381808b071e080c4de932300b23d741c388430ade13ac0098ecb1202103cb1144eb86221c0c101917d0d860e3c48a8747264601647ae8387108609b416c89ad062a3154270c901203d112602c82031eba15bc9be4311840615bc02c8f5d1a5d080e006827b0ade18dc101846f154a210c02c8175070e18d4224882f06221c0c176864e8893058474b873f204505863d98161213d0c462b78637108601640ba8571162e590a101c56f040202347af410982124f2207bc78120ad016607b808d108601642b791c7178103de07b838f0ae24a9a07bc059071e195c0dc81d901ee250c064896d018a180c3d985f5260e1e24392805d0f0e5b0c3f184e081ef0e3c32b805b086201646ff80f683b3076437f40f7871e195c02d856900b215bc07b95ed059a080c2fe85d509d5080e1c7805b059206e402c85f5007e18a40e880c90d7103de4218059071e03dc91985d90d924d3c28d82ee81ef0e3c0dc852f00b60b242b4884300b215bc01f820320a218a4a2b81d1062225b4177851b01ee37e42fe40f7818a0bbc3809307009e1c7c747846f036a03dc3f5891f089125b63aa874b0d9221ba188c31b05de0c444bf465785c2) (q (ReplayFast.packedGroup 6 0xe8429240d1a8ea0342039c073011d18c62e38f2c8c1744e472945ef88ba192421e81cf2661179622984471a9d178e24a80152cc116fe39195ea8b3f1a242c9c0370d0d15265598688897b082caad439f8c92119208ac11522a50e1e324923a86fb1e9c3d08d7c83d707ac0f681ef139d09d6699854f16e1061e0c38e5b1eda06047d94273813a3c02108d3652399058631b821119ea04840b0827300b217d40588275138a2ee2139c6350c6e084467a812119e2350460482a71a863b04301832b205105861088cf50c6e35040b082a7181105861088cf5070e2ddc0f786371a821ebc30f83a910be238c1be81610cd218f41398d3682c30e2c2f382110c6e18d480e8c091d820584a9c4273888218dc6a086350c7618fc32e8c61073e12f4941881504e640e21bec1ef25424b1c3ba863b0c7a31841be8d3719a24a0c1288354870f084467a86371a8215bc101838f00a628b42378aa5055640ca13ac211127a02c2108c37f04ea4c5410892db171a52e213ac593145a0dfc30f8d410876473469f8aa508de07ec3d685bf070e01ec13a87f31b8a31821c3c52f239a34fc2cf854916ee0e1c4c08d450a6a34f22a4c52f239a34fc2a4854f2b5e34e46a28d3d0f72481439181cb267e1d9a2dfd1cd1a7e1eb40fd95e9116a22e447888e326f231841b98ad52e1233445bb8ed71a89167e0dc892116ed164e1bf801508761d0a2b4c0531291146657589d108aa2bb228ac5150f521eac67f45159aea1ec468145138a261ebc3d28dac8a27343c3d08d128a1b128468444cb947231b414d8c14897b4dac2f1938a895712848ad849da85a145c2de866d093a43a438e44a3a2fe0e9a24dcc6329f1124697288ca8803003402984010929116e006805308b624ac24a445b92561006006805327121e1c866873e87a3210c7e34359981228b46308cf5193e213445343578c1e145c90991e3002e2c343ab867d283d0c2e18585570a962e02185cc891aed0a0e51085fb1682517213ec21907a250c401a803925bd099613c826f1b8907560ee831527e106564fa835704c90476303828306960952079c19504da09dc17082d701e609f439f840104ee09b417082d701e60474185835904fa0034176827b203a3c34816902b0e6e0754853440184ee09b417082d701e60474185835904fa0034176819504f6100439f845b03aa321c26a899706523c2c783834b199d075613b827b04da0654176835905c20b5c079827d0e7e116c08e830b063253b407b95f30a5e24cc1898315060e220c2f781d5039a0774ac08e61087e02c42b585650e2229a4532888088b7047418582f1202e40ec81e86910b92116c25084910d6e53b4475963101ba297c81a445b801a01ec40f811b2e5a2374737923308b5124681e903b0b92405c3488fff09421adc47588ef01ba235c52f875d206a58c425e84a2880309dc13682e105ae03cc08e830b06b209f4176819504f61ccc20086df060e5604250849109363154441957521e5126e39984ab24e640ba248c00d13c2126a200c73304ee09b417082d701e60474185835904fa00340ca83dd0802278426a8b73132e3c52200c19505c20b5c07983dd04ee09b41ac827d001a0bb413d807b08b6430c69843dda46627a4756432596662cfa08ed139023a2eca185c08b180238f213ec3dd075a16dc0e6949681e70b5c1708359001a0bb40ca826d04f609dc03d80f315aa472c5c68385129637141d683af03961dfc13e830b09221004265832f064a29c455d89cd1572143454e44cb89962aac4ed8b2715022c94286c54f1c4d132e1918a13143e4962200c5130802153c28684cb187e27f47138bd68a1b2a1454b8e271391132e19389eb178a389c5f3449189222a6c5f583271885124624891bf165512461978325157d0c2e80e902d205606fc39b8acf19de13fc679427d941e09f418589332c62519a13eca0d04fa124419789cb064a0aa455d44918a260da44f6427d941a003437b8a0d1e6e091c13e8dee81e7065439f849105ae0b841ac82ed032a09b413d827701e653b4939901f04f60bb413b826d032a0d6417082d7092203cc35c890081e700340798adf203a3c348168ffd205640548fd84a1023603a40ed90a681e7003403d84cb1ace03cc1ad801314024b84480926508b5132e25589332c6248046e644ab8956128458444ab801a206c5c8920f214e40ea251c00d011e38fcac085bf0942126e26a899710351246170835905da065413d8277035604648be83c50e7e12441858ab701361544132903689232b7c80f43dd875e371416b87812ad50d6617082d7032a0f743018277032a0e641ee8113022e4f7c13682ed0216124462a927123ee09ec35c91d306b24f7c17681e11f9a17fc7db85d7264e482c452903d206a12942554491a20220a21eec2ed0e220f7222dcf0f203a40e481e824d0dea30fc60289fd21821ebc9678ba117ae4a0c61344379ace02940d643dd873209dc9ef82ed032a09b413d91d323fa0d641ee8c551a620a4489790c3192e03144f043dd84da09dc176807b29c629a48e9835927be044c08b8d5d19b635e45c28d0314f205941b287af0a5e51da0cac2e105ae0f7413d843727c24b44aac868504da0c640ca94e3029a325c6e48319032a38fca1891fd250a494cac687c1087e119221bc3dd04da044c08584370bb2) (ReplayFast.packedGroup 6 0x3c3a025c0a10c660b2498b928501d2016c164856901be012c0b6948f0a9253dc3e08ad8809706e41648569068e4d246ee97351862112a01fc2dd059a0b840208843009609ec13780a10a3618cc16481b900b63dd498b8079007e101ca4780b901d2037c2cf83470f824d243b9844a81d31e0c95b838681730b2494280b881bf00dc080403f80823dd403c914d262e0b24942803f0173178c821403f80823dd403c82c9007e306c0d8820508960e1c21e403f80823dd403c931700b60764164973508964d1c4af87c1007e2ffc19c84951d325b52041c1731401012e42180a1002a01e416e826f04f6210c020861f059a0b8c170831b0a3602e40418b1d13c6012c51e8a1708061c6c2678a1b06820cfc8e584ec8173252c30584370bc602e2041c8a5067e031c04183692de23062063d6eb13c5020eb748a168013210c17080091f8a15c413d80c701060b8416e82cd00f2210c21d826f1f862d541ad80e91f2e037c7da40e99dd23d447a5824b25ad037e7cf80df1f563bec1a5824b17dd037e05b8a1706963ea2063c84300120b847e2808305c205d4137801512564e248d385e31f3d020e04180370875020e00482e110863f12025c0151459002602582e10012210c7a7404b86da020c17182e107a20f5416e82cd00963a1c42180c71f8649fc06f899108e5037e743927f1f52104c7de899101bd031e17082e305ba187c1ea83d10e6e002442180c7059a3ea41b680830c6223ac896888f28163e5c30d80772426520c7df915b1991012e170804b10863be2025c36d01060b8c17083d107aa1cdc2e482cd01d2210c0258fbd016a104c23984050d6e1ac427e84f9084618bc4468458884702d400f87df0fd201240059158880b104c47788d70b5a198c7cf40c783721dac50380c709a22eb2025c21f06da020c1ea82e305c20f4416e82cd01be18bca41942f1f723e7c4c8804b1f861764841949481bf087c39b84731f2e1054224834b23f63f040bf94930942491406f85170846478c2ba857b0f6e1e6a074c2e1059a03a21b6c2e305c20f44166869101d3210c7d4408385c60b841e882cd1086020c3488fa881070b844218fbb05c2187c004884323060b8c1e883d50e6e172416683b90c0a18b446a88db0fce3d3c7d48f9f00c6085c04191571df2172c1f1897f1f7210147c84083803e020a004c84301d20b8c17083d107aa0b7416685b104da3ea47cb860723f612841a586910e6e1724219885111aa23ac1b686270d620e8432c86eb1b4217f42e5899f00123e847e482a71f1a312a2d8c0e905c60b841e883d5059a16c402a8fa904da1a4439b85c91f763e5c44a834b0866267c46a88eb0bd2189a2d8c2e305c20f441ea82cd04da11ce7cb8fa90e6e1724303875d11aa10ce89680dd083f1a4438440e985c60b841e883d501d20f14136841f0b6203a423985f30a2e036c16e82e305c20f441ea87370c3e01b428b88c3285a16f4a288c63234a1f841e2808d0c2610cc7cf86a50ae617bc50746a5a99a471c62a4613a5be04bc71540dba34a01b40478575013e083c06d45f384da11cc20f80e9078a0b8c17083d107aa1cdc309860723f60d2c93d8fbf07a217247de85f30cc6507441a4613878a3e5a239c2e305c20f4420f826d01d20f141ea847305c20b8c1ea80e904da107c30983c5043e12aa309c3c507a216c65038473a3f63e5a20fc0e9078a0b841668fa881d30f5417182e107a209b420f82e1059a0b8c1e883d5094209b407487371f2a3eb430384730c4e236446f85af0dd601b417182e110865bb45e444739c5a196430991811086316a074c2cd04da12841ea82e305c20f4423980e91f3111ce166826d09420b8c17083d107aa1cdc330841f1f2a181c31388d911be437a20fc4a123f6210c7cb4405876e107a1eac2dd05c20cc64218fb4862318fc14542d38676205a12bc38b04fd03a68fd8f9281cf0f542d89126819f039c08d40558d76102402a884321cd032e07086912981015635d840d080a210c7c090db04ee42e402a8fc301e6014c06680cf05c23d041d69049212a091c1d181471515015635d840d1f0209dc85c861f04da4034393909500aa032c399862505b241dc239834b21c212dc7c69425209241c4a6183a31995032e84a826d201a41241d180cb06960b6483b40cba3aa0c441b640558d7610347c0827701d21c9c84a80f9209201547a08141048e43bc84a871102ba1bdc54c4055a09242e4136900d21de1b9483b909500ca03e4302861f00aa096412b841d06920a047fa921f27ea4f7c8a38c550e2207fc98e86f70195015682483a30e6e09b4411912d11be211442988d528ca0dc41b6862721c205fc1a486592862508402a82f105a61a9409c88fd06611c9e17190b904da403487786e5059a41da372c0e10d222082074c40d1f02101486d8277019a3d0413686e505c6412402980e921711b9682480cd1e82014c85c861f0dca03a684a8743028203a2372d0ef09620b3478146bb9086434a039c12b107201ca074c24707462a2a073c0e901ce51a2345c05301e51a1e01b92508d03014c89f41e383ea26fa06cc1e301b116fe3db85be8213049408446798f222d62327c0310c9d19ce37284e883b7028c87e417382e6076a03ac0751e4119a61dc8eb0846f08dc2dc8e290461067e0cf8319171d19768bb8e048a4b))) (q (ReplayFast.packedGroup 6 0x92c60a40db928611ba065d1e30852158423240b592724a72042c7612e11020e52c8a570c4a28fa040c3970d4d012e12d843680930e7c237403f83d657e4722402b802a2e2a010cbab09e213f45da400f8bb2398a005cbdd0c9638c4b1c40098da61c4a000c0010016002404280210056038401f8081108643240a184b122aa45cca4c87f705e2012c3ec91171f063fdc007802721ba02d40244081810a00a4000800b0012008401580e1007e210c825814309624554a4c87f700961f647c180b300910006004802b010a002c2e480010e6e032a031c73703b1012e000802b007e0d2c136900e801f0024000818100160214010802b01c2085c01f80df0212041480782f10ff650bc88b90d51fee0ee403180270f99002e004808501c60004015804b05c60b840978843028600840708217043e4134005826d20220d2c04087f5030a03fc08190eb02fe456c04190d70772053c03288251046003c41b8025004e0ad47fc82f12db1020e25084ab01b50206303834b225a037408e8255056a020c7fc400b80423e14244818101fe1fe43fb87e50fb2002c040412f85c6210c8778009010a050c000802100560384826824b025e3e140c087db26d104be07182e3108643bc8268661010a092c004814300960b841368c15151a0cfc95f92850bc5002e005804881c700fc171884321e1020e14082f123ed000616e82e30002210c85e400185ba210c004802b010a020c01080e105c60b840b5812f217205d406e88d322aa00843fb87d9000202cc817400185e20004024821d004a5b647f4408390860b7401f90bb010a00240a180e31086020c0bf85c900560024042802101c20b7417182e102ea06d493e80dd11a60bc4421802101c2085c7b9927702d906d607086eb1b220a7c08141758fea3644081416d811e50c402f806d2db219a47f587c682d702140a18008825f021401594270011038e42182dd001200ac04294272171020e09786070b92038c421802b0012012c16e82e1010642e2071c84300561a44042821700120b7417182e1205e05ac30092350b96175c7f490af076e1f54071416b8dd636440b5412f90860b747b9826d200d021602582dd10863cbc1a08843001200ac02582e305c202147a288430e6e1a440708f0923f60d2c37284a10966597ca49816d1e723cfc28b8ef102fe05d42ba40858682210c025803f05ba0b8c17080850ed63d141a381b51e7e06e4097434784da3bca042c84300960b8c7a283411086012c01f800904da3bc440780851e790d06421804b007e3d0a042c7031852021479c40db8a2e036a0ecc34b02d906d6015804b00123cfc25991fb04da3c22015c04b059a00ac0da40e38052174411e94b48057076407182cd05c618a401f800905ba210c83287370682180c91a8fdd005609b480291a70e024062015cf63005606046a2805916ed0d06832862906820d0c258814315ca2b445789589260a29dc392836515850abe375923483b300fc166884320f1038e16682e30c52012c01f8009055e076442182cd20ee0b3402580e31e390b260d3806d0a2e50b424e866d0b7a0e72071c2cd05c618a437982cd05c618a407187370b92406412586610b56234446788df11ae1ac42d9862681c70abc16682e30c52012c01f800905ba41ac8348f1b0b92419401084b501c6419a157c2cd05ba0abc4219064855f0b34004804b05c618a416488431e3a0abc83a42c9908641da157c73909661bcc0a185af24aa06120ecd07920fe3c7c25a85c70042038c83e41b590863c720bad1a500da14b404740cb8962050c01080ca82db51c49ff416b82860aba042c60500c646f4990808482ab0d0c57840838b8e12c45a58082829f0d2c032825881c71bcc071412f8e6a2e1a084c69124d9008e01180211de1040667c8c0d054a28c2074cf7b030242ca03bc1ef28d9016e48f90cd0d2d012e421803f00120b7416682e305c2012c03b80e9128638fc036892b020204240ce817109a2230c34b805a8213250c71f817f001a04e408080050fea1f240ff86ff029e042484880330d6a04bc1cd414f801a250c71f81ff00da484c28b85bd029e578c3c38aa6829f1e543c6410180da250c71f84a122b6595c10f83e302021bfc9098517093a16f446181b522d23152080c16b0a4632c488740e9809601dc01f8d8480ef0b74166800d290618bc03b8c4d2896053c0aa893901522d9483940df8302008c0708691069646e408240b9a3f61b9486a40838de60aba025c45b007e0b7416682e305c2595c0258b5d04da016e5e3902e80970b8c1709657001a04e4495804b007e002416e82cd00b63b848178083069202c40bf80050fea1fe443387e511ae41348258f5b20821724a1e40839dc239e202dc92b04da250c2208e870082232c009803107660d62025c03f06363bbc0068053125601044659389005a46cc02584011d25012e029804b19ea28b469b8d43012a25140298225131a112a025ca05227a247201fc03f0ae201e201fc84304f609bc01f82dd059a0b840258f3b05c20b3416e803f04f609bc025845b2085012e28d80a10ad2012c05c805b0f86167a02dc0a101be18cc28d80e902021f0477186890c0248d4041829300b50406225961327161db402d40e9abc60b3c2cf877f06b6016a05cc7830f160e1c325835b23963b8c02dc8a50bc6) (q (ReplayFast.packedGroup 6 0x6c40ff813102b6049414a801c824f0044093819922a50566000815900220b720acc1b103fe014c2d1800102b204c40ad84c5024a326a098c14b026105660ff81dd005a028c0ac41b1822610c409391d703fe0e242ee81b08b57044c1c4895c8b17078436c89788b131b243bb906f2b721aca2b8c6db1c810d4e1c59537226227da0c7c6490f82167a0bcc5e7023901c6632817900e24234029800d031d01c6846826f013a014c00695b30716014c038937c82f30274029800d2b6630341a9801502f2162c2b88d5b15ca1ec40f18861117616246af457180a6162c1d080151bc22c3c68f82a7065236342be86a3206e0dd42b84179874205e4029800d013a083cad983630e0a46ac97d85aa82f3014c006809d2b66063c0bc8b7a831f09b4695417980a60274006820f1a56022403d912f05221e0c2d692910a5e063c6c3822902f2079a0c7c1ef0742014c00a8ab7122e058c0c7880110b6575c47d8de68b5b0274897878300a6003410795b30b5715ec2d2458b83fa07d45874589a31234e22bfc90f013d15c63d795d710c2216c45d88f10d2a2ea46f28df519c5133e04e96f3059e171471d825b099e58aa1a9ccf90376319218cc16506a501ce18c8072893b0c6424e400986320022164c31905910d5e18c83568a630c64a89428586320a12182c31906090a0e18c8282832f0c640cb40ab863202aa233c31908cd0f8618c83e081930c64064424f8632093a291c3192c490c8618c83208a370c6479544ed86323d1a0ccc3190331121e18c848689b30c6496f44578632115a267c3191efd132e18c923c89830c6430a44bd863244da25ac319155112ce18c8f7089570c648b5449586323872244c3191a3911fe18c965888e70c643a844618632596a09bc319026d116618c942888970c649d4444986323dba21dc31925b110de18c8ca288670c64975442386321302001c3190005104e18c85f6880b0c6458d440386322b5a1eac31915910f4618c8cae877b0c6448643b7863221ba1d9c3190f350ec618c8796873f0c643c9439d86321e321cdc3190da50e1e18c871c86ff0c6435a436d863217321acc3190b150d2e18c8588868f0c642bf4341863213620f3c31903cd0cfe9c084852d150c1e0b782b885bb044c8a942ab8a624dfc4928ddf0a9e376a0f8c54f03e24bf48ce8d06817f07e4155863d012a02fc4dd42c78226239215dc2bb0112000400a82c70dbe3e2418382d90bea1c42163c05300024eec90042bb80024eec0298e96853f450464a4265a47611fa08dc3190d7a054408d40cf8632033a12ac3190cae023a120ce1713b106e636185c282d31b2ca3d4131863207fc90840b7802e1e6204fc131013e014c5e8891c813f003416e80b70dd606e40b4809f06e609020b4c001026206e41de8ad51239027e0b48251013e110416e8001026202dc37581b904aa0e145628461230e13fc15481bb1481095616e80b70dd6090615d80b70dd604c416e9187054e35fa0b4c09f0882003416e8001026206e4941846b013a56cc9b68169071602dc375954d02620b7414f82550481027e00081b904ca027c0f5c37f1b89027e00681b904ca00041c2837315aa027c16e8131016e1bac12882c70c0607aa163d4e708c10996098891d0ad209941368169816e1bac098891d013e003416e80010372527c6bf923302d10996098891d04ee15a204fc00d000204c40dc8363013e099448e833f269a3622132c36305ba00040988743154a06e41b180011b8a099413682c6813f003404f42c786c6003416e8001026206e413f825104b60cfc48e970923de0b1c230433f86c606e404e87432b6602c204fc36305ba000409881b908ca11bc04f92830e8656cc12d80b085bb000409883b51ea9095612a8007057506b61ba81ac858f04c405b958f0552548a098c1310002418a098c01502610ad61379262843b49bc01b915e829f58240ae40078a9e001a098c14f181102de604821d145a04c45c680b684ab0954689424184822cda14fcda5183909566d682a71845076636e9380816f308405b81d9002a29141528d1103ef00041c240b7984206e412a8daf0372291415482a51b56344466187c31c2e0dcc98b8da7178633845ca81f70f460a7c22080b72586457a14fcb9519c236bc4cd89990725095600a8dab054e06ec688424196d22e4a10ecc09002a06e46a082a70439087e136929c843b06ec67a42178f6a0ec20f5c26b02d107666d58c21054e0aa468891c5148906e60ec81b9002a190c6618a41183a0a6c63a41d98c8606e470b8b8d03b2346c27f86430372385c00a8aa30536274a0ecc1b9002a2914610829b18f106e632181b9171a2f446619186837306e43218b8d17a2330c3df41b983720a8c14e89f2837307643218053037207ac5c69187053a54a463a41eb83b2190c02981b9183a2e34a9541d99986190a0dccafb15460a7454741b58f8212f20c2c2c7060d05d631987bb006e513a0b6c11724510476421811c82d709fc7678b5c823b000408e8be0829f04c4516412f89960aa450e411d88b604bc0a782490239053e0a7812f1e0a08ec08e414f825e091c08e412f825e047412682411fb104be77f8f15048604760008bf88213000417741058b7a0984649410383c23c0462a40ff8c924e2c8f840e38002454a070cfcd1d5a480206fc66101bb) (ReplayFast.packedGroup 6 0xf5c217843b15d64df40a2908308923a220d4c84300ea02e42c385811d6606a40d58d4d084e3a8c2058d3e8357210c759807501ce02e42c38583040a06cc0b88d4b084e34f42058ea28353210c759807501ce02e42c38583035215bc10281b303ae05c46a5845d1a7a241420a8ebe8353039c76880030b0e160c2c08d6b1a9a29440b88673074d069e257801c80eb039c05c80030b0616044d989b5034e01d44d881831702094c5bf41a78006508c6e740258b0e161426b83cf004a386a0cfc46f08d215bc214846116f9039e176800281cb1a4c07284828173210c71140a18c1a0d1a03ad423000500762c28581028611f426b400390863b140018dbd003a000c03a80a11d8a160c2c08e231d7e3acc39a819f1d4601b405c88a901cd02e603a8e231d8a028475f80031d66067c751806d0e6a00742c185810172039e2ae817f011d02e603a8e23003a22bc47980f31d8a1f240d180a11d7e000c759819f1d461cd405c85870b06160471a80e71d3a109c2688db51b6616fc6dc40e78b0e161401480e68173007400181a300ea028476285830b02388c75f8eb31c361cd405c819f1d4601b482f8e3f1d3a05fc2ae88a90f9217049c48e4e833f10241f44063805e00b40cf401d80c6007471a80b901423afc76280031d661cd42e481a711e622840d480011d1106a62c285810dee051c28241a78d6e16bc34886f72e6102e600185b2803b03e400181a3140e134400e814300c7068c03a8e23019a386a00ec0530b0e1604587845f1601000e0d18ec50b0616142c081a9003a018c71a84b10006014c0668e1b028602e45878b21090a2c6205cc0530b0e160c22f8b050abe2c02001cec500c638d4258800301423afc0d4826d04ee023c72c8e9100da01ac05c873710f23a0446f85af0dee5c1a035c06d00d60d5a031c01d03521a2cb18401d9d8a028475f85c91d5e0cccb92888f11d600748a88e90803b09dc0d440039d8a028475f85c90352160c0d581af1c6a3a44258873700063abc1df848080073b140d481af1d2206ac71a80a11d7e05fc1368e5900c63a04045808d033a069c0d182c901ea3a8c00e82b704fa000c43a8e4f1d3a21a42e041a99c4601d603a81a3908626ca03ac843042a0dc476284a50b92160c2c285811d4601d475783bb0d1e5c9444b88910f9e209c43481a308ca109c74e85c11c9e06a4a4189b71bd639649da860724c216d414085cb046506a610a8ea303463b1425280751d5e1194213842908560dc4b9288931156107475985850b02147c1f981a90aca0e346ea41a99d5e5c9444988ab083a3acc2c285810352159c1c68d971bee2ec4312807f1be6005452d438dae2a318c0f341a99d5e5c9444888691d3a170472787cf0d1e0eec2e485850b0236342be89a91baa37949da87370c423a442da826b0352172c897839e83473b14252837100ea3abcb9288931156107475982151d4602841c685bf03450e361b885831aae12941b88ec500ea3abcb928897104e085475194831cb247a41a4866d112622ac20e8eb307d616742cd85870b061614266856d0ad6142c1c68df11b762ebc312845d08be0f421c6d4831cb2478c8a283d51d0247ec1c643eb9d8a160c69c84cd0ad6157c6d18737071b0b9c74841a38b0e16142af85631a720e3422e845f0346020c03f8ba4871b36e45cc862500fe36dc00a8a48834714742cd8429084e19340d14075842a3a8c1b884a501423b142c280751d661cd420a8559115a236488c8e59071a520c2df8d93090a36721c6c581071a363203ac2151d46160c2c085171ad60854751851723c619b41b88ec50b3616742118075084e117474e85011d7200048e0860280eb01d425584df03cd0f4603f8a62842b1294206884304290e362c185850b02365c2428d9e86e312842568371078a3aca1b8c4a1094a028476284790b8e49cc07583eb1d46145cb9383710932478c34e86a107a24c9c2cd937d2ba615cc1c6930687d7161c302840d07d6219c46a82e7237a3a422e3c4a12e8517161e28e3488f311e419945c18b0e1614a8045b1881a3a8a256c4ad1d8914062c285810de614041e644a58142107e4218ebe883b10542ac4371884e5d748b3972686af396415b8ea2842b027c73540a1908626cc13c8ec50b6202840008e891d220e8c10a8eb90dea09242c185810e2230ec61a8c0529fa30b210ac5b10cf6000410a8357144217ec2ec8639144e0e142f14357842a19ec00090130c71085633d8fcc814326cc10a8b3d014108562d8827b136616cc04f8e2309423a2413c8e91074608540bf807f04f6161c13783570afa15ec1da94a313be57645af43578b0e160c31a808506ae222468b845f14450d5e2c28581144a13b469342159d8a16c474485b3042a0cce2528eae842b09bc72c8215094209e474883a313660d5c7c68ea307720adc304887d0fa6209c423883b06e220cc20e841f0d5a1aac35782811c9e3a0440694210b960bc419992bb048e386a2d9cdbd1d890dc642a82791d220e8c1b845b1908639aa2d6c7bd2381009601288ca89af161c2c2970c898b5bb464986cf0ba6119a218caf10652341216ec053001a135a14ac053002a320c029801506520c7455d41b180aa43e20ccc1ff245a378a0acc5c1081a1294867413183f25a6a092c0010249049e3e08682824b07fc5cd8159024e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec00a96552986210c33b80ab138e098408280f5029a00ac1cc88c081eb03d425986170856489436f912f2bb503d621f8ea723bd02ae00080632986119433b884300de595408a87bb03ae132c0c19083042a022c9468125015600ac07a8ed2842b119433b8843002a50c42bd91610b4605340e7912f2571075e00a87bb27b2075c8d296031c7d04560008033002a1b2c10a88430cee045423293d527b238fc0eb4115802a271c139802b022a023a139c015138e2a4436587bb18661c3c837827d0dbe112a10ac063172d082626483b31975075e031826d150503d61148e6e80af1b7caed40498f5604c201ec4af1f3d00ce00a80f300c659540198015007a4f5422e95e0807b018cb2a80330f7600540248465078610bc42195e3007a1c1c23f835909a2133484196a700ad00f63dd814d03ae00f43c4849480670054019946900260f140318389172e501c10a8db101ea0422019c0330f7609cc10482850e160b7ca4d428580661eec1399695078a458400081d6841300cc3dd82732d2a0f141428bf122c2075c10483d50e0e0422142c7bb00665a540318682806700cc01e83c50002053210ac7bb042a1c1c37e810d17ba075a139c7890dba0f82129c9a51f0d08561d886990c9258aa104c6df0676075e3dd814d0e1e07262098406838b31a43b141b3a3ce56d42f895be804b0e640129432805b00b425a41a9841638ca00ec037036605740d4801d26461b342cb84c4803b06cc0ae803703521b342cb8efd0f6a0db4233801d243a175c3c79510835300543c381a8836700dc77e8113022e042c0e280f7036507160858117022600dc2cb8efd03664c8c08b84c483671ed400a871506821c8c1e2814d02a2493c0be828483530bbc07b94cd0fc649320d3c7b72bf906961cd85fe8347163c11a4081885a0f6a001c0030101066e00191f4826f000c47040eb8006202a073c00303910396001880881c7000c3be40cd8d8638ba050c0a10002080a050c38f03fe044c91680e280f30a3c219407596b61e12035c68d1aee2e042aa8d5880c700dc5fe806302ea1eec38386bf0389018e00a863300f21a1a02cc70d25c21b7c1bd405789b215e200ec3b10b85000e00e800310863a72001c075108626cc0018e1b019a578a001c8431cd601d400182e900ae178c13682ce80af015c0a1804101f216142c091cb1ac62bac10493e280af039c129402580c6015a00ec0251086007403a80031d5e26cc75c83cd10d621dc02c84b7093a3a8c15b826d1cb101664218eb300b2386c0d380e71c69016642189b3004a3ae41e6886b10ee01d4035801d1d5e033404780591c6a018c86540599086009475c83cd10da227c00185850b0212bc281814505c63a22012c00300b2009434c80e5135e00dc0508edf01d50286a2e80a081d70c143a4834681cb000c012869901ca00dc76f80a10b6e1754a2e81a90e920d02050cedf0bf602842e140e580b2107a012c059003a009476d40599086007475788431366000c34c80e51286187c1e5807501d60164a348e3f08ee50cc9018b57264d01664a1800300b21e1c7264059928601d402c806700d210ec8e1405980060f2c9e08e1500b21b74a3540eb81ca25b44a18003096e128403a88430b0616047278eb30b8221b443588ad10ee01ac047817f130e156c2ae84090e763a8c748842b096a06940cd8387224a34546c3813681cb068c421801d00ea16142c08eaf1c36135c436886b113e21dc03580e5036603ac71a8143055e141a075c0eb0b1a023a0d9c0150be9039642180751c36135c435887700d621c43ef80290006007475786991c9e06cc07282731cd6178c11e90e31c6a0b94175879e8367393c70d8003029a39ac172823d21c638d2072c84308de11a400182e9239639ac9b585e2804b09ec03a401d8006007425084a70b8a009407281b2803b01d42c2858103ae2244434889b0b82009442189b31c6a393c00e8e1b0a0603343ee4025912221a400183c90049075eb8d80e503ae0854129c8431c69085600184c705b63a020ebc0030b8a06ce16d83c91d0106be94196de833f1dc43c0819e8357138c5b084e483531d4c33e8638833f1dfc19f41838cfe0d1c05cc39b0c0101d603a80e70172161c2c185850b02060c6b08d631a92117c69d8a3300fe2df42b18171040a06ca0c1c0e7108638d403a80b90006161c2c185850b0206a40d58eb303062de45c08b7f16ee117c22e840b082a3a8c75f83f1283e1d4c391819e835706a407388431c6a01d405c8587035616742cd81af042a075c69c8e3500062ddc0c080fd1d222b8416f8c7e842b014ca828d4716f203f457141d78b0e160c10a807f16f22dfc0eb8b7a842b161c2c18a35146228bc0ebc4a703ae10dc75741af8b0e160c2af8b7f1a9634f422f807f146906ae0d480e7108638d405c80030b0616142c08b811ad6060474881ab09421214757971b1122226c281814505be3a220d5c5810006210c0738e3501722e040c092431d2106a607388431c6a01d405c85870b0616040d481ab035e35ac6a68d3f0ace35640ebc003094e3abc34c85170b623afca298e2f09a6013a0d7c5830ac604942b68ae91aae050c0a284fd1c363a247778d6e8357161c2c181ab0b3a166c2b1856d1a96355c216842f094e122475741ab8006161c2c185811ad635340b88567085a) (ReplayFast.packedGroup 6 0x184402d40bf888a02fa177c7a7176d09564a1825480131b6c00440ef81de0bba19fc6c7067d00b64a1802c8103176c0404185802e06120f1c7af03c50de604f8bf286b72f3430143538b220f4a184c3a10cb902be0f680ae8607000418441078542041a177c4dd27ca5a9a163c77f0b3d0b0e60a838713e22cd4604837d0da22f2a155caf92541098e8e2805306362404ac383790dce1b8c89842618dce0d4a11dc54b2b9908ce02592f70586029464d932484371e8cb0341e5833e30420f0d30106d64cdc4d341c182de0af455e41a58dba448a0cbd63b024300041c586b90d921ecc31a812108e905f62378214805f1f0400a83c5119601740179229098648720b5c44104ca5ca4552404d809a5c4a0b4c07f10fd054623691070429052e1ab814c820b1ef499440f58b6e08ac75640978c3203d45f6405b8c3608ca027d2c5006300744a18399003a07844a1805d249e1e1c42183430062045c0b486cb099a1c3c8e083031c1a38442774031928601741a1801d03c21e1c01881a50d9255d42fa8dff07da25f4901804f16862c8c02d81c112860174142924f05d2079413f8273073a4c3c105872f0aee0aac3a08b491fad016e4a1805d050a0694927884305d2079404b827f04e60e74987820b0e5e15da027c2ed0063250c02e8343003a3f3423a401d928601741a18037003a250c02e924f0f0e210c1428031021a25b416882e90712098408280b70b120dd44be8e1704d60e740ea906f28f61434220820b0c3a4594181857d18ca1a5c4a685291dc23f4c155821b20b6406c44e8fa4806300744a1805d050a00dc3c3896d04c204149a983ed05960bbc260827e803b250c02e924f0f0e210c3dd8ec702a2052c46595e3006e0dfc0278031032e41bc23a858b27f6044c90182e7086a007416b826302fa193413f862f04be016c43f963f19d20b1c26a80b117aa08ec0b542c79f5e550a02dc05b183d098e131835a832f232c4a1805d02a20dfc01b8ec70bf21eec37e82610b7a1304259859521fe065c163439b8db617e457b43998f7a11ba1cac64b0c8e192457f9594871f1b7c1ba95e7057a2eccac292cb001e4772096c12d102d0e3683687b30d920e2c3c485d50ef50e1e5fb8c0886f753dcb13843c86e3407437c903886db25b408e42159086410a042cc2b286d00ee01d805306da2c5c31a80850ad613b4add40858076014c1b68b170c6a13b48f3403b80760db458b83710eb6021410a8aa5188234c48114215810a0dc42b583c50e7e407a01dc36d0ec22c5c1b8874f0eb611bc2348215111247341e2803b203e14f42f143718ec21d6c3a7922a86db1d5c3a7839b006e17fa1acc4cd295a042201dc6350c6e1d5c3a7803b08de1194029842d08c2479a01dc74f0ec21d6c3ab84050ef615ac2ce83590dc250ac01d43598b3a15bc31b87570e9e100c243842d099e11a201dc03b0dc2057cadd4309845220ba134c26916220a84409426980e209a201cc039061217d41abc3052571079e45e963507f63b246cd81e6833f157c0cf412b82564c2219fc7b314850cce0d1811c836341540d8809e86331924b0943139b5a11546d4430d9b1e113c041862521ed0a4e14983950a8615046a242939a7a194c6b841578f8226e2096d5ad020704b461c40b7816e1eec08180370d7e2b4a081c0b70f760004a3d8592816f0a4c05b8b230206210c96280532aea584c0ab4293816e2c8c962975b0206014c2ff85d72aea042ca7187eb02af441c821410380a655d40008681020612440ab40b78bfe175caba8fcd10860c345c6831318aa4dac05b829304de09b41604313800215a4b9482bb04f646545b1809e861b210c000830d0ad20aec80f430d90863f347db800120860c3400685ff0bae078480f8f9b0a322bb44e883b5089a48045718f29102d0c3600082e705ae41c418990a483cb1d1c39e81e524fd0c16325849103aa210c4ce41d580020c142fc830d0dbe25e42659285234e0b640ea430d860a17e43258ed3099641bc12f93be860b1eec931864b0c6600543dd85490d0d0c0e8b2920286030dac4b742e585ca11ba175c8431f610b961da873e858354c404f424f843624243bc83008467316404f4187830e2dda087c31b0016043ca61810f06360fda087c31b06063a5a005c8430636002c5e640799c422a6c1968c0680170b94006831b108605342ec80a1021e002c12782290466097403c42338f761e1436f85d9225e075418682332989093e36f824f001d002e087831b001a210c0a68bdd0582002a172c00d0636210c0a680a1039a043c47c824f17ba1a6c2c5424f8dbe1eec2ec8785061a420ca62824f046700ac504410f8f76043c18d800d108605342ec82332c7212e412f838908ae170a087c00d0636210c0a69235001a0c6c421814d0bb21eec9188119021e3aa417282332c725b6431584b9156e5b9c28d84cb1802097c7db85c3277e0ecc841826f095212f42bf42e5801a0c6c421814d0dbe043c63b82d7001d0b6e2a28f78859f1d2c3aa834085930acc18c42b781524b22157c07f02610a3e825912b20810a160e588c484e700042d541e580020794018882f225d0856628846e83af09bc94e41838bd6003478a4115846e047207aca89063e2f6a055c78b0f0600540d2402da86200bc016403388ca01749278125011d00ae000803300c6)) (q (ReplayFast.packedGroup 6 0x14c00a8ae11812318467a8d410c7e25a206ec051041e250caab40b383ea221202ac62505550146000827b00aa330c06e80510bce178ca74821e80ab210c0298cc301ba01442f380df203d014606e8cc300a602cc07480512052417402a8f5280a303a4421901f1286117c06e884300a200546618053240217d409640e981ba02cc6618053002a03a405585e30bea289a028c051039216b2074c09f00aa42ac06fc95b240102ce3de8cc308be014c00a944300da136c1fe80b30f0a3f342f192012051037606e80b31986014c2f18843169903764218cc300a63a5c4a18cc301d2005430180dd213a3c9406f909a81bb117c4a18cc301d2027c00a86030b22110402980dd037a42ac1258c0b07ca079206ec0550cc2037479140e980a62d32059c45f28863e8a030c3e11af9009e421802680b71bb437886f5026d011e030836f044500a6030935724c1009e0148047004e175c2ff81d50c01011e20c8029004e043479d85d70856085418d824729ee05342fe8c551646051c6f74027809a00a410a8027008e2f643324047a1b600a410a83e3182a092c79d4027a1b600a4215821507c653dc62a8f3b1fe204741d085cf182a1994013827b04de3dec80580b3055900a610a802900b6011c86d804d0cca3054125824902f23cec327908e808f00a4215821501d204bc02340e9805208542f1805b22d25314014821511ea385c75d85a90c8a19240068f3b01d208f45c681b31fe103a6a8d964b04a6516a02dc05b006e016c00080290856085462a83851685016e000908f005210ac10a90db009a0924023cdfd13e100a6000938b218e10ac10a908f05223dec1608f3b0052091c059804705ce0b5c859804b074627bc56a83851eb1011e10a82911ef63cec05991a9211e091c140842b1f7a111402389c90fae558c896805b13ba402c074926104f24372160c45b0429016e10a826f00b609741604291a11e10ac10a827b04da03cc1db846d04920a4486d446d852201343328c148523003469082911c5254dc93f43b7885603cc8478277216608541d1826d1b8a09ec79d8445048e2a2c71b835d250a44bc7148c150f061e2c1628665076e4c1c26a446780024eea215c94301ae0aec20cc001211d0bee223933485cb1c4408e8291156a305a109c09305464472106c557055506be19891830161034e0698213196e0bec80f82e50cea09bc13c8b51035e178a069c0d3203d07960f2929a81a732dc109860f119a09bc215841901a608342f1442b9286084c65b82fb08ce10ac10982fb08da32da215c21305f632dc215901f12da44f413c8b510bc511b6237860f0c72488c02e4467a90e11a423291c30cfa4872230c57d0329102e2058af088b3039c415831088af18942a588e6889b2d8c036961e88970cfcb3d4449894e14420c3c213030d111679d81411f7910760f9841c8393175c30085ff0cee07240a64443860a178a21ec785097110ee36f91f6886f204c563836514f510ce3da84330e9a02e2219cfcf068d01d633d86770f6a00ac03a81d508fe00c48fb8914885f01045d143438686162457e442da9ba4fb2214c47124f1108e0fd8982883f5824690441d8126264a20ac3291829104e3b787750cdd00b601688ca88172b444258ac2844b179411244098cfa0852203c4410099041e601810717a510168f0801529cd0dbe312836f04b10fee9418c6486f711348d8410180a62b82026c001009a1f2c92e810106da263400a91e1042a0f8c8ff41019086013470b86850c660534080868904aa47f421e837b07f6178a080c14d17ba54dcb1c404d8f960004a4d8001001a1a1431b8015009a210c13d827916a23a5c7b58ca513a228ec51e8a2d14360dac27f84fd203e0bec4f18a370ada0402026c04d2c95100e27f8c1687f709bc897437b8f820dea01ace8300690dee1328214806b08c401a837a87f3047460b43f7a856474c22c4255a9ee445c53992b2807b00f482340db94ea2ce4536404f9286013c02e40259286017406d83f704aa250c012820b050a0e7212ac00d024a09521fbc94300ba036c027c04f0c05036e49580db07ee08544a188cb18aa55d497243f792862a921f8c7bb129d0fb60458e6e87070e0c8e641e182ca07821f5c1ef0a6e51e21e1c3c326010fa61b19298864f32846ae841b064e2f44572434b8db216e4889834b07165a4c9a743e19a060dac5c243db89fa1f048b88d5e845300441148f8881ff53dc07f43198882539c18c83f887ab1c4460b43d38abe14b41fd43d19dee4c6a1e7c053002a53d21d2c71b07490b562ab918c838b191c3c587b5126e0b540e243cda166110c85d437d865617ac4b183ab0ef21bea19fc33f01420df42a88c1886fb0df460643cb83fe451a1becc190a96304c60c853f067e304408c838909750cfe59a833f0aae306219fc33f0796304a19fcb350aa630342978b350a8230441e083cb03ca1c8c363833f11620df41e6848b0ae10f3623996932d590f2e2a68b3483cb304c0f28eb48353474c8fe81a8879316f42dc862b1f1d0f0e85092ae877f0c6c087835d82260d721ddc55727da0dac99c43b3adda48d4b408a551d2d0e9e0ea85e2873f1be460b412b82e204aa0ccc11303310e66018860286ff2a9410a42f3a0923e7c8268fd305e640621bec56b108613220e0c375038109861308ba680b7) (q (ReplayFast.packedGroup 6 0x22cc42480aa8167006c04e81bb05ba014400a89532af24b2a055c1bb00a6005418d82952b860ca436f822914fe2ca4081841113860acc1ef4091803601c416e8053002a02ac00d809d0376005416e80510a5e02cc03888430882024427f84f509f6041c6ad86cb0992027c06c854b1bf502ce00d8071002a02740dd88c905ba014c02895a710861104059852f036e030c4a983a9274a01ac43084ff09ea041c45d86cb099203646fd821b1b3102ce0598e1e8037039c16e805300a202740dd95a700e2250c22084650caa075c965801b0bce03a41bc88a50cb60c2c74692991a09006e04e805108ca4dac07381bb00e20b74220810101e2006c064893100d612142f040f1813a01440738071002a06ec46482dd00a6569c2208b9f0b3222e4471866b037a03c2080c09d00a2119432a92cb01ce01c400a81bb11920b7402995a71086250c2208101173e166445c88e30cd603c4312819282030ca429290b481d303a40e440e7813a06ec03882dd054e039c3308051088211946828b670caa13ac9658cbe81cf0a9c07380f1813a06ec68240e7854e0b740298051013a06ecad380710882027c5cf862529121dd431d92752596229204ec07105ba01442208053002a02743d680e701e2119cad38101054e0c2400d885f11c6041c27f837d177e0bbc39a8aac820f01445e141018f5a014422080532b4e2e7c2cc88b911c6041c080829d2a4d0406220810100a6041c27f8c5d0c7e3a3468841019a6a0bbc62f40f181ce027403882dd0882014c18d93bb01e22e7c029844105ba01c404e80e706364eec07880512b4e1eb442189430b3222e447181072afe0cbc5058d35053a04040f483750259041e54f82ef15b903c6153832b065242dc463929881cf027403882dd0882014c07380f1054e0ca40838aad060229ba083c0e701e20ca404e82a706360b74029805105fa569c03884410c7e2b849d28e8d25322b7c1c7852481e3039c16e805300a20bf4ad3809d00e2210c4a1844101e2041c31f815902f23a340c9ccc116ee0404570417980a610c20acc10701e2039c17e809d00e20b7402983750862014c02895a7173e04b631f8e8d06921eb42208599297622cc12191a111460c4494082870386094448594a3255a342a083c0e706360b74029805105fa569c04e80711086250c2208b4518be2a7c1918c4702020e3c6244101a5fa22d447888010a9e0402078c0e706360b74029805105fa569c04e80711086250c2208015053a0a7c14c897b01e20c8c97e8c47116a2004478838f189204061b484eb03e21c6c0b2893f031a476c311807b134e008c8e840e785ba0bf4038809d088204042f18e1f1a0a110402980512b4e387c0738c4e82032bd45c3854d1a8903c614f854f12f5039e31f8e8d06f102ce029801525320ca453540ab8652372c53f409d82b20bf44a18053002a02ac04e871105da178c7cd8aec813b00542fa8015015601c40ac82fd05ba250c22085ff0bae04b414a809c8157056418d82fd00e20b74220809d802a35ec00a809d000e25ec9248b76813b0054680409180a6005453f8b29000e2b6a038c46700a233fc0288d7702f20b740288441002a040459d836b036601c44ff810680e301c416e805102022cec0d9836b01220dd4000901c812301c40d9805100a6040416e8b3b02f2110462b8bf506aa094494180b3183901c616e805102022cec0d993ed10b2212442e883f10c20dac1c88179054200040288015032602744018053152a0b7459d80f12b4e078c5f2811f041a0acc0d68c5717ea05944d380e700e2024436580aa841b014c54a95cf26e208647528bf483c7014400a819305ba2cec07889430dbe08a408189c30822315c1648bf48367014402980f11286005418d82db0dbe06cc0c9822902060b4c208822b057e39bc1338e95245e02aa0d9c05300a20c6c16e810116760dac07881792b4e0054980885f11c627fc16e805108820aac335888b124d04060bc82dd00a60144ad38441054e06cc0f1832914fa04041b5820c83c70a9c028844128de18ec31f8c6b03ae0726000902a836705e402886251a7d03c6078805100a6541a078c2dd02f2014c02880f1054e592a078c05300a203c4ad38441002a06cc529891a8367014c02895a701e258a43ba863b0c7e06cc64292cb253a33b41288355177906ce0d9805300a2592c42f88e300a211045df81bd8c4a0de20d9c0511aed05e600a80511ae5056602883ce812f2b7c1b38096828f45e41ee40ab815643ca074c0e920ba093478b40e98492091c7a440b3867e387c54a80b31849037615391c500a625642a683651c3e098c0f440c980a2014c6458cb500a601443ac844124920054ad38a670192155c1b582ab1ae5036634f806a8193014422080150c4a001c6b9405180020374661845f1286110402980150bc601445708c611a6e33d46a08c0901d23d4c0f1885910864684122928080a3330c000805101b2083c02980151d2e4804b5080c912b5037e06f8e9681b3210c66180dd0bc60266000901e80a3330c06e85e30002014422f894300a6210c0a3859b01322f3c80f8b5d01b21b7c90040999086330c06e85e30002014c27081471086330c06e85e30002014422f894300a60c5c8da8bcf16ba02641e995ba828f210c66180dd0bc601447ed413790fe0564b1f40e98bc6) (ReplayFast.packedGroup 6 0x2df42798b8081475a0474b80a302260f2a051c0a72d020c6c052951f0166453c1598e97002602bc42580a30f56145450a8d7c8147029cb40831b014a547c05980af02ca0d948a782b3002a028c74b8013293a2164424835104a202ac4eb91fd250902aeb40831b014a25b4a7540a5814e02ac052832b2ca5029674b80b5022e5a04094831b0156029c0528441006e35d40ad81ff013a35f41c586cd137a15944218358816b02aca8840b397de0cac66d40ab814e0294b408e9702520c6c0928ecd02da02bc05581a8815f2cd41958b848157005405184410082004c79887ed100211743c3924f024a082c8a385a301f2046c29781630315029e05296811d2e04a418d80a708ba0c5c8da8d232451029e67f8d032b325a0474b8cff06363fcc8da8117021a0572052c015004e029450d8e57131a3a5a052c0a51d2e014c05180a71aea11446a140a7814a0cac20240a59d2e049402980a52d020c6c00980a3014e0cac60c8b3519d64c0443088030fe230242ab807f015e064405d80f9085d029e6a18d7d024a2e1422092e3088e35e40c78d50814b11040d08e96814727c41958a3a813b004c1f0896f1709026604980e3033620b417a890880c3187c3688160806f00dc20380608123044c723406383da07e45b340618c6e01843248091013210fc05380a30002107c04c8063004e19f40308649012210fc0ee845d0c6603448f340998c1e009c33e8091002a018404c805d0c921e3c000868708ba19ec1b6965281330004421814d0c1e0184013845d0d0e004c13d827904de2d449418e5f23ce06640ae82d705da3b0c08b837923ca034c53c832680c3027404c8013042a10240098279077e0004421814d04de40bc33d801300022d4431b88a5058a3df4824858f0df24774030409f8026407a04ec0270cea19f44b6809f00020054319809d08ca0ed4b408098813f02441cd817507623df204eca552386397204cc01310860262048c10d0c66000412a891481131e2c1634071ad760f12021c01721a1004e00980070ad201c402185e280e3004c0038053001a55a42b480890096465c132936b250644cc9c581df1d06097c8c087290dd2124c2734013800201c4831800100e2178c00991a704a2096c048809d023a14846c089f1080209ac13683bf1a19027622180708123178c038864b060a085a009c091013a004c04f92970122004c04f964b054a541a04ec09d146d027e1d38070813b304c1528cfe812301c42f181d50bc601c43e08591002601743258e97060a085c93196b30122187cb79809d0b4a14bc04f89f117f64a6c0f281f922e21c646758424813f1f0418292630c66192c10b82b504f24a1465281dd014a0344add9171114a05cc76a409d860a073c15a92848123306468282a51479004e04e8091002e004c3c3814e813b01c42f1864b060a085c0ea82190f82049cb5981250c66027cb79878f0156081c04e8a1b1a0a33dc5b38cfb1922568409181b5084233f2055c22b1b150276b4080b5013a28f44f1842d1465027615281f9182e33ac60794dd2ba902462f1807103aa0c1404e80b3012202acb294091a22e024205acbdf054a2842059cc7700e102ae15286c4813b07546818cff013a31dc648409d860a0bc488b95990123491c1e49327045a3352038c73f171a2f440388cc32c9501c60388b8d055228ec048809d17a2274466984ff239628da04ec337012301c4154812f06e6285c1da838515aa28dc51e89e303d609446f688fe80e301c44c48a391316340460a812f06e63364048928303ee35ec00083b515aa35cc8838393170502460388d01171a02446bd957d10e653d2048ca3900e2340460a812f06e633641288b8d1af202445c1872b013d0246ab7838129e501c61d0873e80a32bc46be84ff1aed012e003804b0082035c025804104f6010c13682771086001c10a809f269a022404680150bc6527c94e80b50bea1e2c0d883cd06be092c5dd404b9286001c06b800700020aec793404384ee0224000879e8053027c80f40238aea39942be401b95c203f45bb4007800e006c36486cd00a2074a00dc0010036001cb3680531d2e005430182dd00a60144003966d0882592ca8383cf0bda0a9ca5c80dd14a640a200dc00706960e3457e800785ba006c59a801b183201c4220854f00860dac94c809f088201c4021800706360dac97e88b911c60b74029805100460bf4ad380290f5a18944d0823b0d521dd456586668087006c01182fd17f5008e038801b0046305c23380532a11008e00d805100a64eac00d82dd00a2014c011836b1b05008e1d0801b00e2305c16e844100a6005427f8a6d000e153c18d8a8725320a6401189070085008e220807100a60b7400d8c1709fe29b497e88b511e2200445988490a9e001c01487ad1086250c38d84f926e249048c991db0576008ca0c404388062a22014c01b002a305200dc07105ba210c02889430882014c00a809d050206ecad3801b012234cc56d8b7112ea25dc13a92fd116e22cc41f8849015600a4665837504b6012ca4f82b3057a0864ae78c9880534bf445a880109d6213c0f8818d0c3e094403d802301f636147918043005102ae0dd8053002a0c6c14a95c30dbe08a4081841113860acc9b88cca812302cc00d8071002a02740dd88c905ba014c02895a712861104048859910ca)))) (q (q (ReplayFast.packedGroup 6 0x35dc031944080a302346be83a10146005400980a71aee014403184f91c3e25cc6af852f0255029e60c915d024a110422e8af112c202546a9408d9a8a07e400983a101460eac43087f1006e2e1c05a8d53011a14bc18585a724fa055a046c0131a8a2e1c03f963319ba0dd404681f900260e8405183ab10b2468442e883f1832293c8d594a3056631c4128828d02f632aa046c01303f235141d080a3075621843f88b87016a354c324807f052658cc66e808d056e31c2046cc19002a004c20e92ff15e211044c68063947a35142288d7680a707ec0f9806319fe0494568400980a62bb40578001076a340405680bd1af6000405783b51a02014c576808d0012356c0098d410aa2040410280bb0d521afc06a83a519b205bc39685c31f6e30540558ca7014e0614aee822f1936583492d40ab80a62bb405780ab011903560298aed000202bc1da84151a0102ee0298aed000202bc04680090176356a05ec05315da02bc04680010012356c36480bb8b5a13c46b24053811a2c8c057808d258a11040928b8300a628e40098d01017635ec081930101f6218205dc343011902be6b980091ab602f40298aa50175023606a808d170603a40578d0081d300041da8d79001238646ad408d9af200246ad808d01ab0024a8a40bd89f62bb2056c389170600246ad801307160dd46bd81e119b102ae08f856f1af6049457687bd251a14bc3de81f500261e941d5886110ae21743ff80091ab63704b018441000e35b451c895512c2129c0e19278811b049470c40098156035400980ab0012021e552817c801334044a18007233e03a40298aed001235b404681011af62e0c0b380ab2cce35cc3d88087002658cca3b8cd906c64f2c13789bc811b012c4a180ab040202347c54087815602b46bd80bd00a6250c0258aed01da340408082011f16067404340ed8156035605e80012d5e0f3a05ec0ab00260dfc055846e815b02ac05680b3800e11ba056c0ab015a28e4025826500a62bb46b980ed02d60f3c27a8d651b7e0f6436a8568815b02ac6b980131d0a0852055c0b31af615ac0598d7b0f6e35042d080ad198634040048d6d017a2e0c2a08d79002602cc6bd83c1015601dc43087f11006059c220800714724fbc03f836524d24bfc66c81cb0a1e31b2059ccc31a0202f45c180091ada004c2a180b31a8102f62b680bd1472001c4a180d501f2023495840bd815a35e46618d01024a2bb40fa8013015651b443088570fe221743ff856f1af615b40048d6d09ee35948b893910f021104078896b017a070c0e3807b029203e46a08ed10a7e10a427340f1824a2bb40a180d5998634042b78d7b0ada081408c82ff071233641b38330815b00246b6801327aa2e0c056852f0ad635046bd80b319863402059c1ef15e60f0c1b5840d25d102b69ea97011c022bb468080ad020235ea056c7bd0012000436393db2382210c36c8cba801302b42af80b31af61c8c3db80d52d425aec00081cb197a002425140d5815a0354576819f01fa3592059c0d5015a067c6b280b327aa03f457640b381aa2bb405981011a0103566a080ad0abe5c04a7e812501e23402059d4fd015b03546b98e85015a02ca057c0af1a81035651c800708ce340406a8d7b0ce2041206aca3900a62bb4025800701aa05c4b9580878402014c576804b128635cc1328f8b0a62021c24d410580a62bb46b983cf09ea06946b2410386c610d4703410180262e0c06a81f50f4a1ccc1d08e07075221840258a3901f70b546a040d583ea1e9400987330742381c1d4886110062e0c22080fb091a040c6ad81011ae613fc2a793991af213d40c881c31aca05140a18dbf03b239ec0998a3912861b5406a41038aaa5492080c01301f60e84399848d0882067c2af8d65113203f627b8d7881f701ec2208b831a8201fc2b48a3881e302bc5c140e99286001c9a640e79d2e041490040e3881629da06ed0d91952421a06dc013207103666098bfb2b9633ac94c40d38b562dba04ecd03013a35d2017c02900661924017802b021a3892017c01d005d00ce1328465004d00be014803707e100a60148015131a0172014c02f005211741da80150066034c01880a281a700a41da803727c2526c051402988ba00dc00a80d30066493c01896ed07fa443401440d388ba11041da87c1006e4f84341949b00260054020959f023a305c6058bfb12ce27c2068c03704fd032606d957f0649030e5ee859e8177014c059c01302f902be02983a102fe004c0578d73154a255c2a683651c0e387c66c82612d0102bead18053147201fc1d0817f002602cc05d83651c0e33641309681015e04c205dc0b32b46014c51c807f00264b34057c095015e353a059c05314720894057cc1500a628e410595a31af20e8419580af015202ec0e18163016638cc73440bb80a628e403f81ef00260eec6bd83c11ab6154cb19893d19b102d603f82fa8167004c9c58d4108820aba057cd791a0207bc009832b28da217441f86032b46047410c94f7015e07449938d650dae0ce465340af98da34040f78013065651b442c91a100a628e4049811d04320a2c31d88411a9e53dc0bf80b3015e014c08e8a3918da024c1058d010026123473d8f570f6e11ec02080f3174502ce51c817f0026076c6a0807f011e3d5a057c07f1a8102ae05195c2814f0ddc5d940a5970a) (q (ReplayFast.packedGroup 6 0x2ee00389d4816b001c51840af800e286a056c0071479029e00389f0814b001c501409d800e2962048c00713f10236003846880eb001c235406f800e291a031c6490ca1001e000800680bb036c126802e800f210c4a1800701ae0aec04f401b803634e202bc0372a3a075401b965510860534291814b23ee1b7c43d40318a7214ca016d3b90a5500a601b8126803b003400e896d0052000469093df005a09cc0188603227a178c02b4031919625b44a180b7286200c202bc001005a210c01493df0766407a027c843205d00b6014800127be0074142894312ba0e74105801312da0474000802d15fa305c1b88a6905b248245dd402d92da04744a1831901b100a6014896d1dde0ba438880b704ee00c2014c001002625b41688ab105d200744a188432cae00a408696ed249e1e1c016892b04f2385480f841b22ca32b2014d01f2cae0bca00ec01d1286578c176801301e6015c0279575073238940a8401d82a6250c92795e3022e0bb400980f30052015c00e96ed1c2a544202bc96d023a3b1c53483d4809f3b1c014894301e625b4176804f00a729a438883f8801f10ec007402f80263c3a013c7bb006e526c8ee926300ad005601780a1002a50c4000884300de009a025c0372ab20cca017c037125d009e465899c8017002cabd804b005e002c013805d00262fec50d8ad1008a210c788402786720232005ce7f00a60c6c01382b10dbe002c031402780a6385c01380a280a701d498b802f00a602445684053805e01d498b804b1436014c67f8bfb002601140508d050f4613d467d809d01821fbc45c859909f6339c97a8cf8813b012c50d84ff1a06024c0ea8c4e81230ce405240759cfe00bc67f8b6700c601d43f788b9004e14540484027804e1b7c19e80a68123340c1b08ff32b324bd467e4075805e2d9c02580750082018c67f8a1b0026009c67a807f236e070c048851522da03e419c815d00c50246015833d1ead01d60258a1b002601d2031c04b005e2d9c50d8bfb00262b44022806300eb3cc467a4063805e2b445b38cff004e1fbc45c92fd09fe3414681807527a1014603f8b7a805f00041d0802f0dd6028c0098843203d00be01780630742009c0258051147628dc046809108ba0c5c8da8a33011a27449ea84f114610146031801300a2034c052809d182602ac575409d80a20294013845d0ade02749ea810f00260f1480f409d8742028c04e4051805e018c00980270096014402e80ad182e02ac57740ad805e0e84013804b012102ae194925e81231eec02e801301221c4c4bc85f90cee0c145f882ed2ad63e6c15980e280a30144053c02b0f761c4c01880a6811b00a40d4405182520142017c06300961b7c017812901560234028c0511ae902ae0948051146d023601780a507421b7c05186e900c6004c01381f9011a51b422e88611a7e54445c087f11e620104aa540a5825202aa046c02f025200cc028c20b0052057a017c3a10dbe028c37487810026009c02591e708ba023404e87ab005e56ec8b8803f08c651b41b588610fe2029402882d51d7902964e884f714650276009804b182e28ec6be92271a5a3542046c6df0dd2479c3c88789006e56ec2b581a717d210cc9f04063804e16440468063012202948f386e90139029603181290156029204ec027011a018c04882030139018e046802700c6023405680a1067202760fe87b1002602741d588611176387c046859123ce4df42f6912307d6153469e40ad8026027470f852f011a00dc99182df17d10296009809d1c3e14bc0468591004e00dc04880ad26461ba41b180a512ae566a056c0910a5e1ed401b92bd25a254dc0e283410e460d4c7248934813b02341d080270636028c048c075128d0236048809d0252023418d80ab81a64c2a046c09d00961ec4017859100264924046959b01220274094913b021a46d204ec04b0f6200bc2c883a10026027405192492971027604886df013a0c6c005c00b2935027602587b1005e004c70f92490a6a34f4009804b0f6200bc70f85472492164469c92f519150246009804b0f6200bc18085910742036404e809114ee0ca49248378813b004c02587b1005e0c042c883a10146027470f84f300d63a7c97a8b7c81230e84009804b0f6200bc0488e9f253234644524091811a0c6c013802b0026012c3d8802f0602164404880ad0dbe02aa048c31b02260244069852f07d245ba056c3a10026036418e8b5281571eec38989790bf219dc8418346811b009c015804b0f6200bc2c883a10026387c924852f011a02441bc40a792f20bb40ae408d8026387c29a92491a7900be0178a3c80c700dc03a827080a3004c6a48d3b016a2df2017c01500a200bc013808d258a018a046c1f900260e8460c8431075621843f88af1002a00bc01380510f7600dc6a28063011a2e1c03f841d22be31c2046c7bb256d00be0288c1903f20e8400a8013088235140178af1086201141d5897110c2354c3f8845d1e62029c65a8e6d170e35c436e8485274e159c2138526805f11040288c190742004c046831b063a00bc655923f2d8a346464e806b1aee229494c408d9a8a0144015844103f2005400983ab10c21fc40468d77014e244c70f8d711abe2614185408d8026248c0928d53016a2e1a028c3a1014635f400a808d00a235c4053812507b62bc2053cd450026) (ReplayFast.packedGroup 6 0x2072011c579002a3a4c2cd8b2d1fbe051403991c100450016047817f0942407c37b85af11e61ff4002813902820034788402b801640048208065002a181c73387370b921284284855f1e6601bc7498075082e0fbc43e887910ce209c46f88d504b2486c2d78627069e18fc02d802a805b03cc268402b859a407a013c84304ee40ba012c01104ee03cc08440118022003c16c82e3094209b413b827b01e6023c06080d500be019c034947d002600948e5892b075a0ebc0e687810efe0c540168237126215e48278fa52036409c7898fd707720882012c00b0d96009c418954b004a013c08a84d4804f00540068f9b190e2b84011901c8023003c36582d905c609b413b827b01e6022c56a914d00260054008801d02263e6c5708023203a409c0df873b159d008e00595c30c4a01e459540118016004c2b68006801f004c0058007002209dc007826d01e60f1401180a10056009c817402b85b248da013c01d000205747cd84368047002c008827b1bae0052008c0f300220f1401e40118022003ca1182772396008c00080df203d008e005800f000217d480f82d901c10046007801d01e60b8c0ae400f81e6004c015827700460044009826d04f6003c01383c501aa021a013d1cb078a00cc2bd400f801e008c1058277002209ec0798f191dba02f4081871f02520b2c08440238022004c136827704f601ec01380370ed6031407b83c5017a0304414902f02ee008c6324037802209ec009827708c2002c0138d5b0cbe0044009826d00f602746f28455006e1a342114037813a024c04a8c65250636e2008c00f04f6004c00a826d04ee03cc03d80a1024a0f1400896570016356c69c80830246189410a8de500ea389c1fd400f878a004c07996570016004c13d8015001e02846eb400f878a09ec13b826d0026009c0078037032a2c5401f8b8d239637a201fc02704f609dc1368013001e00dc0ca809d162a34940068c2f00730004055403784f609dc1368013004e003c2be857b239600ce637902e801f03cc3b580c501ee0f1400580fd1ab601ec05e80d5018234e441481771d1640bc7cf8c65086e0e5c01191cb0ac200fc67280f10f4e024c0a2813b026203ac0078b6c8047002c2978d5b0046395471380f080570f14b2b4027878a03cc0099656802b210c825400f82ca331a005c001003a245400a800f006628ac0058026801f007400783b5005600c601c815c801f0054421800f006e004c5ae4027802a009c21c8033076a00740078037131a210c62c802b9ea603a403b4027803a245200ac0150002009c182802b01fe002c8fb402b803a000448a40158002009c00e80631086005404f4029802610142258c08801711040054027800218bc0138843003a05341ca802905ce176425c88bd00661f045d1843d06b500a60148032804f18bc00780d0802b053401380a2801f003c496808f001e0004069400f8002003a008c52f00d600c40b88ea0801f004401589150f76087401391f7001e1b7c387869b01850046008954b1086053491a804d0882210c009800b01ba407a008c3c5011200440a680810026005406080cf01de15f43e083571f3605b40258a8c81df02040448013006e407c07780d5051d03be831954c81130204009810f203d00460a680810112058c9be87c11232068c008808f02324bba040c0f302b901de0098f0c80af306459a92e317f5010e0008039a9c6045c00e9303041604948fe815f03523ddc01c97011b86488c90e81071c021e0cb4095a10086250400489e51abe2dec97180b480870ef407781da8073082c00e8125022e04440d4815f29c6010c3e0814d007205b41184043803a045c1058f7705da015c09281110352042ca71930300ee16a49de81a10f065a040a7844d02f605ac11c804280ef007408b820b1eee0bb402b852f0352538c98180f9024a02044398cb3295e004cb408ce91a72357467c8b7b016a355c03b81ef00fe059c1e34081811a046c00e811704163ddc1768057024a0444981857b02a202049598043841600747bb8125023a010c093415187e606a409281db1d4e054408e81268237007408b820b1eee0bb43018057a606082c09287bd258a046ca3d8057011a076c1a1857a829f4b144f2411b87ee175c2ef871282230044b96820b1eed00be088811b005d03f607e800115f903f636487b3163e3f34000847480bb017465240d781ae053a018c0311d5501be07e806e82fb00dca814063806e018a0bdc037050505e60088dd882eb08440a4416d806e498a01dc001007505ae01b945c82c700dc8b44133806e04ca0b0c60f03cd02fe14d824e80fb02fc03e406f862601ba089c11307cd05661cb82f705f211620abccc30291054e7098d54816f17d405b41518caa56320a4c0370291053e721809081cb0e5c04980e482972bc460c80450159052600980068267109c0464087851e34e2003c007010d04be0038b6a825b001c172412b800e0542093c0070585048e003830c8107001c041411b800e426201fc007007d031e00380c68233001c13e410d800e2652079c00701e5041e00385a2820b001c4fd4103800e0c82080c007215903f6003844e81f7001c85440f1800e279a076c0070c8103a600396d481c7001c91340d9800e123a06bc007166103560038e3e8183001ca1840bd800e51a2047c007011d))) (q (ReplayFast.packedGroup 6 0x1aa402c402d8036004c0a4802c807b019c19f8695117e218c01180132c5100860a4801b00ce012c06b8014803707dc1c580a10046005c2028a8d00ce03f460b8d7f065a0cfc000801b09fe024459d80d70b7601fc02488610386200c010400d80d6330c0358017014a008c004800d18c231c49718b46801b01ac01180a51796004c092800d000202ac550403b80460b6c04d809723d62b7a01ac625002100c60718c16805f0c6c2d58e96805b00fc00a40258b2200ac00680e91ea63c9a011c06d19fe008c0208025000200c2012c02317f602bc0228ad08047210c00e80131e2100860a1818a803f00ac10a4003abd222cc8d088bb117e18fc94494bb0f5a389c10992f90512242400f8047069a0d3c0728003006a04f437783351022089a00dc00d00ed005e00b82e10035005e00d80430f6e005c2b0801b004601441c5802102420e0c09783c5001e0bb4012815310fe3572012c01700a2006c1e287b70ac2008c010856f2bbe56040978f1901ee00bc05884bd026e00f2011c01b0046005c2b0859d00a215bc000876100761d6c0ab884301fa010c097954d120220f406c80c9005a05a2010d219097e1c7c3b2401b8002006c00e815c8037008c02880170b3a0e0c00d83c50ac214bc2b78025005a456c8a28d39071603f408482bd000a007401083d101762b1c53d881300c628a45894021803a03c421b8eed00fe0082016d5ed229e0ef474d8496804b014400b801b078a1584012915b2bda0e2c084402580a2005c1c1801b078a15bc1c580fd0836007401d82eb210201dc78c8143086d006e02883c500be005c01180250d921d6c1c1859d00a215bc01680cd059e19e40ad801b2b761ba4b4080052219017e00b8023004a1b241c1859d00a200b406682cf0cf2056cadd82eb0dd2240200bc0010716005c3b582ed0f6e48741c591cd002e4c7c4c780510ade001412b9483078a243c00d81ae802f0e2c07e805100461edc31a805f00c204cc1ff8017249648740d595ba80c301c4011802d00c239041eb80510f6e0e2c07e921d2b7501c6011802d00c238bc3db8c7d087d01861c586350f6e16e40dc90b080bf1edc1c580fd11121c8c05c80710ade323c0ab811d00122cd40538bfb00be01845e54071804601c4640802c80e300141c5876b0f6e1da439081b90002473407e80510ade0f1417682d9030e03d4911890080df001413f40518d9a210c011802d0ad61edc1c5888921621f4447b85a504120734274403d80a202d2011c1a10046048400081752e3215ac0be803b02f6039a011c1a12e3215ac0cb97190ad6008c03783c5007901be1c587b70eca1c844029483186d008eb8c8805004601c401ec00518b100d631f809305460e5c0ac8098804f3bd41268fa6802301b46bb801115e2009c6828035007a5b14655831d183100f60138d05006a35f41958c18806b01bc0138d05015a00244dd88610fe200d40368d7700222bc40928b870026010c6a291991e6100d600480351afa00f42f58c18807b004c03780271a0a02b4004831b1376217c471806d1aee00445788125170e52f44d184131aa631c4941825104b60d5466e403580220552013c009183200445788073068a35f42f5824100da35dc3e28125170e02b40098d4500fe009c92b4011802204e403a8431183100460048139002630640a5803d00220cec00980ad001201d468289bb10c21fc40f9813902960dec6a98c1910b2468442e883f0ffe32ac08f8955017e31c432a80a900f200d414b407981f201b46bb87bd015a00244dd886110ae11042078d4500f601fc5c3820522e2580c9e993931abe35c4297844919b901d60368d772aee04e40a58c190012004c01ecd7d001e060a008c06d1aee0ed40368d770072002468287af015a004c5c3803d0022354c03e813f12e100f65c380ad001234144dd88610fe2200c3d781f30026351403f803d1e624bfc098814318e2070c0c49359114901ce03683b51aed01be01e8d4480db1644035c013000d013e0bc83ed1412097c12e83031cb900e6092800d2ade013c0508d05183202b401c8af0809f55bc050804e804f09dc7b04023804e01ac2b094830ade1d7c3ad806d004501ae2b0875f0eb62932005c00b016d0026005800880d3002c0a3406780163052032c00b070d018e005826880bf002cad1405b801617d2027c00b021901360058a188097002c4ff403f8016041201ec00b01f500de0058ec08067002c7e6402d80160232015c00b0165009e050962e804b002c04680a101aa1d7c3ad80270b6e377413f80250e960ae411f402781421d5406583b10ebe1d6c2e19225005500963aa80cb07620b3c3a5875f0eb6163c36681b9244a028401285610b3a009c015c3f50045009e042830f02c100960058c8d00e9008e047827e8023002c080400f8016180a003c00b000d001613d8277001e00144de856b0016001413b827b001e1b34062826d014226f40608177011e019c05e80230aca004c07e8001070a00442dc9679046a04b2008c0f302120b2c01294f7138e0042012c0f3026a127ca654023800a003c13688290d8257ca008c00b02550016009884301e63e7c008904d004a09ec00a8011004e1cdc000827704da003c002808b00da002c00a87370002407c80085c9005a14bc079807b208200ac2bc91cb0046344c2898b772c66) (q (ReplayFast.packedGroup 4 0x3c00e800505da000400c80030bd6005400b80771eae00c40c0835d0099005e005824d0022005c77540038032000400682ed003a001c0018bd124420d745dd8ceb0e4a0ae200cc001003a001c005800f203a01741cf401783020132008c00b15aa00ba006c0010026002c007884300a629a44b6800d182d001e00982790016003c4219049000e00da005c00b05da002c0088001003a057402d884300262e3416c80692149004600e975b0006007400586c90022004c5c682e90002008c02e91dd1f360d9c29d83071585005601382ea801b41245ba8f1080170004388803300163edc9ec802a800f004c0048007002a005c01a40038006330c0098405003d000e546802303ea004c05380030042008c001836706c6006405380670f5e006c5468bef04663024032800d08a626ac9cf8bdf043200045d94003800600e400cc019014d00866048067067e114c02a401980ce006c02b8c0880071014010800300520c6c0124003804210140a48a8d004607d4033801b067e1a5445991a100264a641b1800309aa03b4037825104b60a240064003880a2a3401181f5004205fc19f801b007a0cb4009929900ce00b4001800d06c6305c18f831b02920064027803a80330cfc03394ab02de070412d9617157a2fac0b987170efe189422b80190bce) (ReplayFast.packedGroup 1 0x4c006800b001e001c00180db003a001417680011e2a3d847d39029030200440638b85166a2f44195802280070024003800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37812 : (runProg 6 (evenMask 217) (s37812,get4 s37812 0) p37812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h34 h36 h44 h82 h86 h88 h90 h100 h102 h108
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R (R Z7401 u34 34) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4802,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R Z5262 u84 84),Z1923,Z1923⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z5864,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R Z268 u22 22),Z3682,(R Z7633 u34 34),(R Z268 u22 22)⟩,⟨Z1129,Z4919,Z1129,Z1129⟩,⟨Z2108,Z5497,Z2108,Z2108⟩,⟨Z2906,(R Z6411 u34 34),Z2906,Z2906⟩⟩,⟨⟨(R Z482 u26 26),Z3874,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1366,Z5029,Z1366,Z1366⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5714 u36 36) u100 100),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3106,Z6767,Z3106,Z3106⟩⟩,⟨⟨Z688,(R (R Z4564 u36 36) u100 100),Z688,Z688⟩,⟨(R u90 Z1538 90),(R (R Z5153 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5790 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6998 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R Z7504 u88 88),(R u1 Z37 1)⟩,⟨Z935,Z4853,Z935,Z935⟩,⟨Z1998,(R (R Z5283 u84 84) u102 102),Z1998,Z1998⟩,⟨Z2761,(R Z6062 u34 34),Z2761,Z2761⟩⟩,⟨⟨(R u79 Z340 79),Z3730,Z7671,(R u79 Z340 79)⟩,⟨Z1191,(R (R Z4956 u36 36) u100 100),Z1191,Z1191⟩,⟨Z2136,(R (R Z5610 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u113 Z2955 113),(R Z6538 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4072,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1401,Z5047,Z1401,Z1401⟩,⟨Z2338,Z5735,Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z6818,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z709,Z4628,Z709,Z709⟩,⟨Z1606,Z5169,Z1606,Z1606⟩,⟨(R Z2501 u108 108),(R Z5809 u102 102),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3266 63),(R Z7087 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z141,Z3578,(R (R Z7523 u34 34) u88 88),Z141⟩,⟨Z978,(R Z4872 u102 102),Z978,Z978⟩,⟨Z2030,(R Z5311 u84 84),Z2030,Z2030⟩,⟨(R u63 Z2824 63),Z6148,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z378,Z3765,Z7730,Z378⟩,⟨(R u90 Z1265 90),Z4991,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2179,(R Z5654 u102 102),Z2179,Z2179⟩,⟨Z2997,(R Z6564 u34 34),Z2997,Z2997⟩⟩,⟨⟨Z579,Z4176,Z579,Z579⟩,⟨(R u90 Z1433 90),(R Z5072 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2357,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2357,Z2357⟩,⟨Z3200,(R Z6845 u34 34),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z730 15),Z4720,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5191,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),Z5826,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R Z7133 u34 34),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3618,(R Z7566 u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1057 86),Z4893,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2066,(R (R (R Z5464 u36 36) u100 100) u102 102),Z2066,Z2066⟩,⟨Z2872,(R Z6354 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R Z7756 u34 34),(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R Z5012 u36 36) u100 100) u102 102),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2235,(R Z5678 u102 102),Z2235,Z2235⟩,⟨(R u127 Z3056 127),Z6696,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4448,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1499,Z5135,Z1499,Z1499⟩,⟨Z2377,(R (R Z5774 u36 36) u100 100),Z2377,Z2377⟩,⟨Z3223,(R Z6956 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z753 79),Z4757,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),(R (R Z5238 u84 84) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z5847,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,(R Z7333 u34 34),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3463,(R Z7445 u34 34),(R u1 Z7 1)⟩,⟨(R u79 Z790 79),Z4807,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1932,(R (R (R (R Z5268 u36 36) u84 84) u100 100) u102 102),Z1932,Z1932⟩,⟨(R u49 Z2719 49),Z5871,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3690,Z7641,(R u86 Z276 86)⟩,⟨Z1153,(R Z4925 u84 84),Z1153,Z1153⟩,⟨Z2113,Z5506,Z2113,Z2113⟩,⟨(R Z2910 u88 88),(R Z6455 u34 34),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z486,Z3880,Z486,Z486⟩,⟨Z1375,Z5034,Z1375,Z1375⟩,⟨Z2295,(R Z5719 u102 102),Z2295,Z2295⟩,⟨Z3115,(R Z6783 u34 34),Z3115,Z3115⟩⟩,⟨⟨Z692,(R (R Z4577 u36 36) u100 100),Z692,Z692⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5157 u102 102),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5796 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z7010,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R Z7509 u88 88),(R u1 Z92 1)⟩,⟨Z960,Z4857,Z960,Z960⟩,⟨Z2006,(R Z5294 u84 84),Z2006,Z2006⟩,⟨(R Z2776 u22 22),Z6112,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3742,Z7684,(R u79 Z346 79)⟩,⟨Z1201,Z4963,Z1201,Z1201⟩,⟨Z2142,(R (R Z5615 u36 36) u100 100),Z2142,Z2142⟩,⟨Z2965,(R Z6543 u34 34),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z544 79),(R Z4088 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1411,Z5055,Z1411,Z1411⟩,⟨Z2344,Z5740,Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z6825,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z713,Z4657,Z713,Z713⟩,⟨Z1630,Z5174,Z1630,Z1630⟩,⟨(R Z2505 u108 108),(R Z5813 u102 102),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3270 63),(R Z7097 u34 34),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3589,(R (R Z7528 u34 34) u88 88),(R Z163 u36 36)⟩,⟨Z988,Z4876,Z988,Z988⟩,⟨Z2038,Z5443,Z2038,Z2038⟩,⟨(R u127 Z2840 127),Z6164,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z386,Z3774,(R Z7739 u34 34),Z386⟩,⟨Z1277,Z4996,Z1277,Z1277⟩,⟨(R Z2183 u108 108),Z5659,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3004 90),Z6588,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z586,(R Z4212 u84 84),Z586,Z586⟩,⟨Z1447,Z5095,Z1447,Z1447⟩,⟨Z2361,(R (R Z5762 u36 36) u100 100),Z2361,Z2361⟩,⟨Z3208,Z6881,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z741 15),(R Z4734 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R Z5211 u84 84),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2546 49),Z5831,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3644,Z7585,(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),Z4901,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5468 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2881,(R (R Z6362 u34 34) u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z437 65),Z3832,(R Z7764 u34 34),(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z5016 u36 36) u100 100),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z2240 u108 108),Z5694,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),Z6713,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4488,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R Z5139 u102 102),Z1510,Z1510⟩,⟨Z2384,(R (R Z5778 u36 36) u100 100),Z2384,Z2384⟩,⟨Z3227,Z6974,Z3227,Z3227⟩⟩,⟨⟨Z758,Z4762,Z758,Z758⟩,⟨Z1892,(R Z5245 u84 84),Z1892,Z1892⟩,⟨Z2652,Z5852,Z2652,Z2652⟩,⟨Z3380,(R Z7343 u34 34),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7452 u34 34),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R (R Z4828 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1939,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1939,Z1939⟩,⟨(R u113 Z2733 113),(R Z5914 u34 34),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z300,Z3699,(R Z7646 u34 34),Z300⟩,⟨(R Z1176 u88 88),(R Z4930 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,(R (R Z5598 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R Z6495 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3886,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1388,Z5039,Z1388,Z1388⟩,⟨Z2318,(R Z5723 u102 102),Z2318,Z2318⟩,⟨(R Z3121 u108 108),(R (R Z6796 u34 34) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z696,(R (R Z4588 u36 36) u100 100),Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5161 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,(R Z5800 u102 102),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z7058 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R Z7513 u88 88),(R u65 Z117 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4861 u36 36) u100 100),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2015,(R Z5299 u84 84),Z2015,Z2015⟩,⟨Z2781,Z6128,Z2781,Z2781⟩⟩,⟨⟨Z363,Z3756,(R Z7689 u34 34),Z363⟩,⟨(R Z1205 u22 22),Z4980,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2152 44),Z5630,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2987 u26 26),(R Z6548 u34 34),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4104,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1415 u26 26),(R Z5061 u84 84),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2349,Z5750,Z2349,Z2349⟩,⟨Z3175,Z6832,Z3175,Z3175⟩⟩,⟨⟨Z718,Z4680,Z718,Z718⟩,⟨Z1655,Z5179,Z1655,Z1655⟩,⟨(R u49 Z2515 49),Z5817,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R Z7108 u34 34),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3598,(R Z7543 u88 88),(R Z167 u36 36)⟩,⟨Z1023,Z4882,Z1023,Z1023⟩,⟨Z2045,(R Z5455 u102 102),Z2045,Z2045⟩,⟨(R u127 Z2849 127),(R Z6256 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z397,Z3797,(R Z7744 u34 34),Z397⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z5002 u36 36) u100 100),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2188 u108 108),(R (R (R Z5663 u36 36) u100 100) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨Z602,(R Z4244 u84 84),Z602,Z602⟩,⟨Z1468,Z5116,Z1468,Z1468⟩,⟨Z2365,(R (R Z5766 u36 36) u100 100),Z2365,Z2365⟩,⟨Z3212,Z6894,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4741 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1788 u36 36),(R Z5216 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),Z5836,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,(R Z7309 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3651,(R Z7590 u34 34),(R u65 Z233 65)⟩,⟨(R u86 Z1110 86),Z4908,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2083,(R (R Z5472 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2885,(R Z6374 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z449 65),Z3847,(R Z7768 u34 34),(R u65 Z449 65)⟩,⟨Z1341,(R (R Z5020 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u44 Z2246 44),Z5706,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3084,(R Z6721 u34 34),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z648 79),Z4512,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5145,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2393,(R (R Z5782 u36 36) u100 100),Z2393,Z2393⟩,⟨(R u63 Z3234 63),Z6981,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R (R Z5249 u84 84) u102 102),Z1911,Z1911⟩,⟨(R Z2670 u36 36),Z5856,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3397,(R Z7355 u34 34),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,(R (R Z7491 u34 34) u88 88),(R u65 Z30 65)⟩,⟨Z917,Z4842,Z917,Z917⟩,⟨Z1978,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2744 113),(R Z5990 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3725,(R Z7651 u34 34),(R u79 Z328 79)⟩,⟨Z1187,(R Z4935 u84 84),Z1187,Z1187⟩,⟨Z2131,Z5605,Z2131,Z2131⟩,⟨(R u113 Z2946 113),Z6528,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4024,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1393,Z5043,Z1393,Z1393⟩,⟨Z2327,Z5730,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R Z6805 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z704,(R Z4613 u102 102),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5165,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2478,(R Z5804 u102 102),Z2478,Z2478⟩,⟨(R u127 Z3261 127),(R Z7082 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,(R Z7519 u88 88),(R u65 Z128 65)⟩,⟨(R Z969 u81 81),(R (R Z4865 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2025,(R Z5307 u84 84),Z2025,Z2025⟩,⟨(R (R Z2800 u102 102) u114 114),Z6136,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨Z372,Z3761,(R Z7694 u34 34),Z372⟩,⟨(R Z1259 u26 26),Z4987,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2169,Z5645,Z2169,Z2169⟩,⟨(R Z2991 u26 26),(R Z6559 u34 34),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z565,(R (R Z4152 u36 36) u100 100),Z565,Z565⟩,⟨(R u90 Z1423 90),(R Z5066 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2353,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2353,Z2353⟩,⟨Z3196,(R Z6840 u34 34),Z3196,Z3196⟩⟩,⟨⟨Z722,Z4696,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5186,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z5822,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),(R Z7128 u34 34),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3614,(R Z7562 u88 88),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R Z1048 u22 22),Z4888,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2052 u36 36),Z5460,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2859,(R Z6311 u34 34),Z2859,Z2859⟩⟩,⟨⟨(R Z403 u88 88),Z3814,(R Z7750 u34 34),(R Z403 u88 88)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5008,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u44 Z2198 44),(R (R Z5669 u36 36) u100 100),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3045 127),Z6660,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4356,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1494,Z5125,Z1494,Z1494⟩,⟨Z2369,(R (R Z5770 u36 36) u100 100),Z2369,Z2369⟩,⟨Z3218,(R Z6948 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z749 79),Z4748,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,(R Z5221 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2624 113),Z5841,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,(R Z7317 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z244,Z3666,(R Z7595 u34 34),Z244⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z4912 u102 102),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2096,(R Z5479 u102 102),Z2096,Z2096⟩,⟨Z2896,(R Z6394 u88 88),Z2896,Z2896⟩⟩,⟨⟨Z459,Z3864,Z7830,Z459⟩,⟨Z1351,(R Z5025 u102 102),Z1351,Z1351⟩,⟨(R u44 Z2254 44),(R (R Z5710 u36 36) u100 100),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3091 44),(R Z6738 u34 34),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4544,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1533 90),(R (R Z5149 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2398 u102 102),(R (R Z5786 u36 36) u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3241 63),(R Z6993 u34 34),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4780 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),(R Z5257 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2678,Z5860,Z2678,Z2678⟩,⟨Z3415,(R Z7361 u34 34),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R Z7407 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),(R (R Z4803 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1926,(R Z5264 u84 84),Z1926,Z1926⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z5865,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R Z270 u22 22),Z3684,Z7635,(R Z270 u22 22)⟩,⟨Z1130,Z4920,Z1130,Z1130⟩,⟨Z2109,Z5503,Z2109,Z2109⟩,⟨(R Z2907 u88 88),(R Z6412 u34 34),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z483 u26 26),Z3875,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1367,Z5030,Z1367,Z1367⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z5715 u36 36) u100 100),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3108,(R Z6769 u34 34),Z3108,Z3108⟩⟩,⟨⟨Z689,(R (R Z4568 u36 36) u100 100),Z689,Z689⟩,⟨(R u90 Z1539 90),(R (R Z5154 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5791 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6999 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R Z7505 u88 88),(R u1 Z40 1)⟩,⟨Z939,Z4854,Z939,Z939⟩,⟨Z2001,(R (R Z5284 u84 84) u102 102),Z2001,Z2001⟩,⟨Z2764,(R Z6063 u34 34),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z341 79),Z3733,Z7672,(R u79 Z341 79)⟩,⟨Z1192,(R Z4957 u102 102),Z1192,Z1192⟩,⟨(R u44 Z2137 44),(R (R Z5611 u36 36) u100 100),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2956 113),(R Z6539 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4076,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1402,Z5049,Z1402,Z1402⟩,⟨Z2339,Z5736,Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z6819 u34 34),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,Z4636,Z710,Z710⟩,⟨Z1617,Z5170,Z1617,Z1617⟩,⟨(R Z2502 u108 108),(R Z5810 u102 102),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3267 63),(R Z7088 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z149,Z3581,(R (R Z7524 u34 34) u88 88),Z149⟩,⟨Z979,(R Z4873 u102 102),Z979,Z979⟩,⟨Z2032,(R Z5312 u84 84),Z2032,Z2032⟩,⟨(R u63 Z2826 63),Z6155,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z379,Z3767,Z7731,Z379⟩,⟨(R u90 Z1267 90),(R (R Z4992 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2180,Z5655,Z2180,Z2180⟩,⟨(R u90 Z2998 90),(R Z6566 u34 34),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u44 Z580 44),Z4184,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1436 90),Z5090,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2358,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2358,Z2358⟩,⟨Z3201,(R Z6846 u34 34),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z732 15),Z4721,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z5827,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3299 127),(R Z7134 u34 34),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3619,(R Z7568 u34 34),(R u1 Z201 1)⟩,⟨(R u86 Z1058 86),Z4895,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2076,(R (R Z5465 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2875,(R Z6358 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z415 1),Z3829,(R Z7757 u34 34),(R u1 Z415 1)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z5013 u36 36) u100 100),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R Z2236 u108 108),Z5689,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),Z6700,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,Z4456,Z618,Z618⟩,⟨Z1500,Z5136,Z1500,Z1500⟩,⟨Z2378,(R (R Z5775 u36 36) u100 100),Z2378,Z2378⟩,⟨Z3224,(R Z6961 u34 34),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4758 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z5240 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z5848,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3373,Z7336,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R Z7446 u34 34),(R u1 Z8 1)⟩,⟨(R u79 Z791 79),Z4810,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1933,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1933,Z1933⟩,⟨(R u113 Z2727 113),Z5903,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3691,Z7642,(R u86 Z281 86)⟩,⟨Z1154,(R Z4926 u84 84),Z1154,Z1154⟩,⟨Z2115,Z5507,Z2115,Z2115⟩,⟨(R Z2911 u88 88),(R Z6456 u34 34),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u90 Z488 90),Z3881,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1376,Z5035,Z1376,Z1376⟩,⟨Z2300,(R Z5720 u102 102),Z2300,Z2300⟩,⟨(R Z3118 u108 108),(R Z6793 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z693,(R (R Z4579 u36 36) u100 100),Z693,Z693⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5158 u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5797 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z7018,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,(R Z7510 u88 88),(R u1 Z104 1)⟩,⟨Z961,Z4858,Z961,Z961⟩,⟨Z2007,(R Z5295 u84 84),Z2007,Z2007⟩,⟨(R Z2777 u22 22),(R Z6114 u88 88),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z349,Z3745,Z7685,Z349⟩,⟨Z1202,Z4964,Z1202,Z1202⟩,⟨Z2146,(R (R Z5616 u36 36) u100 100),Z2146,Z2146⟩,⟨Z2971,(R Z6544 u34 34),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z545 79),Z4092,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1412,Z5056,Z1412,Z1412⟩,⟨Z2345,Z5747,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z6826,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z715,Z4660,Z715,Z715⟩,⟨Z1631,Z5176,Z1631,Z1631⟩,⟨(R u49 Z2509 49),(R Z5814 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z7100,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3591,(R (R Z7529 u34 34) u88 88),(R Z164 u36 36)⟩,⟨Z989,Z4877,Z989,Z989⟩,⟨Z2039,(R (R Z5444 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u127 Z2841 127),Z6168,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z390,Z3793,(R Z7740 u34 34),Z390⟩,⟨(R Z1287 u81 81),Z4999,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2184 u108 108),Z5660,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z3007 90),Z6608,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z593,(R (R (R Z4216 u36 36) u84 84) u100 100),Z593,Z593⟩,⟨Z1452,Z5098,Z1452,Z1452⟩,⟨Z2362,(R (R Z5763 u36 36) u100 100),Z2362,Z2362⟩,⟨Z3209,(R Z6887 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z742 79),Z4736,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1765,Z1765⟩,⟨Z2594,Z5833,Z2594,Z2594⟩,⟨Z3320,Z7154,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3645,Z7586,(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z4902,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R Z2080 u102 102),(R (R Z5469 u36 36) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2882,(R (R Z6363 u34 34) u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z441 65),Z3842,(R Z7765 u34 34),(R u65 Z441 65)⟩,⟨(R u90 Z1333 90),(R (R Z5017 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2241,Z5701,Z2241,Z2241⟩,⟨Z3071,(R Z6717 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),Z4496,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z5140,Z1516,Z1516⟩,⟨Z2386,(R (R Z5779 u36 36) u100 100),Z2386,Z2386⟩,⟨Z3228,Z6975,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z759 15),(R Z4771 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1894,(R Z5246 u84 84),Z1894,Z1894⟩,⟨Z2665,Z5853,Z2665,Z2665⟩,⟨Z3392,Z7344,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7470,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4836,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1940,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1940,Z1940⟩,⟨(R u113 Z2738 113),(R Z5915 u34 34),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3701,(R Z7648 u34 34),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),(R Z4931 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2122,(R Z5599 u102 102),Z2122,Z2122⟩,⟨(R u49 Z2932 49),(R Z6496 u34 34),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z497 90),(R Z3984 u84 84),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1389,Z5040,Z1389,Z1389⟩,⟨Z2319,(R Z5724 u102 102),Z2319,Z2319⟩,⟨(R Z3122 u108 108),(R Z6802 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z697,(R Z4596 u102 102),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5162 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u44 Z2465 44),(R Z5801 u102 102),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3258 127),(R Z7068 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,(R Z7515 u88 88),(R u65 Z118 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z4862 u36 36) u100 100),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2016,(R Z5301 u84 84),Z2016,Z2016⟩,⟨(R u86 Z2783 86),(R Z6130 u34 34),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z365,Z3758,(R Z7690 u34 34),Z365⟩,⟨Z1235,(R (R Z4981 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2155,Z5632,Z2155,Z2155⟩,⟨(R Z2988 u26 26),(R Z6555 u34 34),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4108,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1416 u26 26),(R Z5062 u84 84),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2350,Z5751,Z2350,Z2350⟩,⟨Z3177,Z6835,Z3177,Z3177⟩⟩,⟨⟨Z719,Z4684,Z719,Z719⟩,⟨(R Z1656 u88 88),Z5180,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2518 49),Z5818,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),Z7114,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z172,Z3602,(R Z7548 u88 88),Z172⟩,⟨(R Z1044 u22 22),Z4883,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2046,Z5457,Z2046,Z2046⟩,⟨(R u127 Z2850 127),Z6280,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3799,(R Z7745 u34 34),(R Z400 u88 88)⟩,⟨(R u90 Z1320 90),(R Z5003 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2189,(R (R Z5665 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6639,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z605,Z4328,Z605,Z605⟩,⟨Z1470,(R (R Z5117 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2366,(R (R Z5767 u36 36) u100 100),Z2366,Z2366⟩,⟨Z3214,(R Z6918 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z746 79),(R Z4742 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1789 u36 36),(R Z5218 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2621 113),Z5837,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,(R (R Z7310 u34 34) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3661,(R Z7591 u34 34),(R u65 Z237 65)⟩,⟨(R u86 Z1111 86),Z4909,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2084,(R Z5474 u102 102),Z2084,Z2084⟩,⟨Z2886,(R Z6376 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z450 65),Z3848,Z7774,(R u65 Z450 65)⟩,⟨Z1343,(R Z5021 u102 102),Z1343,Z1343⟩,⟨(R u44 Z2248 44),Z5707,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3085 44),Z6727,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4516 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1528 86),Z5146,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2395 u102 102),(R (R Z5783 u36 36) u100 100),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3235 63),(R Z6982 u34 34),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4775 u84 84) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,(R Z5251 u84 84),Z1912,Z1912⟩,⟨(R Z2671 u36 36),Z5857,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3399,(R Z7356 u34 34),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3510,(R Z7497 u88 88),(R u65 Z32 65)⟩,⟨Z922,(R (R Z4849 u36 36) u100 100),Z922,Z922⟩,⟨Z1983,(R (R Z5277 u84 84) u102 102),Z1983,Z1983⟩,⟨(R u113 Z2745 113),(R Z5991 u34 34),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3726,Z7664,(R u79 Z331 79)⟩,⟨Z1188,(R Z4936 u84 84),Z1188,Z1188⟩,⟨Z2133,Z5606,Z2133,Z2133⟩,⟨(R u113 Z2947 113),(R Z6534 u34 34),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z507 u66 66),Z4028,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1394,Z5044,Z1394,Z1394⟩,⟨Z2328,Z5731,Z2328,Z2328⟩,⟨(R u63 Z3128 63),Z6807,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z705,(R Z4615 u102 102),Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5166,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2494,(R Z5805 u102 102),Z2494,Z2494⟩,⟨(R u127 Z3263 127),(R Z7083 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3561,(R Z7520 u88 88),(R u65 Z129 65)⟩,⟨Z975,(R (R Z4866 u36 36) u100 100),Z975,Z975⟩,⟨Z2027,(R Z5308 u84 84),Z2027,Z2027⟩,⟨Z2806,Z6140,Z2806,Z2806⟩⟩,⟨⟨Z374,Z3762,(R Z7695 u34 34),Z374⟩,⟨(R Z1260 u26 26),Z4988,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2170,Z5649,Z2170,Z2170⟩,⟨Z2992,(R Z6560 u34 34),Z2992,Z2992⟩⟩,⟨⟨(R u44 Z569 44),(R Z4156 u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u90 Z1424 90),(R Z5069 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2354,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2354,Z2354⟩,⟨Z3197,(R Z6841 u34 34),Z3197,Z3197⟩⟩,⟨⟨Z723,Z4704,Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5187,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z5823,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R Z7129 u34 34),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3615,(R Z7563 u88 88),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1051 86),Z4890,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2055 u36 36),Z5461,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2860,(R Z6312 u34 34),Z2860,Z2860⟩⟩,⟨⟨(R Z404 u88 88),Z3816,(R Z7751 u34 34),(R Z404 u88 88)⟩,⟨(R u90 Z1324 90),Z5009,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2229,(R (R Z5670 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z6667,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4360,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1495,(R (R Z5128 u36 36) u100 100),Z1495,Z1495⟩,⟨Z2370,(R (R Z5771 u36 36) u100 100),Z2370,Z2370⟩,⟨Z3220,(R (R Z6949 u34 34) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z750 79),Z4749,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R Z5235 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z5843,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3355,(R Z7319 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z247,Z3668,(R Z7596 u34 34),Z247⟩,⟨(R u86 (R u82 Z1121 82) 86),Z4914,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2104,Z5491,Z2104,Z2104⟩,⟨Z2897,(R Z6398 u88 88),Z2897,Z2897⟩⟩,⟨⟨Z460,Z3866,Z7831,Z460⟩,⟨Z1362,(R Z5026 u102 102),Z1362,Z1362⟩,⟨(R u44 Z2255 44),(R (R Z5711 u36 36) u100 100),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3093,Z6741,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z660 79),Z4548,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1534 86),(R (R Z5150 u36 36) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2399 u102 102),(R (R Z5787 u36 36) u100 100),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3242 63),(R Z6994 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4781 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2694 u100 100) u114 114),Z5861,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3417,Z7380,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R Z7413 u34 34),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z4804 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1927,(R Z5266 u84 84),Z1927,Z1927⟩,⟨(R u49 Z2706 49),Z5869,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3686,Z7639,(R Z272 u22 22)⟩,⟨Z1132,(R Z4922 u84 84),Z1132,Z1132⟩,⟨Z2110,Z5504,Z2110,Z2110⟩,⟨(R Z2908 u88 88),Z6444,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z484 u26 26),Z3878,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1369,Z5031,Z1369,Z1369⟩,⟨(R u44 Z2265 44),(R (R Z5716 u36 36) u100 100),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3110,Z6776,Z3110,Z3110⟩⟩,⟨⟨Z690,(R (R Z4572 u36 36) u100 100),Z690,Z690⟩,⟨(R u86 Z1541 86),(R (R Z5155 u36 36) u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5794 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7000 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R Z7506 u88 88),Z88⟩,⟨Z940,Z4855,Z940,Z940⟩,⟨Z2002,(R Z5288 u84 84),Z2002,Z2002⟩,⟨Z2767,(R Z6064 u34 34),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z343 79),Z3735,Z7682,(R u79 Z343 79)⟩,⟨Z1199,Z4960,Z1199,Z1199⟩,⟨(R u44 Z2139 44),(R (R Z5613 u36 36) u100 100),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2958 113),(R Z6540 u34 34),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4080,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1403,Z5052,Z1403,Z1403⟩,⟨Z2342,Z5737,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z6821,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z711,Z4648,Z711,Z711⟩,⟨Z1628,Z5172,Z1628,Z1628⟩,⟨(R Z2503 u108 108),(R Z5811 u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3268 63),(R Z7091 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z158,Z3585,(R (R Z7525 u34 34) u88 88),Z158⟩,⟨Z980,(R Z4874 u102 102),Z980,Z980⟩,⟨Z2033,Z5431,Z2033,Z2033⟩,⟨(R u127 Z2834 127),Z6156,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z380,Z3771,(R Z7733 u34 34),Z380⟩,⟨(R u90 Z1268 90),(R Z4993 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2181,Z5656,Z2181,Z2181⟩,⟨(R u90 Z3001 90),(R Z6567 u34 34),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u44 Z581 44),Z4188,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1439,Z5091,Z1439,Z1439⟩,⟨Z2359,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2359,Z2359⟩,⟨Z3202,(R Z6847 u34 34),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z734 15),Z4731,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5209 u84 84),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2542 49),Z5829,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3300 127),(R Z7135 u34 34),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3620,(R Z7578 u34 34),(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),Z4899,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5466 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2878,(R Z6360 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R Z7758 u34 34),(R u1 Z426 1)⟩,⟨(R u90 Z1330 90),(R (R Z5014 u36 36) u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2237 u108 108),Z5691,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),Z6703,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4464,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,Z5137,Z1503,Z1503⟩,⟨Z2380,(R (R Z5776 u36 36) u100 100),Z2380,Z2380⟩,⟨Z3225,Z6971,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z755 79),Z4760,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1873,(R Z5243 u84 84),Z1873,Z1873⟩,⟨Z2645,Z5849,Z2645,Z2645⟩,⟨Z3375,Z7339,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R Z7450 u34 34),(R u1 Z12 1)⟩,⟨(R u79 Z792 79),Z4811,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1934,(R (R (R Z5270 u36 36) u84 84) u100 100),Z1934,Z1934⟩,⟨(R u113 Z2731 113),Z5907,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3696,(R Z7644 u34 34),(R u86 Z287 86)⟩,⟨Z1155,(R (R (R Z4927 u36 36) u84 84) u100 100),Z1155,Z1155⟩,⟨Z2116,Z5587,Z2116,Z2116⟩,⟨Z2912,Z6487,Z2912,Z2912⟩⟩,⟨⟨Z489,Z3882,Z489,Z489⟩,⟨Z1382,Z5036,Z1382,Z1382⟩,⟨Z2303,(R Z5721 u102 102),Z2303,Z2303⟩,⟨Z3119,(R Z6794 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z694,(R (R Z4580 u36 36) u100 100),Z694,Z694⟩,⟨(R u90 Z1545 90),(R Z5159 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5798 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7035,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3543,(R Z7511 u88 88),(R u65 Z115 65)⟩,⟨Z962,(R (R (R Z4859 u36 36) u100 100) u102 102),Z962,Z962⟩,⟨Z2009,(R Z5296 u84 84),Z2009,Z2009⟩,⟨(R Z2778 u22 22),Z6118,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z353,Z3746,Z7687,Z353⟩,⟨(R Z1203 u22 22),Z4965,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2148 44),(R Z5623 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2977,(R Z6546 u34 34),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),Z4096,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,(R Z5058 u84 84),Z1413,Z1413⟩,⟨Z2347,Z5748,Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z6827,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z716,Z4668,Z716,Z716⟩,⟨(R Z1653 u88 88),Z5177,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2510 49),(R Z5815 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),Z7104,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3595,(R (R Z7530 u34 34) u88 88),(R Z165 u36 36)⟩,⟨Z990,Z4878,Z990,Z990⟩,⟨Z2040,Z5453,Z2040,Z2040⟩,⟨(R u127 Z2846 127),(R Z6254 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z392,Z3794,(R Z7741 u34 34),Z392⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5000,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2186 u108 108),Z5661,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z3010 90),Z6616,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z594,(R Z4225 u84 84),Z594,Z594⟩,⟨Z1455,Z5099,Z1455,Z1455⟩,⟨Z2363,(R (R Z5764 u36 36) u100 100),Z2363,Z2363⟩,⟨Z3210,Z6889,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z743 79),Z4738,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),(R (R Z5213 u84 84) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),Z5834,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R Z7307 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3647,(R Z7588 u34 34),(R u65 Z227 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4904 u84 84),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R Z2081 u100 100),(R (R Z5470 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2883,(R (R Z6364 u34 34) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R Z7766 u34 34),(R u65 Z446 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5018 u36 36) u100 100),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u44 Z2243 44),Z5703,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3075,Z6719,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z646 79),Z4500,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5141,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2387,(R (R Z5780 u36 36) u100 100),Z2387,Z2387⟩,⟨Z3229,Z6978,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z760 15),(R Z4772 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1896,(R Z5247 u84 84),Z1896,Z1896⟩,⟨(R Z2668 u36 36),Z5854,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3393,Z7350,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7489 u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4838,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1944,Z1944⟩,⟨(R u113 Z2739 113),Z5931,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3703,(R Z7649 u34 34),(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),(R Z4933 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2125,Z5601,Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z6518,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z498,Z3992,Z498,Z498⟩,⟨Z1390,Z5041,Z1390,Z1390⟩,⟨Z2321,Z5726,Z2321,Z2321⟩,⟨(R Z3123 u108 108),(R Z6803 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z702,(R Z4600 u102 102),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5163 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u44 Z2466 44),(R Z5802 u102 102),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3259 127),Z7069,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,(R Z7516 u88 88),(R u65 Z126 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z4863 u36 36) u100 100),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2022,(R Z5305 u84 84),Z2022,Z2022⟩,⟨(R u86 Z2788 86),(R Z6131 u34 34),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z366,Z3759,(R Z7691 u34 34),Z366⟩,⟨(R Z1256 u26 26),(R Z4982 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2167,Z5636,Z2167,Z2167⟩,⟨(R Z2989 u26 26),(R Z6556 u34 34),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4116,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1418 u26 26),(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2351,Z5752,Z2351,Z2351⟩,⟨Z3194,Z6836,Z3194,Z3194⟩⟩,⟨⟨Z720,Z4688,Z720,Z720⟩,⟨(R Z1657 u88 88),Z5181,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2524 49),Z5819,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R Z7118 u34 34),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3604,(R Z7549 u88 88),(R (R Z188 u66 66) u84 84)⟩,⟨(R Z1045 u22 22),Z4884,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2050,Z5458,Z2050,Z2050⟩,⟨(R u127 Z2852 127),(R Z6294 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z401,Z3810,(R Z7746 u34 34),Z401⟩,⟨(R u90 Z1321 90),Z5005,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2191 44),(R (R Z5666 u36 36) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3036 63),Z6647,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z608,(R (R Z4332 u36 36) u100 100),Z608,Z608⟩,⟨Z1471,Z5120,Z1471,Z1471⟩,⟨Z2367,(R (R Z5768 u36 36) u100 100),Z2367,Z2367⟩,⟨Z3215,(R Z6922 u34 34),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z747 79),Z4744,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1791,(R Z5219 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2622 113),Z5839,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3328,(R Z7313 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3663,(R Z7593 u34 34),(R u65 Z238 65)⟩,⟨(R u86 Z1112 86),Z4910,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2089,(R Z5477 u102 102),Z2089,Z2089⟩,⟨Z2888,(R Z6378 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z452 65),Z3854,Z7799,(R u65 Z452 65)⟩,⟨Z1349,(R Z5022 u102 102),Z1349,Z1349⟩,⟨(R u44 Z2249 44),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3086,(R Z6734 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z657 79),Z4541,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5147,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2396 u102 102),(R (R Z5784 u36 36) u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3238 63),Z6985,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4776 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1913,(R Z5254 u84 84),Z1913,Z1913⟩,⟨(R Z2672 u36 36),Z5858,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3412,(R Z7359 u34 34),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3517,(R Z7501 u88 88),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z925,(R Z4850 u102 102),Z925,Z925⟩,⟨Z1989,(R (R Z5281 u84 84) u102 102),Z1989,Z1989⟩,⟨Z2750,(R Z5992 u34 34),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z334 79),Z3727,Z7665,(R u79 Z334 79)⟩,⟨Z1189,Z4953,Z1189,Z1189⟩,⟨Z2134,Z5607,Z2134,Z2134⟩,⟨(R u113 Z2952 113),(R Z6535 u34 34),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,⟨Z1399,Z5045,Z1399,Z1399⟩,⟨Z2329,Z5732,Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z6808 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z706,(R Z4616 u102 102),Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5167,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2495,(R Z5806 u102 102),Z2495,Z2495⟩,⟨Z3264,(R Z7084 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R Z7521 u88 88),(R u65 Z130 65)⟩,⟨Z976,(R (R Z4867 u36 36) u100 100),Z976,Z976⟩,⟨Z2028,(R Z5309 u84 84),Z2028,Z2028⟩,⟨(R u63 Z2814 63),Z6143,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z376,Z3763,(R Z7696 u34 34),Z376⟩,⟨(R u90 Z1262 90),Z4989,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2171,Z5652,Z2171,Z2171⟩,⟨Z2994,(R Z6562 u34 34),Z2994,Z2994⟩⟩,⟨⟨Z573,Z4168,Z573,Z573⟩,⟨Z1430,(R Z5070 u84 84),Z1430,Z1430⟩,⟨Z2355,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2355,Z2355⟩,⟨Z3198,(R Z6842 u34 34),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),Z4708,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5188,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z5824,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),(R Z7130 u34 34),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3616,(R Z7564 u88 88),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1052 86),Z4891,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2064,Z5462,Z2064,Z2064⟩,⟨Z2865,Z6344,Z2865,Z2865⟩⟩,⟨⟨(R Z405 u88 88),Z3817,(R Z7752 u34 34),(R Z405 u88 88)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5010,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2230,(R (R Z5671 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z6672,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4428,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1496,Z5131,Z1496,Z1496⟩,⟨Z2371,(R (R Z5772 u36 36) u100 100),Z2371,Z2371⟩,⟨Z3221,(R Z6952 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z751 79),(R Z4751 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R Z5236 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z5845,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,(R Z7322 u34 34),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z249,Z3670,Z7621,Z249⟩,⟨(R u86 Z1122 86),Z4917,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2105,Z5495,Z2105,Z2105⟩,⟨Z2899,(R Z6400 u88 88),Z2899,Z2899⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨Z1363,(R Z5027 u102 102),Z1363,Z1363⟩,⟨(R u44 Z2258 44),(R (R Z5712 u36 36) u100 100),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3099,Z6744,Z3099,Z3099⟩⟩,⟨⟨Z669,(R (R (R Z4556 u36 36) u100 100) u102 102),Z669,Z669⟩,⟨(R u86 Z1535 86),(R (R Z5151 u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2400 u102 102),(R (R Z5788 u36 36) u100 100),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6995 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4782 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1920 u102 102),(R (R Z5259 u84 84) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2695 u84 84) u114 114),Z5862,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3418,(R Z7399 u88 88),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,(R Z7434 u34 34),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),Z4806,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1928,(R Z5267 u84 84),Z1928,Z1928⟩,⟨(R u49 Z2707 49),Z5870,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z275,Z3689,Z7640,Z275⟩,⟨Z1151,(R Z4924 u84 84),Z1151,Z1151⟩,⟨Z2112,Z5505,Z2112,Z2112⟩,⟨(R Z2909 u88 88),(R Z6454 u34 34),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z485 u26 26),Z3879,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1370,Z5032,Z1370,Z1370⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z5717 u102 102),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3112,(R Z6779 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z691,(R (R Z4576 u36 36) u100 100),Z691,Z691⟩,⟨Z1542,(R (R Z5156 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5795 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z7001,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R Z7508 u88 88),(R u1 Z91 1)⟩,⟨Z941,Z4856,Z941,Z941⟩,⟨Z2004,(R Z5290 u84 84),Z2004,Z2004⟩,⟨(R Z2775 u22 22),Z6108,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3739,Z7683,(R u79 Z344 79)⟩,⟨Z1200,Z4962,Z1200,Z1200⟩,⟨(R u44 Z2140 44),(R (R Z5614 u36 36) u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2961,(R Z6542 u34 34),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4084 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1404,Z5054,Z1404,Z1404⟩,⟨Z2343,Z5739,Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z6822,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z712,Z4652,Z712,Z712⟩,⟨Z1629,Z5173,Z1629,Z1629⟩,⟨Z2504,(R Z5812 u102 102),Z2504,Z2504⟩,⟨(R u63 Z3269 63),(R Z7092 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z162,Z3587,(R (R Z7527 u34 34) u88 88),Z162⟩,⟨Z987,(R Z4875 u102 102),Z987,Z987⟩,⟨Z2034,Z5432,Z2034,Z2034⟩,⟨(R u127 Z2837 127),Z6163,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z383,Z3773,(R Z7734 u34 34),Z383⟩,⟨Z1273,Z4995,Z1273,Z1273⟩,⟨Z2182,Z5658,Z2182,Z2182⟩,⟨Z3003,(R Z6568 u34 34),Z3003,Z3003⟩⟩,⟨⟨(R u44 Z585 44),(R Z4196 u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1445 u84 84),(R (R Z5092 u36 36) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2360,(R (R Z5761 u36 36) u100 100),Z2360,Z2360⟩,⟨Z3203,Z6868,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z735 15),Z4733,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R Z5210 u84 84),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2543 49),Z5830,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z7136 u34 34),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3642,Z7582,(R u65 Z221 65)⟩,⟨Z1065,Z4900,Z1065,Z1065⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5467 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2880,(R (R Z6361 u34 34) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z434 65),Z3831,(R Z7763 u34 34),(R u65 Z434 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z5015 u36 36) u100 100),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z2238 u108 108),Z5692,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),Z6712,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4476 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R (R Z5138 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2381,(R (R Z5777 u36 36) u100 100),Z2381,Z2381⟩,⟨Z3226,(R Z6972 u34 34),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z757 79),Z4761,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,(R Z5244 u84 84),Z1885,Z1885⟩,⟨Z2647,Z5851,Z2647,Z2647⟩,⟨Z3378,Z7340,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7451 u34 34),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),Z4812,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1938,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1938,Z1938⟩,⟨(R u113 Z2732 113),Z5911,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3697,(R Z7645 u34 34),(R (R Z295 u66 66) u102 102)⟩,⟨Z1167,(R (R Z4928 u84 84) u102 102),Z1167,Z1167⟩,⟨Z2119,Z5596,Z2119,Z2119⟩,⟨(R u49 Z2920 49),(R Z6494 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3885,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1387,Z5038,Z1387,Z1387⟩,⟨Z2304,(R Z5722 u102 102),Z2304,Z2304⟩,⟨(R Z3120 u108 108),(R Z6795 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z695,(R (R Z4584 u36 36) u100 100),Z695,Z695⟩,⟨(R u86 Z1546 86),(R Z5160 u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5799 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7054 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R (R Z7512 u34 34) u88 88),(R u65 Z116 65)⟩,⟨Z963,(R (R Z4860 u36 36) u100 100),Z963,Z963⟩,⟨Z2010,(R Z5297 u84 84),Z2010,Z2010⟩,⟨(R Z2779 u22 22),Z6124,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z357,Z3747,(R Z7688 u34 34),Z357⟩,⟨(R Z1204 u22 22),Z4979,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2149 44),Z5626,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2982,(R Z6547 u34 34),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z551 79),Z4100,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R Z5060 u84 84),Z1414,Z1414⟩,⟨Z2348,Z5749,Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R Z6829 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z717,Z4676,Z717,Z717⟩,⟨(R Z1654 u88 88),Z5178,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2511 49),(R Z5816 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),Z7107,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3596,(R Z7542 u88 88),(R Z166 u36 36)⟩,⟨Z995,Z4881,Z995,Z995⟩,⟨Z2044,(R (R Z5454 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u127 Z2847 127),(R Z6255 u34 34),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z394,Z3795,(R Z7742 u34 34),Z394⟩,⟨(R u90 Z1317 90),Z5001,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2187,Z5662,Z2187,Z2187⟩,⟨(R Z3012 u114 114),Z6622,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z599,(R Z4227 u84 84),Z599,Z599⟩,⟨Z1456,Z5101,Z1456,Z1456⟩,⟨Z2364,(R (R Z5765 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3211,(R Z6891 u34 34),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z744 79),Z4740,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u36 36),(R Z5215 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),Z5835,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R Z7308 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3649,(R Z7589 u34 34),(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4906,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5471 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2884,(R Z6366 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z447 65),Z3845,(R Z7767 u34 34),(R u65 Z447 65)⟩,⟨(R u90 Z1337 90),(R (R Z5019 u36 36) u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 Z2245 44),Z5704,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3080,Z6720,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z647 79),Z4508,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5144,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2390,(R (R Z5781 u36 36) u100 100),Z2390,Z2390⟩,⟨(R u63 Z3232 63),Z6979,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4773 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1897,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1897,Z1897⟩,⟨Z2669,Z5855,Z2669,Z2669⟩,⟨Z3395,(R Z7354 u34 34),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R Z7490 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4839 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2743 113),Z5939,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3706,(R Z7650 u34 34),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R Z4934 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2130,Z5604,Z2130,Z2130⟩,⟨(R u113 Z2943 113),Z6519,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4012 u36 36) u100 100),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1392,Z5042,Z1392,Z1392⟩,⟨Z2326,Z5727,Z2326,Z2326⟩,⟨Z3124,(R Z6804 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z703,(R Z4608 u102 102),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5164 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u44 Z2467 44),(R Z5803 u102 102),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3260 127),(R Z7072 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,(R Z7518 u88 88),(R u65 Z127 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4864 u36 36) u100 100),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2024,(R Z5306 u84 84),Z2024,Z2024⟩,⟨(R u86 Z2794 86),(R Z6132 u34 34),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z369,Z3760,(R Z7693 u34 34),Z369⟩,⟨(R Z1257 u26 26),Z4984,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2168,Z5639,Z2168,Z2168⟩,⟨(R Z2990 u26 26),(R Z6558 u34 34),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z562,Z4144,Z562,Z562⟩,⟨(R u90 Z1421 90),(R (R Z5064 u84 84) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2352,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2352,Z2352⟩,⟨Z3195,Z6838,Z3195,Z3195⟩⟩,⟨⟨Z721,Z4693,Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5183,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z5820,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z7121,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3613,(R Z7561 u88 88),(R (R Z189 u66 66) u100 100)⟩,⟨(R Z1046 u22 22),Z4886,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2051 u36 36),Z5459,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2855,(R Z6310 u34 34),Z2855,Z2855⟩⟩,⟨⟨(R Z402 u88 88),Z3813,(R Z7747 u34 34),(R Z402 u88 88)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5006,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u44 Z2197 44),(R (R Z5667 u36 36) u100 100),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3037 63),Z6659,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z612,Z4348,Z612,Z612⟩,⟨Z1491,Z5123,Z1491,Z1491⟩,⟨Z2368,(R (R Z5769 u36 36) u100 100),Z2368,Z2368⟩,⟨Z3217,(R Z6947 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z748 79),Z4745,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R Z5220 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z5840,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,(R Z7316 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3665,(R Z7594 u34 34),(R u65 Z239 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z4911 u36 36) u100 100),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2095,(R Z5478 u102 102),Z2095,Z2095⟩,⟨Z2891,(R Z6386 u88 88),Z2891,Z2891⟩⟩,⟨⟨Z455,Z3861,Z7806,Z455⟩,⟨Z1350,(R Z5023 u102 102),Z1350,Z1350⟩,⟨(R u44 Z2252 44),(R (R Z5709 u36 36) u100 100),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u44 Z3087 44),Z6737,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4543,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1532 90),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2397,(R (R Z5785 u36 36) u100 100),Z2397,Z2397⟩,⟨(R u63 Z3239 63),(R Z6992 u34 34),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4777 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1917,(R Z5255 u84 84),Z1917,Z1917⟩,⟨(R Z2673 u36 36),Z5859,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3413,(R Z7360 u34 34),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3519,(R (R Z7502 u34 34) u88 88),(R u1 Z36 1)⟩,⟨Z934,Z4852,Z934,Z934⟩,⟨Z1990,(R (R Z5282 u84 84) u102 102),Z1990,Z1990⟩,⟨Z2753,Z6016,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z335 79),Z3729,Z7670,(R u79 Z335 79)⟩,⟨Z1190,Z4955,Z1190,Z1190⟩,⟨Z2135,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R Z6536 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4052,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,Z5046,Z1400,Z1400⟩,⟨Z2330,Z5734,Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6816,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z708,(R Z4620 u102 102),Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5168,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2496,(R Z5807 u102 102),Z2496,Z2496⟩,⟨(R u63 Z3265 63),(R (R Z7085 u34 34) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z139,Z3575,(R (R Z7522 u34 34) u88 88),Z139⟩,⟨Z977,(R Z4869 u102 102),Z977,Z977⟩,⟨Z2029,(R Z5310 u84 84),Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6147,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z377,Z3764,Z7714,Z377⟩,⟨(R u90 Z1264 90),Z4990,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2172,(R (R Z5653 u36 36) u100 100),Z2172,Z2172⟩,⟨(R u90 Z2995 90),(R Z6563 u34 34),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u44 Z574 44),Z4172,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u90 Z1432 90),(R Z5071 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2356,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2356,Z2356⟩,⟨Z3199,(R Z6844 u34 34),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z728 15),Z4716,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5189,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z5825,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),(R Z7131 u34 34),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z194,Z3617,(R Z7565 u88 88),Z194⟩,⟨(R u86 Z1053 86),Z4892,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2065,Z5463,Z2065,Z2065⟩,⟨Z2871,(R Z6350 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z406,Z3823,(R Z7755 u34 34),Z406⟩,⟨(R u90 Z1327 90),Z5011,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2231,(R Z5677 u102 102),Z2231,Z2231⟩,⟨(R u127 Z3051 127),Z6695,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4432 u36 36) u100 100),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1497,Z5134,Z1497,Z1497⟩,⟨Z2375,(R (R Z5773 u36 36) u100 100),Z2375,Z2375⟩,⟨Z3222,(R Z6955 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z752 79),Z4756,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z5846,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,Z7332,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z262,Z3680,Z7630,Z262⟩,⟨(R (R u86 Z1126 86) u88 88),Z4918,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2107,Z5496,Z2107,Z2107⟩,⟨Z2902,(R Z6410 u34 34),Z2902,Z2902⟩⟩,⟨⟨(R Z480 u26 26),Z3873,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1364,(R Z5028 u102 102),Z1364,Z1364⟩,⟨(R u44 Z2261 44),(R (R Z5713 u36 36) u100 100),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3101,(R Z6765 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z671,(R (R Z4560 u36 36) u100 100),Z671,Z671⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5152 u36 36) u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2401,(R Z5789 u102 102),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6997 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z785 79),(R Z4783 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1922 u102 102),(R Z5261 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z5863,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3434,(R Z7400 u88 88),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37812 ok37812)
